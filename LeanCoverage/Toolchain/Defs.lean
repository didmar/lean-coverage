import Lean
import LeanCoverage.Util.Defs

namespace LeanCoverage.Toolchain

/-- Extract the bare version string (e.g. `"4.36.0"`) from a `lean-toolchain`
    specification (e.g. `"leanprover/lean4:v4.36.0"`). -/
def extractVersion (tc : String) : String :=
  let tc := trimStr tc
  let afterColon :=
    match (tc.splitOn ":").reverse with
    | last :: _ => last
    | [] => tc
  match afterColon.toList with
  | 'v' :: rest => rest.foldl String.push ""
  | _ => afterColon

/-- Replace every character outside `[A-Za-z0-9._-]` with `_`. -/
def sanitizeToolchainChar (c : Char) : Char :=
  if c.isAlphanum || c == '-' || c == '_' || c == '.' then c else '_'

/-- Character-level core of `sanitizeToolchain`. A result made only of dots
    (including the empty one) gets a `_` prefix, so it can never be a path
    component like `.` or `..`. -/
def sanitizeToolchainChars (cs : List Char) : List Char :=
  let out := cs.map sanitizeToolchainChar
  if out.all (· == '.') then '_' :: out else out

/-- Turn a `lean-toolchain` specification (read from the analyzed project, so
    untrusted) into a single safe directory name for the runner cache. -/
def sanitizeToolchain (tc : String) : String :=
  String.mk (sanitizeToolchainChars tc.toList)

private def isSourceRoot (dir : System.FilePath) : IO Bool := do
  return (← (dir / "LeanCoverage.lean").pathExists) &&
         (← (dir / "Main.lean").pathExists) &&
         (← (dir / "lakefile.lean").pathExists)

private def findSourceRoot : IO (Option System.FilePath) := do
  if let some home ← IO.getEnv "LEAN_COVERAGE_HOME" then
    let p : System.FilePath := home
    if ← isSourceRoot p then return some p
  -- Walk ancestors of the running binary (e.g. <repo>/.lake/build/bin/lean-coverage)
  let mut cur := (← IO.appPath)
  for _ in [:6] do
    match cur.parent with
    | some p =>
      if ← isSourceRoot p then return some p
      cur := p
    | none => break
  let cwd ← IO.currentDir
  if ← isSourceRoot cwd then return some cwd
  return none

private def getCacheBase : IO System.FilePath := do
  if let some xdg ← IO.getEnv "XDG_CACHE_HOME" then
    if !xdg.isEmpty then return xdg
  if let some home ← IO.getEnv "HOME" then
    if !home.isEmpty then return (System.FilePath.mk home) / ".cache"
  return "/tmp/lean-coverage-cache"

private def stripElanToolchains (val : String) : String :=
  ":".intercalate <| (val.splitOn ":").filter fun entry =>
    (entry.splitOn ".elan/toolchains").length == 1

/-- Build an environment overlay that clears toolchain-specific variables set by
    an outer `lake env` / `lake exe` invocation. -/
private def cleanToolchainEnv : IO (Array (String × Option String)) := do
  let cleanPath := (← IO.getEnv "PATH").map stripElanToolchains
  let cleanLd := (← IO.getEnv "LD_LIBRARY_PATH").map stripElanToolchains
  let cleanDyld := (← IO.getEnv "DYLD_LIBRARY_PATH").map stripElanToolchains
  return #[
    ("PATH", cleanPath),
    ("LD_LIBRARY_PATH", cleanLd),
    ("DYLD_LIBRARY_PATH", cleanDyld),
    ("ELAN_TOOLCHAIN", none),
    ("LAKE", none),
    ("LAKE_HOME", none),
    ("LAKE_CACHE_DIR", none),
    ("LEAN", none),
    ("LEAN_SYSROOT", none),
    ("LEAN_AR", none),
    ("LEAN_PATH", none),
    ("LEAN_SRC_PATH", none),
    ("LEAN_GITHASH", none)
  ]

private def writeIfChanged (dst : System.FilePath) (content : String) : IO Bool := do
  if ← dst.pathExists then
    let prev ← IO.FS.readFile dst
    if prev == content then return false
  if let some p := dst.parent then
    IO.FS.createDirAll p
  IO.FS.writeFile dst content
  return true

private def syncFileIfChanged (src dst : System.FilePath) : IO Bool := do
  let content ← IO.FS.readFile src
  writeIfChanged dst content

/-- The `.lean` files anywhere under `dir`, as paths relative to `dir`. -/
private def leanFilesUnder (dir : System.FilePath) : IO (Array System.FilePath) := do
  let n := dir.components.length
  return (← dir.walkDir).filterMap fun p =>
    if p.extension == some "lean" then some (System.mkFilePath (p.components.drop n)) else none

private def syncSources (srcRoot cacheDir : System.FilePath) (targetTc : String) : IO Bool := do
  IO.FS.createDirAll (cacheDir / "LeanCoverage")
  let mut changed := false
  changed := (← writeIfChanged (cacheDir / "lean-toolchain") (targetTc ++ "\n")) || changed
  changed := (← syncFileIfChanged (srcRoot / "lakefile.lean") (cacheDir / "lakefile.lean")) || changed
  changed := (← syncFileIfChanged (srcRoot / "LeanCoverage.lean") (cacheDir / "LeanCoverage.lean")) || changed
  changed := (← syncFileIfChanged (srcRoot / "Main.lean") (cacheDir / "Main.lean")) || changed
  -- Each module is a folder (`LeanCoverage/Analysis/Defs.lean`, …), so copy recursively
  let expectedFiles ← leanFilesUnder (srcRoot / "LeanCoverage")
  for rel in expectedFiles do
    let c ← syncFileIfChanged (srcRoot / "LeanCoverage" / rel) (cacheDir / "LeanCoverage" / rel)
    changed := c || changed
  -- Remove stale copied source files if any were deleted from srcRoot
  for rel in ← leanFilesUnder (cacheDir / "LeanCoverage") do
    if !expectedFiles.contains rel then
      IO.FS.removeFile (cacheDir / "LeanCoverage" / rel)
      changed := true
  return changed

/-- If `projectDir/lean-toolchain` specifies a different Lean version than this binary,
    build (and cache) a toolchain-matched `lean-coverage` binary via `elan` + `lake`
    and delegate execution to it. Returns `none` when no dispatch is needed. -/
def dispatchIfNeeded (projectDir : System.FilePath) (args : List String) : IO (Option UInt32) := do
  if (← IO.getEnv "LEAN_COVERAGE_NO_DISPATCH") == some "1" then
    return none
  let tcFile := projectDir / "lean-toolchain"
  if !(← tcFile.pathExists) then
    return none
  let targetTc := trimStr (← IO.FS.readFile tcFile)
  if targetTc.isEmpty then
    return none
  if extractVersion targetTc == Lean.versionString then
    return none
  let some srcRoot ← findSourceRoot
    | do
      IO.eprintln s!"Error: Target project uses toolchain '{targetTc}', but lean-coverage was built with Lean {Lean.versionString}."
      IO.eprintln "Set LEAN_COVERAGE_HOME to the lean-coverage source directory, or add lean-coverage as a Lake dependency."
      return some 2
  let cacheDir := (← getCacheBase) / "lean-coverage" / sanitizeToolchain targetTc
  let changed ← syncSources srcRoot cacheDir targetTc
  let cachedBin := cacheDir / ".lake" / "build" / "bin" / "lean-coverage"
  let cleanEnv ← cleanToolchainEnv
  if changed || !(← cachedBin.pathExists) then
    IO.eprintln s!"lean-coverage: building cached runner for toolchain {targetTc}..."
    let buildOut ← IO.Process.output {
      cmd := "elan"
      args := #["run", targetTc, "lake", "build", "lean-coverage"]
      cwd := some cacheDir
      env := cleanEnv
    }
    if buildOut.exitCode != 0 then
      IO.eprintln s!"Error: Failed to build lean-coverage for toolchain '{targetTc}':"
      if !buildOut.stdout.isEmpty then IO.eprintln buildOut.stdout
      if !buildOut.stderr.isEmpty then IO.eprintln buildOut.stderr
      -- Don't let the next run reuse a runner built from older sources
      if ← cachedBin.pathExists then IO.FS.removeFile cachedBin
      return some 2
  let child ← IO.Process.spawn {
    cmd := "elan"
    args := #["run", targetTc, cachedBin.toString] ++ args.toArray
    env := cleanEnv.push ("LEAN_COVERAGE_NO_DISPATCH", some "1")
  }
  return some (← child.wait)

end LeanCoverage.Toolchain
