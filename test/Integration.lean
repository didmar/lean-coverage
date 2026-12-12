import Lean
import LeanCoverage

open Lean
open LeanCoverage
open LeanCoverage.Analysis

private def assertTrue (name : String) (cond : Bool) (detail : String := "") : IO Bool := do
  if cond then
    IO.println s!"  PASS: {name}"
    return true
  else
    let suffix := if detail.isEmpty then "" else s!" ({detail})"
    IO.eprintln s!"  FAIL: {name}{suffix}"
    return false

private def runCliSubproc (args : Array String) : IO IO.Process.Output :=
  IO.Process.output { cmd := ".lake/build/bin/lean-coverage", args := args }

private def runCliJson (args : Array String) : IO (Except String Lean.Json) := do
  let out ← runCliSubproc (#["--format", "json"] ++ args)
  if out.exitCode != 0 then
    return .error s!"exitCode={out.exitCode}, stderr={out.stderr}"
  return Lean.Json.parse out.stdout

private def jsonModuleNames (json : Lean.Json) : Array String :=
  match json.getObjValD "modules" with
  | .arr mods => mods.filterMap fun (m : Lean.Json) => (m.getObjValAs? String "moduleName").toOption
  | _ => #[]

private def jsonAllDecls (json : Lean.Json) : Array Lean.Json :=
  match json.getObjValD "modules" with
  | .arr mods => mods.foldl (init := #[]) fun acc (m : Lean.Json) =>
    match m.getObjValD "declarations" with
    | .arr ds => acc ++ ds
    | _ => acc
  | _ => #[]

private def jsonDeclNames (json : Lean.Json) (kindFilter? : Option String := none) : Array String :=
  (jsonAllDecls json).filterMap fun (d : Lean.Json) =>
    let name? := (d.getObjValAs? String "name").toOption
    let kind? := (d.getObjValAs? String "kind").toOption
    match kindFilter? with
    | some k => if kind? == some k then name? else none
    | none => name?

private def jsonDeclStatus (json : Lean.Json) (declName : String) : Option String :=
  (jsonAllDecls json).findSome? fun (d : Lean.Json) =>
    if (d.getObjValAs? String "name").toOption == some declName then
      (d.getObjValAs? String "status").toOption
    else none

private def jsonUncoveredNames (json : Lean.Json) : Array String :=
  match json.getObjValD "uncoveredDefinitions" with
  | .arr a => a.filterMap fun (item : Lean.Json) => (item.getObjValAs? String "name").toOption
  | _ => #[]

/-- Compile a small set of temporary `.lean` files into `.olean` files under
    `/tmp/opencode/lean-coverage-test/<fixtureName>/.lake/build/lib/lean` so we can
    run end-to-end tests against isolated synthetic projects. -/
private def buildFixture (fixtureName : String) (modules : List (Name × String)) : IO System.FilePath := do
  let root : System.FilePath := s!"/tmp/opencode/lean-coverage-test/{fixtureName}"
  let buildDir := root / ".lake" / "build" / "lib" / "lean"
  let srcDir := root / "src"
  if ← root.pathExists then
    IO.FS.removeDirAll root
  IO.FS.createDirAll buildDir
  IO.FS.createDirAll srcDir
  let existingLeanPath := (← IO.getEnv "LEAN_PATH").getD ""
  let leanPath :=
    if existingLeanPath.isEmpty then buildDir.toString
    else s!"{buildDir.toString}:{existingLeanPath}"
  for (modName, content) in modules do
    let relPath := System.FilePath.mk (modName.toString.replace "." "/")
    let srcFile := srcDir / (relPath.withExtension "lean")
    let oleanFile := buildDir / (relPath.withExtension "olean")
    if let some p := srcFile.parent then IO.FS.createDirAll p
    if let some p := oleanFile.parent then IO.FS.createDirAll p
    IO.FS.writeFile srcFile content
    let out ← IO.Process.output {
      cmd := "lean"
      args := #["-R", srcDir.toString, "-o", oleanFile.toString, srcFile.toString]
      env := #[("LEAN_PATH", some leanPath)]
    }
    if out.exitCode != 0 then
      throw <| IO.userError s!"Failed to compile fixture module {modName}:\n{out.stdout}\n{out.stderr}"
  return root

/-- Tests for Issue #1: `loadProjectEnv` must load environment extensions (`loadExts := true`)
    so that `isInstanceCore`, `isMatcherCore`, and `isClass` work on imported modules. -/
private unsafe def testEnvExtensionsLoaded : IO Bool := do
  IO.println "Running: testEnvExtensionsLoaded (Issue #1)"
  let projDir ← buildFixture "env_exts" [
    (`ExtMod,
      "inductive Tag where | a | b deriving BEq\n" ++
      "instance instToStrTag : ToString Tag := ⟨fun | .a => \"a\" | .b => \"b\"⟩\n" ++
      "def tagLabel : Tag → String | .a => \"A\" | .b => \"B\"\n")
  ]
  let env ← loadProjectEnv projDir
  let mut ok := true

  ok := (← assertTrue "isInstanceCore detects explicit instance (instToStrTag)"
    (Lean.Meta.isInstanceCore env `instToStrTag)) && ok
  ok := (← assertTrue "isInstanceCore detects derived instance (instBEqTag)"
    (Lean.Meta.isInstanceCore env `instBEqTag)) && ok

  let instKind := (env.find? `instToStrTag).map (classifyDecl env)
  ok := (← assertTrue "classifyDecl classifies instToStrTag as .inst"
    (instKind == some .inst) s!"got {repr instKind}") && ok

  let clsKind := (env.find? `ToString).map (classifyDecl env)
  ok := (← assertTrue "classifyDecl classifies ToString as .cls"
    (clsKind == some .cls) s!"got {repr clsKind}") && ok

  let hasAnyMatcher := env.constants.map₁.fold (init := false) fun acc name _ =>
    acc || Lean.Meta.isMatcherCore env name
  ok := (← assertTrue "isMatcherCore detects matchers in loaded environment" hasAnyMatcher) && ok

  match ← runCliJson #["--include", "instances", "--module", "LeanCoverage.Types.Defs"] with
  | .error e =>
    ok := (← assertTrue "CLI --include instances succeeds on LeanCoverage.Types.Defs" false e) && ok
  | .ok json =>
    let insts := jsonDeclNames json (some "instance")
    ok := (← assertTrue "CLI --include instances finds DeclKind.instToString"
      (insts.contains "LeanCoverage.DeclKind.instToString") s!"got {repr insts}") && ok

  match ← runCliJson #["--include", "defs", "--module", "LeanCoverage.Types.Defs"] with
  | .error e =>
    ok := (← assertTrue "CLI --include defs succeeds on LeanCoverage.Types" false e) && ok
  | .ok json =>
    let names := jsonDeclNames json
    ok := (← assertTrue "CLI --include defs excludes explicit instances (DeclKind.instToString)"
      (!names.contains "LeanCoverage.DeclKind.instToString")) && ok
    ok := (← assertTrue "CLI --include defs excludes derived instances (instBEqDeclKind)"
      (!names.contains "LeanCoverage.instBEqDeclKind")) && ok

  return ok

/-- Tests for Issue #2: `collectCoveredDefs` must exclude compiler-generated theorems
    (such as `*.eq_1`, `*.eq_def`) so they do not falsely mark definitions as covered. -/
private unsafe def testExcludedTheoremsDoNotCoverDefs : IO Bool := do
  IO.println "Running: testExcludedTheoremsDoNotCoverDefs (Issue #2)"
  let projDir ← buildFixture "excluded_eq_lemmas" [
    (`EqLemmaMod,
      "def helper (n : Nat) : Nat := n + 1\n" ++
      "def caller (n : Nat) : Nat := helper n\n" ++
      -- `simp [caller]` generates `caller.eq_1 : ∀ n, caller n = helper n`,
      -- whose type mentions `helper`, even though no user theorem mentions `helper`.
      "theorem caller_zero : caller 0 = 1 := by simp [caller, helper]\n")
  ]
  let mut ok := true
  match ← runCliJson #["--project", projDir.toString] with
  | .error e =>
    ok := (← assertTrue "CLI succeeds on excluded_eq_lemmas fixture" false e) && ok
  | .ok json =>
    let uncovered := jsonUncoveredNames json
    let summary := json.getObjValD "summary"
    let cov := (summary.getObjValAs? Nat "defCovCovered").toOption
    let tot := (summary.getObjValAs? Nat "defCovTotal").toOption
    ok := (← assertTrue "helper is reported as uncovered (not covered by caller.eq_1)"
      (uncovered.contains "helper") s!"got uncovered={repr uncovered}") && ok
    ok := (← assertTrue "caller remains covered by user theorem caller_zero"
      (!uncovered.contains "caller") s!"got uncovered={repr uncovered}") && ok
    ok := (← assertTrue "def coverage is 1/2 (not 2/2)"
      (cov == some 1 && tot == some 2) s!"got {repr cov}/{repr tot}") && ok

  return ok

/-- Tests for Issue #3: invalid or out-of-range `--min-coverage` values must fail with
    a non-zero exit code instead of silently passing or misbehaving. -/
private unsafe def testMinCoverageValidation : IO Bool := do
  IO.println "Running: testMinCoverageValidation (Issue #3)"
  let mut ok := true

  for bad in ["80%", "abc", ".8", "-0.5", ""] do
    let out ← runCliSubproc #["--min-coverage", bad, "--format", "oneline"]
    ok := (← assertTrue s!"--min-coverage {repr bad} fails with exit code 2"
      (out.exitCode == 2) s!"got exit code {out.exitCode}") && ok

  for bad in ["80", "1.5"] do
    let out ← runCliSubproc #["--min-coverage", bad, "--format", "oneline"]
    ok := (← assertTrue s!"--min-coverage {repr bad} fails with exit code 2 (out of range)"
      (out.exitCode == 2) s!"got exit code {out.exitCode}") && ok

  let goodOut ← runCliSubproc #["--min-coverage", "1.0", "--format", "oneline"]
  ok := (← assertTrue "--min-coverage 1.0 passes with exit code 0"
    (goodOut.exitCode == 0) s!"got exit code {goodOut.exitCode}") && ok

  return ok

/-- Tests for Issue #4: projects with multiple executables (both defining `main`)
    must not crash `analyzeProject`, and `--exclude-module` must omit excluded
    modules from the report (they are still loaded, in a separate batch). -/
private unsafe def testMultiExeProject : IO Bool := do
  IO.println "Running: testMultiExeProject (Issue #4)"
  let projDir ← buildFixture "multi_exe" [
    (`Lib, "def double (n : Nat) : Nat := n + n\ntheorem double_zero : double 0 = 0 := rfl\n"),
    (`MainA, "import Lib\ndef main : IO Unit := IO.println (double 1)\n"),
    (`MainB, "import Lib\ndef main : IO Unit := IO.println (double 2)\n")
  ]
  let mut ok := true

  match ← runCliJson #["--project", projDir.toString] with
  | .error e =>
    ok := (← assertTrue "CLI succeeds on multi-exe project" false e) && ok
  | .ok json =>
    let summary := json.getObjValD "summary"
    let total := (summary.getObjValAs? Nat "totalDeclarations").toOption
    let proven := (summary.getObjValAs? Nat "proven").toOption
    let defCov := (summary.getObjValAs? Nat "defCovCovered").toOption
    let defTot := (summary.getObjValAs? Nat "defCovTotal").toOption
    let allCov := (summary.getObjValAs? Nat "allDefCovCovered").toOption
    let allTot := (summary.getObjValAs? Nat "allDefCovTotal").toOption
    ok := (← assertTrue "CLI succeeds on multi-exe project (1 theorem proven)"
      (total == some 1 && proven == some 1) s!"got total={repr total}, proven={repr proven}") && ok
    ok := (← assertTrue "CLI covers Lib.double (1/1 pure defs, 1/3 all defs with 2 IO mains)"
      (defCov == some 1 && defTot == some 1 && allCov == some 1 && allTot == some 3)
      s!"got pure={repr defCov}/{repr defTot}, all={repr allCov}/{repr allTot}") && ok

  match ← runCliJson #["--project", projDir.toString, "--exclude-module", "MainB"] with
  | .error e =>
    ok := (← assertTrue "CLI with --exclude-module MainB succeeds" false e) && ok
  | .ok json =>
    let mods := jsonModuleNames json
    ok := (← assertTrue "CLI with --exclude-module MainB omits MainB"
      (!mods.contains "MainB" && mods.contains "Lib" && mods.contains "MainA")
      s!"got modules {repr mods}") && ok

  return ok

/-- Tests for Issue #5: `native_decide` proofs must be classified as `.trusted`
    (not `.axiomatic`) under `--strict`. -/
private unsafe def testTrustedStatus : IO Bool := do
  IO.println "Running: testTrustedStatus (Issue #5)"
  let projDir ← buildFixture "trusted_status" [
    (`TrustedTest,
      "axiom userAx : True\n" ++
      "theorem t_pure : 1 + 1 = 2 := rfl\n" ++
      "theorem t_native : (List.range 5).length = 5 := by native_decide\n" ++
      "theorem t_userAx : True := userAx\n")
  ]
  let mut ok := true

  match ← runCliJson #["--project", projDir.toString, "--strict"] with
  | .error e =>
    ok := (← assertTrue "CLI --strict succeeds on trusted_status fixture" false e) && ok
  | .ok json =>
    ok := (← assertTrue "t_pure is proven under --strict"
      (jsonDeclStatus json "t_pure" == some "proven") s!"got {repr (jsonDeclStatus json "t_pure")}") && ok
    ok := (← assertTrue "t_native (native_decide) is trusted under --strict"
      (jsonDeclStatus json "t_native" == some "trusted") s!"got {repr (jsonDeclStatus json "t_native")}") && ok
    ok := (← assertTrue "t_userAx (user axiom) is axiomatic under --strict"
      (jsonDeclStatus json "t_userAx" == some "axiomatic") s!"got {repr (jsonDeclStatus json "t_userAx")}") && ok
    let trusted := ((json.getObjValD "summary").getObjValAs? Nat "trusted").toOption
    ok := (← assertTrue "summary.trusted == 1 under --strict"
      (trusted == some 1) s!"got trusted={repr trusted}") && ok

  return ok

/-- Tests for Issue #6: user definitions whose names start with `inst` (like `install`,
    `instantiate`) must NOT be excluded from definition coverage, while derived instances
    and their sub-definitions (`instBEqBox.beq`, etc.) remain excluded. -/
private unsafe def testInstPrefixedUserDefs : IO Bool := do
  IO.println "Running: testInstPrefixedUserDefs (Issue #6)"
  let projDir ← buildFixture "inst_prefix" [
    (`InstTest,
      "structure Box where\n  val : Nat\n  deriving BEq, Repr\n" ++
      "instance customToString : ToString Box := ⟨fun b => toString b.val⟩\n" ++
      "def install (n : Nat) : Nat := n + 1\n" ++
      "def instantiate (n : Nat) : Nat := n * 2\n")
  ]
  let mut ok := true
  match ← runCliJson #["--project", projDir.toString] with
  | .error e =>
    ok := (← assertTrue "CLI succeeds on inst_prefix fixture" false e) && ok
  | .ok json =>
    let uncovered := jsonUncoveredNames json
    let defTot := ((json.getObjValD "summary").getObjValAs? Nat "defCovTotal").toOption
    ok := (← assertTrue "user def `install` is tracked in definition coverage"
      (uncovered.contains "install") s!"got uncovered={repr uncovered}") && ok
    ok := (← assertTrue "user def `instantiate` is tracked in definition coverage"
      (uncovered.contains "instantiate") s!"got uncovered={repr uncovered}") && ok
    ok := (← assertTrue "only the 2 user defs are tracked (instances & derived helpers excluded)"
      (defTot == some 2) s!"got defCovTotal={repr defTot}, uncovered={repr uncovered}") && ok

  return ok

/-- Tests for Issue #7: `--include defs` must exclude structure projections and
    auto-generated definitions (`mk.noConfusion`, `ctorElimType`, derived instance helpers). -/
private unsafe def testIncludeDefsFiltersAutoGenerated : IO Bool := do
  IO.println "Running: testIncludeDefsFiltersAutoGenerated (Issue #7)"
  let projDir ← buildFixture "include_defs" [
    (`DefsTest,
      "structure Point where\n  x : Nat\n  y : Nat\n  deriving BEq, Repr\n" ++
      "inductive Color where\n  | red | green | blue\n  deriving BEq\n" ++
      "def origin : Point := ⟨0, 0⟩\n")
  ]
  let mut ok := true
  match ← runCliJson #["--project", projDir.toString, "--include", "defs"] with
  | .error e =>
    ok := (← assertTrue "CLI --include defs succeeds on include_defs fixture" false e) && ok
  | .ok json =>
    let defNames := jsonDeclNames json (some "definition")
    ok := (← assertTrue "--include defs reports only user def `origin` (excludes projections & auto-generated defs)"
      (defNames == #["origin"]) s!"got defNames={repr defNames}") && ok
  return ok

/-- Tests for Issue #8: terminal output under `--strict` must report trusted and
    axiomatic counts and list the affected declarations. -/
private unsafe def testTerminalStrictOutput : IO Bool := do
  IO.println "Running: testTerminalStrictOutput (Issue #8)"
  let projDir ← buildFixture "terminal_strict" [
    (`StrictReport,
      "axiom userAx : True\n" ++
      "theorem t_pure : 1 + 1 = 2 := rfl\n" ++
      "theorem t_native : (List.range 5).length = 5 := by native_decide\n" ++
      "theorem t_userAx : True := userAx\n")
  ]
  let out ← runCliSubproc #["--strict", "--project", projDir.toString]
  let mut ok := true
  ok := (← assertTrue "CLI exited with 0" (out.exitCode == 0)
    s!"exitCode={out.exitCode}, stderr={out.stderr}") && ok
  let containsSubstr (haystack needle : String) : Bool :=
    (haystack.splitOn needle).length > 1
  ok := (← assertTrue "terminal output includes Trusted column/section"
    (containsSubstr out.stdout "Trusted") s!"stdout:\n{out.stdout}") && ok
  ok := (← assertTrue "terminal output lists trusted declaration `t_native`"
    (containsSubstr out.stdout "t_native") s!"stdout:\n{out.stdout}") && ok
  ok := (← assertTrue "terminal output includes Axiomatic column/section"
    (containsSubstr out.stdout "Axiom") s!"stdout:\n{out.stdout}") && ok
  ok := (← assertTrue "terminal output lists axiomatic declaration `t_userAx`"
    (containsSubstr out.stdout "t_userAx") s!"stdout:\n{out.stdout}") && ok
  return ok

/-- Tests for Issue #9: scoping the report with `--module` to a library module must
    still count theorems in separate proof modules toward definition coverage. -/
private unsafe def testModuleFilterPreservesDefCoverage : IO Bool := do
  IO.println "Running: testModuleFilterPreservesDefCoverage (Issue #9)"
  let projDir ← buildFixture "mod_filter_def_cov" [
    (`MyLib, "def inc (n : Nat) : Nat := n + 1\ndef unused (n : Nat) : Nat := n\n"),
    (`MyLibProofs, "import MyLib\ntheorem inc_zero : inc 0 = 1 := rfl\n")
  ]
  let mut ok := true
  match ← runCliJson #["--project", projDir.toString, "--module", "MyLib"] with
  | .error e =>
    ok := (← assertTrue "CLI --module MyLib succeeds" false e) && ok
  | .ok json =>
    let mods := jsonModuleNames json
    let summary := json.getObjValD "summary"
    let defCov := (summary.getObjValAs? Nat "defCovCovered").toOption
    let defTot := (summary.getObjValAs? Nat "defCovTotal").toOption
    ok := (← assertTrue "--module MyLib reports only MyLib module"
      (mods == #["MyLib"]) s!"got modules={repr mods}") && ok
    ok := (← assertTrue "--module MyLib still counts theorem in MyLibProofs toward def coverage (1/2)"
      (defTot == some 2 && defCov == some 1) s!"got {repr defCov}/{repr defTot}") && ok
  return ok

/-- Tests for Issue #10: `projectName` must resolve cleanly for trailing slashes, `./`, and `/.`. -/
private unsafe def testProjectNameResolution : IO Bool := do
  IO.println "Running: testProjectNameResolution (Issue #10)"
  let projDir ← buildFixture "proj_name_test" [
    (`NameMod, "theorem ok : True := trivial\n")
  ]
  let mut ok := true

  match ← runCliJson #["--project", s!"{projDir}/"] with
  | .error e => ok := (← assertTrue "projectName resolves with trailing slash" false e) && ok
  | .ok json =>
    let n := (json.getObjValAs? String "projectName").toOption
    ok := (← assertTrue "projectName resolves with trailing slash"
      (n == some "proj_name_test") s!"got {repr n}") && ok

  match ← runCliJson #["--project", s!"{projDir}/."] with
  | .error e => ok := (← assertTrue "projectName resolves with trailing '/.'" false e) && ok
  | .ok json =>
    let n := (json.getObjValAs? String "projectName").toOption
    ok := (← assertTrue "projectName resolves with trailing '/.'"
      (n == some "proj_name_test") s!"got {repr n}") && ok

  let expectedCwd := (← IO.FS.realPath ".").fileName.getD ""
  match ← runCliJson #["--project", "./"] with
  | .error e => ok := (← assertTrue "projectName resolves for './'" false e) && ok
  | .ok json =>
    let n := (json.getObjValAs? String "projectName").toOption
    ok := (← assertTrue "projectName resolves for './'"
      (n == some expectedCwd) s!"got {repr n}, expected {repr expectedCwd}") && ok

  return ok

/-- Tests for Issue #11: bare user `axiom` declarations must be classified as `.axiomatic`
    (never `.proven`), even in default non-strict mode, while theorems using them still
    follow `--strict`. -/
private unsafe def testBareAxiomStatus : IO Bool := do
  IO.println "Running: testBareAxiomStatus (Issue #11)"
  let projDir ← buildFixture "bare_axiom" [
    (`AxiomMod,
      "axiom assumedClaim : True\n" ++
      "theorem usesClaim : True := assumedClaim\n" ++
      "theorem pureThm : 1 = 1 := rfl\n")
  ]
  let mut ok := true

  match ← runCliJson #["--project", projDir.toString] with
  | .error e => ok := (← assertTrue "CLI succeeds on bare_axiom fixture" false e) && ok
  | .ok json =>
    ok := (← assertTrue "bare axiom `assumedClaim` is axiomatic in default mode (not proven)"
      (jsonDeclStatus json "assumedClaim" == some "axiomatic")
      s!"got {repr (jsonDeclStatus json "assumedClaim")}") && ok
    ok := (← assertTrue "theorem `usesClaim` depending on axiom is proven in default mode"
      (jsonDeclStatus json "usesClaim" == some "proven")
      s!"got {repr (jsonDeclStatus json "usesClaim")}") && ok
    ok := (← assertTrue "theorem `pureThm` is proven in default mode"
      (jsonDeclStatus json "pureThm" == some "proven")
      s!"got {repr (jsonDeclStatus json "pureThm")}") && ok

  match ← runCliJson #["--project", projDir.toString, "--strict"] with
  | .error e => ok := (← assertTrue "CLI --strict succeeds on bare_axiom fixture" false e) && ok
  | .ok json =>
    ok := (← assertTrue "bare axiom `assumedClaim` is axiomatic in strict mode"
      (jsonDeclStatus json "assumedClaim" == some "axiomatic")
      s!"got {repr (jsonDeclStatus json "assumedClaim")}") && ok
    ok := (← assertTrue "theorem `usesClaim` is axiomatic in strict mode"
      (jsonDeclStatus json "usesClaim" == some "axiomatic")
      s!"got {repr (jsonDeclStatus json "usesClaim")}") && ok

  return ok

/-- Tests for Issue #12: `analyzeProject` must memoize transitive axiom collection across
    declarations (fast on projects importing `Lean`, and exact even on cyclic inductive types). -/
private unsafe def testAxiomCachingPerfAndExactness : IO Bool := do
  IO.println "Running: testAxiomCachingPerfAndExactness (Issue #12)"
  let mut ok := true

  -- 1. Performance: 100 theorems referencing Lean.Environment & Lean.MetaM.
  --    Without caching this takes ~12s; with Tarjan SCC memoization the compiled CLI finishes in <5s.
  let mut benchSrc := "import Lean\nopen Lean\n"
  for i in [:100] do
    benchSrc := benchSrc ++ s!"theorem thm_{i} (e : Environment) (m : MetaM Unit) : e = e ∧ m = m := ⟨rfl, rfl⟩\n"
  let benchDir ← buildFixture "axiom_cache_perf" [(`BenchCache, benchSrc)]
  let t0 ← IO.monoMsNow
  let cliOut ← runCliSubproc #["--project", benchDir.toString, "--format", "oneline"]
  let elapsedMs := (← IO.monoMsNow) - t0
  ok := (← assertTrue "compiled CLI succeeds on 100-theorem Lean-importing fixture"
    (cliOut.exitCode == 0) s!"exitCode={cliOut.exitCode}, stderr={cliOut.stderr}") && ok
  ok := (← assertTrue s!"compiled CLI analyzes 100 Lean-importing theorems in < 5000ms (took {elapsedMs}ms)"
    (elapsedMs < 5000) s!"took {elapsedMs}ms") && ok

  -- 2. Exactness on cyclic inductive types with an axiom in a second constructor
  let projDir ← buildFixture "axiom_cycle" [
    (`CycleMod,
      "axiom secretAx : Prop\n" ++
      "inductive Tree where\n" ++
      "  | branch (t : Tree)\n" ++
      "  | leaf (h : secretAx)\n" ++
      "theorem useBranch (t : Tree) : Tree.branch t = Tree.branch t := rfl\n" ++
      "theorem useLeaf (h : secretAx) : Tree.leaf h = Tree.leaf h := rfl\n")
  ]
  match ← runCliJson #["--project", projDir.toString, "--strict"] with
  | .error e => ok := (← assertTrue "CLI succeeds on axiom_cycle fixture" false e) && ok
  | .ok json =>
    let cycleEnv ← loadProjectEnv projDir
    for d in jsonAllDecls json do
      if let some dName := (d.getObjValAs? String "name").toOption then
        let actual := match d.getObjValD "axioms" with
          | .arr xs => (xs.filterMap fun (x : Lean.Json) => x.getStr?.toOption).qsort (· < ·)
          | _ => #[]
        let expected := (getAxioms cycleEnv (Name.mkSimple dName)).map (·.toString) |>.qsort (· < ·)
        ok := (← assertTrue s!"cached axioms match getAxioms for {dName}"
          (actual == expected) s!"expected={repr expected}, actual={repr actual}") && ok

  return ok

/-- Tests for Issue #17: auxiliary recursor sub-declarations (`*.brecOn*.eq`, `*.brecOn*.go`)
    generated for recursive/nested inductives must be excluded from both proof and def coverage. -/
private unsafe def testAuxRecursorSubDeclsExcluded : IO Bool := do
  IO.println "Running: testAuxRecursorSubDeclsExcluded (Issue #17)"
  let projDir ← buildFixture "aux_rec_subdecls" [
    (`NestedInd,
      "inductive JsonVal where\n" ++
      "  | str (s : String)\n" ++
      "  | arr (xs : List JsonVal)\n" ++
      "def isStr : JsonVal → Bool\n" ++
      "  | .str _ => true\n" ++
      "  | _ => false\n")
  ]
  let mut ok := true

  match ← runCliJson #["--project", projDir.toString] with
  | .error e => ok := (← assertTrue "CLI succeeds on aux_rec_subdecls fixture" false e) && ok
  | .ok json =>
    let summary := json.getObjValD "summary"
    let total := (summary.getObjValAs? Nat "totalDeclarations").toOption
    let defCov := (summary.getObjValAs? Nat "defCovCovered").toOption
    let defTot := (summary.getObjValAs? Nat "defCovTotal").toOption
    ok := (← assertTrue "no brecOn*.eq theorems leak into proof coverage (total == 0)"
      (total == some 0) s!"got decls={repr (jsonDeclNames json)}") && ok
    ok := (← assertTrue "no brecOn*.go defs leak into def coverage (0/1 covered)"
      (defTot == some 1 && defCov == some 0)
      s!"got {repr defCov}/{repr defTot}, uncovered={repr (jsonUncoveredNames json)}") && ok

  match ← runCliJson #["--project", projDir.toString, "--include", "defs"] with
  | .error e => ok := (← assertTrue "CLI --include defs succeeds on aux_rec_subdecls fixture" false e) && ok
  | .ok json =>
    let defNames := jsonDeclNames json
    ok := (← assertTrue "--include defs reports only user def `isStr` (no brecOn*.go or brecOn*.eq)"
      (defNames == #["isStr"]) s!"got defNames={repr defNames}") && ok

  return ok

/-- Tests for Issue #18: stale `.olean` files whose `.lean` source file was deleted
    must not be discovered or analyzed. -/
private unsafe def testStaleOleanIgnored : IO Bool := do
  IO.println "Running: testStaleOleanIgnored (Issue #18)"
  let projDir ← buildFixture "stale_olean" [
    (`ActiveMod, "def activeFn (n : Nat) : Nat := n + 1\ntheorem active_ok : activeFn 0 = 1 := rfl\n"),
    (`DeletedMod, "def ghostFn (n : Nat) : Nat := n\ntheorem ghost_sorry : ghostFn 0 = 1 := by sorry\n")
  ]
  IO.FS.removeFile (projDir / "src" / "DeletedMod.lean")

  let mut ok := true
  match ← runCliJson #["--project", projDir.toString] with
  | .error e => ok := (← assertTrue "CLI succeeds on stale_olean fixture" false e) && ok
  | .ok json =>
    let mods := jsonModuleNames json
    let summary := json.getObjValD "summary"
    let total := (summary.getObjValAs? Nat "totalDeclarations").toOption
    let proven := (summary.getObjValAs? Nat "proven").toOption
    let sry := (summary.getObjValAs? Nat "sorry").toOption
    let defCov := (summary.getObjValAs? Nat "defCovCovered").toOption
    let defTot := (summary.getObjValAs? Nat "defCovTotal").toOption
    ok := (← assertTrue "deleted module `DeletedMod` is not included in results"
      (!mods.contains "DeletedMod" && mods.contains "ActiveMod")
      s!"got modules={repr mods}") && ok
    ok := (← assertTrue "stale sorry theorem is not counted (1/1 proven, 0 sorry)"
      (total == some 1 && proven == some 1 && sry == some 0)
      s!"got total={repr total}, proven={repr proven}, sorry={repr sry}") && ok
    ok := (← assertTrue "stale def is not counted in definition coverage (1/1)"
      (defTot == some 1 && defCov == some 1)
      s!"got {repr defCov}/{repr defTot}") && ok

  return ok

/-- Tests for multi-version support: running the `lean-coverage` binary against
    a project compiled with another Lean toolchain (e.g. v4.36.0) must automatically
    dispatch to a toolchain-matched cached runner and output clean JSON. -/
private unsafe def testCrossToolchainProject : IO Bool := do
  IO.println "Running: testCrossToolchainProject (Multi-version)"
  let elanOut ← IO.Process.output { cmd := "elan", args := #["toolchain", "list"] }
  if elanOut.exitCode != 0 then
    IO.println "  SKIP: elan not available"
    return true
  let otherToolchain? := (elanOut.stdout.splitOn "\n").find? fun line =>
    let tc := (line.splitOn " ").headD ""
    !tc.isEmpty && !(tc.endsWith Lean.versionString) && !(tc.endsWith s!"v{Lean.versionString}")
  let some otherTc := otherToolchain?
    | do
      IO.println "  SKIP: no alternate elan toolchain installed"
      return true
  let otherTc := (otherTc.splitOn " ").headD otherTc

  let root : System.FilePath := "/tmp/opencode/lean-coverage-test/cross_toolchain"
  let buildDir := root / ".lake" / "build" / "lib" / "lean"
  let srcDir := root / "src"
  if ← root.pathExists then IO.FS.removeDirAll root
  IO.FS.createDirAll buildDir
  IO.FS.createDirAll srcDir
  IO.FS.writeFile (root / "lean-toolchain") (otherTc ++ "\n")
  let srcFile := srcDir / "CrossMod.lean"
  let oleanFile := buildDir / "CrossMod.olean"
  IO.FS.writeFile srcFile (
    "def helper (n : Nat) : Nat := n + 1\n" ++
    "def unusedHelper (n : Nat) : Nat := n + 2\n" ++
    "theorem helper_zero : helper 0 = 1 := rfl\n" ++
    "theorem native_ok : (List.range 4).length = 4 := by native_decide\n" ++
    "theorem todo_thm : 1 = 2 := by sorry\n"
  )
  let cleanPath := match ← IO.getEnv "PATH" with
    | some p => some (":".intercalate ((p.splitOn ":").filter fun e => (e.splitOn ".elan/toolchains").length == 1))
    | none => none
  let cleanLd := match ← IO.getEnv "LD_LIBRARY_PATH" with
    | some p => some (":".intercalate ((p.splitOn ":").filter fun e => (e.splitOn ".elan/toolchains").length == 1))
    | none => none
  let cleanEnv : Array (String × Option String) := #[
    ("PATH", cleanPath), ("LD_LIBRARY_PATH", cleanLd),
    ("ELAN_TOOLCHAIN", none), ("LAKE", none), ("LAKE_HOME", none), ("LAKE_CACHE_DIR", none),
    ("LEAN", none), ("LEAN_SYSROOT", none), ("LEAN_AR", none),
    ("LEAN_PATH", none), ("LEAN_SRC_PATH", none), ("LEAN_GITHASH", none)
  ]
  let compileOut ← IO.Process.output {
    cmd := "elan"
    args := #["run", otherTc, "lean", "-R", srcDir.toString, "-o", oleanFile.toString, srcFile.toString]
    env := cleanEnv
  }
  if compileOut.exitCode != 0 then
    throw <| IO.userError s!"Failed to compile cross-toolchain fixture with {otherTc}:\n{compileOut.stdout}\n{compileOut.stderr}"

  let mut ok := true
  match ← runCliJson #["--project", root.toString, "--strict"] with
  | .error e =>
    ok := (← assertTrue s!"CLI succeeds on {otherTc} project and outputs valid JSON" false e) && ok
  | .ok json =>
    let summary := json.getObjValD "summary"
    let proven := (summary.getObjValAs? Nat "proven").toOption
    let sry := (summary.getObjValAs? Nat "sorry").toOption
    let trusted := (summary.getObjValAs? Nat "trusted").toOption
    let defCov := (summary.getObjValAs? Nat "defCovCovered").toOption
    let defTot := (summary.getObjValAs? Nat "defCovTotal").toOption
    ok := (← assertTrue s!"cross-toolchain report ({otherTc}) has proven=1, sorry=1, trusted=1"
      (proven == some 1 && sry == some 1 && trusted == some 1)
      s!"got proven={repr proven}, sorry={repr sry}, trusted={repr trusted}") && ok
    ok := (← assertTrue "cross-toolchain report has defCoverage 1/2"
      (defCov == some 1 && defTot == some 2)
      s!"got {repr defCov}/{repr defTot}") && ok

  return ok

/-- Tests for pure def coverage (main) vs all-def coverage (extra), plus excluding
    `unsafe` defs and `where`-block helper sub-defs. -/
private unsafe def testPureVsAllDefCoverage : IO Bool := do
  IO.println "Running: testPureVsAllDefCoverage"
  let projDir ← buildFixture "pure_vs_all_defs" [
    (`PureMod,
      "def pureCovered (n : Nat) : Nat := go n\n" ++
      "where\n" ++
      "  go (k : Nat) : Nat := k + 1\n" ++
      "def pureUncovered (n : Nat) : Nat := n * 2\n" ++
      "def ioAction : IO Unit := IO.println \"hi\"\n" ++
      "def baseIoAction : BaseIO Nat := pure 0\n" ++
      "unsafe def unsafeFn : Nat := 42\n" ++
      "theorem pureCovered_zero : pureCovered 0 = 1 := rfl\n")
  ]
  let mut ok := true

  match ← runCliJson #["--project", projDir.toString] with
  | .error e =>
    ok := (← assertTrue "CLI --format json succeeds on pure_vs_all_defs" false e) && ok
  | .ok json =>
    let summary := json.getObjValD "summary"
    let pureCov := (summary.getObjValAs? Nat "defCovCovered").toOption
    let pureTot := (summary.getObjValAs? Nat "defCovTotal").toOption
    let allCov := (summary.getObjValAs? Nat "allDefCovCovered").toOption
    let allTot := (summary.getObjValAs? Nat "allDefCovTotal").toOption
    let uncovered := jsonUncoveredNames json
    let uncoveredIO := match json.getObjValD "uncoveredIODefinitions" with
      | .arr a => a.filterMap fun (item : Lean.Json) => (item.getObjValAs? String "name").toOption
      | _ => #[]

    -- Pure defs: pureCovered (covered) + pureUncovered (uncovered) = 1/2
    -- (where-helper `pureCovered.go`, `unsafeFn`, and IO defs excluded from pure count)
    ok := (← assertTrue "pure def coverage is 1/2 (excludes IO, unsafe, and where-helper)"
      (pureCov == some 1 && pureTot == some 2)
      s!"got pure={repr pureCov}/{repr pureTot}, uncovered={repr uncovered}") && ok
    -- All safe defs: 2 pure + 2 IO = 1/4 (excludes unsafeFn and where-helper)
    ok := (← assertTrue "all-def coverage is 1/4 (includes IO, excludes unsafe and where-helper)"
      (allCov == some 1 && allTot == some 4)
      s!"got all={repr allCov}/{repr allTot}") && ok
    ok := (← assertTrue "uncoveredDefinitions contains only pureUncovered"
      (uncovered == #["pureUncovered"]) s!"got uncovered={repr uncovered}") && ok
    ok := (← assertTrue "uncoveredIODefinitions contains baseIoAction and ioAction"
      (uncoveredIO.contains "ioAction" && uncoveredIO.contains "baseIoAction" && uncoveredIO.size == 2)
      s!"got uncoveredIO={repr uncoveredIO}") && ok

  -- Terminal output shows both pure def coverage (50.0%) and all-def coverage (25.0%)
  let termOut ← runCliSubproc #["--project", projDir.toString, "--format", "terminal"]
  let hasSubstr (s sub : String) : Bool := (s.splitOn sub).length > 1
  ok := (← assertTrue "terminal output shows pure def coverage (50.0%) and all-def coverage (25.0%)"
    (hasSubstr termOut.stdout "50.0%" && hasSubstr termOut.stdout "25.0%")
    s!"stdout:\n{termOut.stdout}") && ok

  -- Oneline output shows both pure and all def coverage
  let lineOut ← runCliSubproc #["--project", projDir.toString, "--format", "oneline"]
  ok := (← assertTrue "oneline output shows pure def coverage (50.0%) and all-def coverage (25.0%)"
    (hasSubstr lineOut.stdout "50.0%" && hasSubstr lineOut.stdout "25.0%")
    s!"stdout:\n{lineOut.stdout}") && ok

  return ok

/-- Tests for direct vs. transitive `sorry` reporting. -/
private unsafe def testDirectVsTransitiveSorry : IO Bool := do
  IO.println "Running: testDirectVsTransitiveSorry"
  let projDir ← buildFixture "direct_vs_transitive_sorry" [
    (`SorryChain,
      "theorem leaf_sorry : 1 = 2 := by sorry\n" ++
      "theorem mid_uses_leaf : 1 = 2 := leaf_sorry\n" ++
      "theorem top_uses_mid : 2 = 1 := mid_uses_leaf.symm\n" ++
      "theorem good_thm : 1 = 1 := rfl\n")
  ]
  let mut ok := true
  let hasSubstr (s sub : String) : Bool := (s.splitOn sub).length > 1
  match ← runCliJson #["--project", projDir.toString] with
  | .error e =>
    ok := (← assertTrue "CLI --format json succeeds on direct_vs_transitive_sorry" false e) && ok
  | .ok json =>
    let summary := json.getObjValD "summary"
    let sry := (summary.getObjValAs? Nat "sorry").toOption
    let direct := (summary.getObjValAs? Nat "directSorry").toOption
    let trans := (summary.getObjValAs? Nat "transitiveSorry").toOption
    let directArr := match json.getObjValD "directSorryDeclarations" with
      | .arr a => a.filterMap fun (j : Lean.Json) => j.getStr?.toOption
      | _ => #[]
    let transArr := match json.getObjValD "transitiveSorryDeclarations" with
      | .arr a => a.filterMap fun (j : Lean.Json) => j.getStr?.toOption
      | _ => #[]
    ok := (← assertTrue "summary reports 3 sorry (1 direct, 2 transitive)"
      (sry == some 3 && direct == some 1 && trans == some 2)
      s!"got sorry={repr sry}, direct={repr direct}, trans={repr trans}") && ok
    ok := (← assertTrue "directSorryDeclarations is [leaf_sorry]"
      (directArr == #["leaf_sorry"]) s!"got {repr directArr}") && ok
    ok := (← assertTrue "transitiveSorryDeclarations contains mid_uses_leaf and top_uses_mid"
      (transArr.size == 2 && transArr.contains "mid_uses_leaf" && transArr.contains "top_uses_mid")
      s!"got {repr transArr}") && ok

  let termOut ← runCliSubproc #["--project", projDir.toString, "--format", "terminal"]
  ok := (← assertTrue "terminal output separates direct and transitive sorry sections"
    (hasSubstr termOut.stdout "Declarations with direct sorry (1):" &&
     hasSubstr termOut.stdout "Declarations transitively depending on sorry (2):")
    s!"stdout:\n{termOut.stdout}") && ok

  let lineOut ← runCliSubproc #["--project", projDir.toString, "--format", "oneline"]
  ok := (← assertTrue "oneline output shows (1 direct, 2 transitive)"
    (hasSubstr lineOut.stdout "3 sorry (1 direct, 2 transitive)")
    s!"stdout:\n{lineOut.stdout}") && ok

  return ok

/-- Tests that `sorry`'d theorems (and under `--strict`, `native_decide`/axiomatic theorems)
    do not count toward definition coverage. -/
private unsafe def testSorryTheoremDoesNotCoverDef : IO Bool := do
  IO.println "Running: testSorryTheoremDoesNotCoverDef"
  let projDir ← buildFixture "sorry_no_def_cov" [
    (`NoFakeCov,
      "def foo (n : Nat) : Nat := n + 1\n" ++
      "def bar (n : Nat) : Nat := n + 2\n" ++
      "def baz (n : Nat) : Nat := n + 3\n" ++
      "theorem foo_proven : foo 0 = 1 := rfl\n" ++
      "theorem bar_sorry : bar 0 = 2 := by sorry\n" ++
      "theorem baz_native : baz 0 = 3 := by native_decide\n")
  ]
  let mut ok := true
  match ← runCliJson #["--project", projDir.toString] with
  | .error e =>
    ok := (← assertTrue "CLI succeeds in default mode" false e) && ok
  | .ok json =>
    let summary := json.getObjValD "summary"
    let cov := (summary.getObjValAs? Nat "defCovCovered").toOption
    let tot := (summary.getObjValAs? Nat "defCovTotal").toOption
    let uncovered := jsonUncoveredNames json
    ok := (← assertTrue "default mode: sorry theorem does not cover `bar` (2/3 covered)"
      (cov == some 2 && tot == some 3 && uncovered == #["bar"])
      s!"got {repr cov}/{repr tot}, uncovered={repr uncovered}") && ok

  match ← runCliJson #["--project", projDir.toString, "--strict"] with
  | .error e =>
    ok := (← assertTrue "CLI succeeds in --strict mode" false e) && ok
  | .ok json =>
    let summary := json.getObjValD "summary"
    let cov := (summary.getObjValAs? Nat "defCovCovered").toOption
    let tot := (summary.getObjValAs? Nat "defCovTotal").toOption
    let uncovered := jsonUncoveredNames json
    ok := (← assertTrue "--strict mode: neither sorry nor native_decide covers defs (1/3 covered)"
      (cov == some 1 && tot == some 3 && uncovered.contains "bar" && uncovered.contains "baz")
      s!"got {repr cov}/{repr tot}, uncovered={repr uncovered}") && ok

  return ok

/-- Tests that `lean-coverage` uses Lake's `LEAN_PATH` to resolve local path dependencies
    outside `.lake/packages`. -/
private unsafe def testLakeLocalPathDep : IO Bool := do
  IO.println "Running: testLakeLocalPathDep"
  let base : System.FilePath := "/tmp/opencode/lean-coverage-test/path_dep_workspace"
  let depDir := base / "dep_lib"
  let appDir := base / "app_pkg"
  if ← base.pathExists then IO.FS.removeDirAll base
  IO.FS.createDirAll depDir
  IO.FS.createDirAll appDir

  IO.FS.writeFile (depDir / "lakefile.lean")
    "import Lake\nopen Lake DSL\npackage «dep_lib»\n@[default_target] lean_lib DepLib\n"
  IO.FS.writeFile (depDir / "DepLib.lean")
    "def depAdd (n : Nat) : Nat := n + 10\n"

  IO.FS.writeFile (appDir / "lakefile.lean")
    "import Lake\nopen Lake DSL\npackage «app_pkg»\nrequire «dep_lib» from \"../dep_lib\"\n@[default_target] lean_lib AppPkg\n"
  IO.FS.writeFile (appDir / "AppPkg.lean")
    "import DepLib\ndef appFn (n : Nat) : Nat := depAdd n\ntheorem appFn_zero : appFn 0 = 10 := rfl\n"

  let buildOut ← IO.Process.output {
    cmd := "lake"
    args := #["build"]
    cwd := some appDir
    env := #[("LEAN_PATH", none)]
  }
  if buildOut.exitCode != 0 then
    throw <| IO.userError s!"Failed to lake build path_dep_workspace:\n{buildOut.stdout}\n{buildOut.stderr}"

  let mut ok := true
  match ← runCliJson #["--project", appDir.toString] with
  | .error e =>
    ok := (← assertTrue "CLI succeeds on Lake project with local path dependency" false e) && ok
  | .ok json =>
    let summary := json.getObjValD "summary"
    let proven := (summary.getObjValAs? Nat "proven").toOption
    let defCov := (summary.getObjValAs? Nat "defCovCovered").toOption
    let defTot := (summary.getObjValAs? Nat "defCovTotal").toOption
    ok := (← assertTrue "local path dependency project reports 1 proven theorem and 1/1 def cov"
      (proven == some 1 && defCov == some 1 && defTot == some 1)
      s!"got proven={repr proven}, def={repr defCov}/{repr defTot}") && ok

  return ok

/-- Tests improved IO monad stack detection (`StateT _ IO`, `CoreM`, custom `abbrev AppM`)
    and exclusion of type-level definitions (`abbrev TodoId := Nat`, `Type → Type`) while
    retaining `Prop` predicates. -/
private unsafe def testMonadStacksAndTypeAliases : IO Bool := do
  IO.println "Running: testMonadStacksAndTypeAliases"
  let projDir ← buildFixture "monads_and_types" [
    (`MonadMod,
      "import Lean\n" ++
      "abbrev TodoId := Nat\n" ++
      "def MyBox (α : Type) : Type := List α\n" ++
      "def isPositive (n : Nat) : Prop := n > 0\n" ++
      "abbrev AppM := ReaderT Nat IO\n" ++
      "def runApp : AppM Unit := pure ()\n" ++
      "def runStateIO : StateT Nat IO Unit := pure ()\n" ++
      "def runCore : Lean.CoreM Nat := pure 0\n" ++
      "def pureState : StateM Nat Bool := pure true\n" ++
      "theorem isPositive_one : isPositive 1 := Nat.zero_lt_one\n")
  ]
  let mut ok := true
  match ← runCliJson #["--project", projDir.toString] with
  | .error e =>
    ok := (← assertTrue "CLI succeeds on monads_and_types fixture" false e) && ok
  | .ok json =>
    let summary := json.getObjValD "summary"
    let pureCov := (summary.getObjValAs? Nat "defCovCovered").toOption
    let pureTot := (summary.getObjValAs? Nat "defCovTotal").toOption
    let allCov := (summary.getObjValAs? Nat "allDefCovCovered").toOption
    let allTot := (summary.getObjValAs? Nat "allDefCovTotal").toOption
    let uncovered := jsonUncoveredNames json
    let uncoveredIO := match json.getObjValD "uncoveredIODefinitions" with
      | .arr a => a.filterMap fun (item : Lean.Json) => (item.getObjValAs? String "name").toOption
      | _ => #[]
    ok := (← assertTrue "pure defs are 1/2 (isPositive covered, pureState uncovered; type aliases & IO stacks excluded)"
      (pureCov == some 1 && pureTot == some 2 && uncovered == #["pureState"])
      s!"got pure={repr pureCov}/{repr pureTot}, uncovered={repr uncovered}") && ok
    ok := (← assertTrue "all safe defs are 1/5 (2 pure + 3 IO: runApp, runCore, runStateIO)"
      (allCov == some 1 && allTot == some 5 && uncoveredIO.size == 3 &&
       uncoveredIO.contains "runApp" && uncoveredIO.contains "runStateIO" && uncoveredIO.contains "runCore")
      s!"got all={repr allCov}/{repr allTot}, uncoveredIO={repr uncoveredIO}") && ok

  return ok

/-- Tests `--min-def-coverage` validation/gating and honest handling of 0-theorem / 0-def projects. -/
private unsafe def testMinDefCoverageAndZeroTheoremRepo : IO Bool := do
  IO.println "Running: testMinDefCoverageAndZeroTheoremRepo"
  let zeroThmDir ← buildFixture "zero_theorems" [
    (`OnlyDefs,
      "def f (n : Nat) : Nat := n + 1\n" ++
      "def g (n : Nat) : Nat := n + 2\n")
  ]
  let mut ok := true
  let hasSubstr (s sub : String) : Bool := (s.splitOn sub).length > 1

  match ← runCliJson #["--project", zeroThmDir.toString] with
  | .error e =>
    ok := (← assertTrue "CLI succeeds on 0-theorem fixture" false e) && ok
  | .ok json =>
    let summary := json.getObjValD "summary"
    let cov := (summary.getObjValAs? String "coverage").toOption
    let defCov := (summary.getObjValAs? String "defCoverage").toOption
    ok := (← assertTrue "0-theorem project reports coverage = \"N/A\" and defCoverage = \"0.0%\""
      (cov == some "N/A" && defCov == some "0.0%")
      s!"got coverage={repr cov}, defCoverage={repr defCov}") && ok

  let onelineOut ← runCliSubproc #["--project", zeroThmDir.toString, "--format", "oneline"]
  ok := (← assertTrue "0-theorem oneline shows 0/0 declarations proven (N/A)"
    (hasSubstr onelineOut.stdout "0/0 declarations proven (N/A)")
    s!"stdout:\n{onelineOut.stdout}") && ok

  let failMinCov ← runCliSubproc #["--project", zeroThmDir.toString, "--min-coverage", "0.5"]
  ok := (← assertTrue "0-theorem project fails --min-coverage 0.5 (exit 1)"
    (failMinCov.exitCode == 1) s!"got exit code {failMinCov.exitCode}") && ok

  let passZeroMinCov ← runCliSubproc #["--project", zeroThmDir.toString, "--min-coverage", "0.0"]
  ok := (← assertTrue "0-theorem project passes --min-coverage 0.0 (exit 0)"
    (passZeroMinCov.exitCode == 0) s!"got exit code {passZeroMinCov.exitCode}") && ok

  let failMinDef ← runCliSubproc #["--project", zeroThmDir.toString, "--min-def-coverage", "0.5"]
  ok := (← assertTrue "0-theorem project fails --min-def-coverage 0.5 (exit 1)"
    (failMinDef.exitCode == 1) s!"got exit code {failMinDef.exitCode}") && ok

  for bad in ["abc", "80%", "1.5", "-0.1"] do
    let badOut ← runCliSubproc #["--min-def-coverage", bad, "--format", "oneline"]
    ok := (← assertTrue s!"--min-def-coverage {repr bad} fails with exit code 2"
      (badOut.exitCode == 2) s!"got exit code {badOut.exitCode}") && ok

  let passSelfDef ← runCliSubproc #["--min-def-coverage", "0.9", "--format", "oneline", "--public-only"]
  ok := (← assertTrue "lean-coverage passes --min-def-coverage 0.9 --public-only (exit 0)"
    (passSelfDef.exitCode == 0) s!"got exit code {passSelfDef.exitCode}") && ok

  let failSelfDef ← runCliSubproc #["--min-def-coverage", "1.0", "--format", "oneline"]
  ok := (← assertTrue "lean-coverage fails --min-def-coverage 1.0 (exit 1)"
    (failSelfDef.exitCode == 1) s!"got exit code {failSelfDef.exitCode}") && ok

  match ← runCliJson #[] with
  | .error e =>
    ok := (← assertTrue "CLI --format json succeeds on self for module ordering check" false e) && ok
  | .ok json =>
    let mods := jsonModuleNames json
    let sortedMods := mods.qsort (· < ·)
    ok := (← assertTrue "modules in JSON output are sorted alphabetically"
      (mods == sortedMods && mods.size > 1) s!"got {repr mods}") && ok

  return ok

/-- Private theorems count as evidence (both proof coverage and def coverage);
    private defs count in the def-coverage denominator unless `--public-only`
    is passed; compiler-generated names under a private prefix stay excluded. -/
private unsafe def testPrivateDeclarations : IO Bool := do
  IO.println "Running: testPrivateDeclarations"
  let projDir ← buildFixture "private_decls" [
    (`PrivMod,
      "private def drive (n : Nat) : Nat := match n with | 0 => 0 | k + 1 => drive k + 1\n" ++
      "def loop (n : Nat) : Nat := drive n\n" ++
      "def other (n : Nat) : Nat := n * 2\n" ++
      "private theorem loop_zero : loop 0 = 0 := by simp [loop, drive]\n" ++
      "theorem public_thm : 1 + 1 = 2 := rfl\n"),
    (`SorryMod,
      "private def bad (n : Nat) : Nat := sorry\n" ++
      "def usesBad (n : Nat) : Nat := bad n\n")
  ]
  let mut ok := true
  let hasSubstr (s sub : String) : Bool := (s.splitOn sub).length > 1
  let jsonPrivateFlag (json : Lean.Json) (declName : String) : Option Bool :=
    (jsonAllDecls json).findSome? fun (d : Lean.Json) =>
      if (d.getObjValAs? String "name").toOption == some declName then
        (d.getObjValAs? Bool "private").toOption
      else none

  match ← runCliJson #["--project", projDir.toString, "--module", "PrivMod"] with
  | .error e =>
    ok := (← assertTrue "CLI succeeds on private_decls fixture" false e) && ok
  | .ok json =>
    let thms := jsonDeclNames json (some "theorem")
    ok := (← assertTrue "private theorem loop_zero is reported (unmangled name)"
      (thms.contains "loop_zero") s!"got {repr thms}") && ok
    ok := (← assertTrue "private theorem carries private = true in JSON"
      (jsonPrivateFlag json "loop_zero" == some true)) && ok
    ok := (← assertTrue "public theorem carries private = false in JSON"
      (jsonPrivateFlag json "public_thm" == some false)) && ok
    ok := (← assertTrue "no mangled _private names in declarations"
      (!(jsonDeclNames json).any (hasSubstr · "_private"))) && ok
    let uncovered := jsonUncoveredNames json
    let summary := json.getObjValD "summary"
    let cov := (summary.getObjValAs? Nat "defCovCovered").toOption
    let tot := (summary.getObjValAs? Nat "defCovTotal").toOption
    ok := (← assertTrue "loop is covered by private theorem loop_zero"
      (!uncovered.contains "loop") s!"got uncovered={repr uncovered}") && ok
    ok := (← assertTrue "private def drive counts in def coverage by default (1/3)"
      (cov == some 1 && tot == some 3) s!"got {repr cov}/{repr tot}") && ok
    ok := (← assertTrue "private def drive is listed uncovered as `drive`"
      (uncovered.contains "drive") s!"got uncovered={repr uncovered}") && ok
    ok := (← assertTrue "public def other is uncovered"
      (uncovered.contains "other") s!"got uncovered={repr uncovered}") && ok

  match ← runCliJson #["--project", projDir.toString, "--module", "PrivMod", "--public-only"] with
  | .error e =>
    ok := (← assertTrue "CLI --public-only succeeds" false e) && ok
  | .ok json =>
    let uncovered := jsonUncoveredNames json
    let summary := json.getObjValD "summary"
    let cov := (summary.getObjValAs? Nat "defCovCovered").toOption
    let tot := (summary.getObjValAs? Nat "defCovTotal").toOption
    ok := (← assertTrue "--public-only leaves drive out of the denominator (1/2)"
      (cov == some 1 && tot == some 2) s!"got {repr cov}/{repr tot}") && ok
    ok := (← assertTrue "--public-only: drive is not listed"
      (!uncovered.contains "drive") s!"got uncovered={repr uncovered}") && ok
    let thms := jsonDeclNames json (some "theorem")
    ok := (← assertTrue "--public-only still reports private theorem loop_zero"
      (thms.contains "loop_zero") s!"got {repr thms}") && ok

  -- Sorry attribution: by default the private def `bad` is the direct sorry
  -- site; with --public-only it is hidden and traversed into, so `usesBad` is.
  match ← runCliJson #["--project", projDir.toString, "--module", "SorryMod", "--include", "defs"] with
  | .error e =>
    ok := (← assertTrue "CLI --include defs succeeds on SorryMod" false e) && ok
  | .ok json =>
    let directs := match json.getObjValD "directSorryDeclarations" with
      | .arr a => a.filterMap (·.getStr?.toOption)
      | _ => #[]
    ok := (← assertTrue "default: bad is the direct sorry site"
      (directs == #["bad"]) s!"got {repr directs}") && ok
  match ← runCliJson #["--project", projDir.toString, "--module", "SorryMod", "--include", "defs",
                       "--public-only"] with
  | .error e =>
    ok := (← assertTrue "CLI --include defs --public-only succeeds on SorryMod" false e) && ok
  | .ok json =>
    let directs := match json.getObjValD "directSorryDeclarations" with
      | .arr a => a.filterMap (·.getStr?.toOption)
      | _ => #[]
    ok := (← assertTrue "--public-only: usesBad is the direct sorry (hidden private helper traversed)"
      (directs == #["usesBad"]) s!"got {repr directs}") && ok

  let termOut ← runCliSubproc #["--project", projDir.toString, "--include", "defs"]
  ok := (← assertTrue "terminal output renders private names as `name (private)`"
    (hasSubstr termOut.stdout "bad (private)" && !hasSubstr termOut.stdout "_private")
    s!"stdout:\n{termOut.stdout}") && ok

  return ok

/-- Literal-valued constants (scalars and constructor trees of literals) are
    excluded from def coverage; computed constants, references and functions
    are kept. -/
private unsafe def testLiteralConstantsExcluded : IO Bool := do
  IO.println "Running: testLiteralConstantsExcluded"
  let projDir ← buildFixture "literal_consts" [
    (`LitMod,
      "def cStr : String := \"0.2.0\"\n" ++
      "def cNat : Nat := 3\n" ++
      "def cInt : Int := -3\n" ++
      "def cChar : Char := 'a'\n" ++
      "def cFloat : Float := -1.5e-3\n" ++
      "def cBool : Bool := false\n" ++
      "def cApp : String := \"a\" ++ \"b\"\n" ++
      "def cTable : Array Nat := #[1, 2, 3]\n" ++
      "def cStep : Nat → Nat := fun n => n + 1\n" ++
      "structure Cfg where\n  a : Nat := 1\n" ++
      "def cCfg : Cfg := {}\n" ++
      "def cWithBase : Cfg := { cCfg with a := 2 }\n" ++
      "def cMkCfg (n : Nat) : Cfg := { a := n }\n" ++
      "def cAlias : Nat := cNat\n")
  ]
  let literals := ["cStr", "cNat", "cInt", "cChar", "cFloat", "cBool", "cTable", "cCfg"]
  let mut ok := true
  match ← runCliJson #["--project", projDir.toString] with
  | .error e =>
    ok := (← assertTrue "CLI succeeds on literal_consts fixture" false e) && ok
  | .ok json =>
    let uncovered := jsonUncoveredNames json
    for n in literals do
      ok := (← assertTrue s!"literal constant {n} is excluded from def coverage"
        (!uncovered.contains n) s!"got uncovered={repr uncovered}") && ok
    for n in ["cApp", "cStep", "cWithBase", "cMkCfg", "cAlias"] do
      ok := (← assertTrue s!"non-literal constant {n} is counted in def coverage"
        (uncovered.contains n) s!"got uncovered={repr uncovered}") && ok
  match ← runCliJson #["--project", projDir.toString, "--no-exclude", "literals"] with
  | .error e =>
    ok := (← assertTrue "CLI --no-exclude literals succeeds" false e) && ok
  | .ok json =>
    let uncovered := jsonUncoveredNames json
    for n in literals do
      ok := (← assertTrue s!"--no-exclude literals: {n} is counted"
        (uncovered.contains n) s!"got uncovered={repr uncovered}") && ok
  return ok

/-- Parser defs generated by syntax commands and `@[deprecated]` defs are
    excluded from def coverage by default; `--no-exclude` brings them back. -/
private unsafe def testSyntaxAndDeprecatedExcluded : IO Bool := do
  IO.println "Running: testSyntaxAndDeprecatedExcluded"
  let projDir ← buildFixture "syntax_deprecated" [
    (`SynMod,
      "import Lean\n" ++
      "open Lean Elab Command\n" ++
      "def total (n : Nat) : Nat := n + 1\n" ++
      "@[deprecated total (since := \"2026-01-01\")] def oldTotal := total\n" ++
      "syntax \"mySyn\" term : term\n" ++
      "macro_rules | `(mySyn $t) => `($t + 1)\n" ++
      "notation:65 a \" +++ \" b => a + b + 1\n" ++
      "macro \"myMac\" : term => `(42)\n" ++
      "elab \"#myElab\" : command => logInfo \"hi\"\n" ++
      "declare_syntax_cat mycat\n" ++
      "syntax num : mycat\n")
  ]
  let mut ok := true
  let syntaxDefs := #["termMySyn_", "«term_+++_»", "termMyMac", "«command#myElab»",
    "mycat_", "mycat.quot", "Lean.Parser.Category.mycat"]
  match ← runCliJson #["--project", projDir.toString] with
  | .error e =>
    ok := (← assertTrue "CLI succeeds on syntax_deprecated fixture" false e) && ok
  | .ok json =>
    let uncovered := jsonUncoveredNames json
    ok := (← assertTrue "default: only `total` is counted (syntax and deprecated excluded)"
      (uncovered == #["total"]) s!"got uncovered={repr uncovered}") && ok
  -- `literals` too: `declare_syntax_cat` generates `Category.mycat := Category.mk`,
  -- a nullary constructor, which the literal exclusion also drops.
  match ← runCliJson #["--project", projDir.toString, "--no-exclude", "syntax,deprecated,literals"] with
  | .error e =>
    ok := (← assertTrue "CLI --no-exclude succeeds" false e) && ok
  | .ok json =>
    let uncovered := jsonUncoveredNames json
    ok := (← assertTrue "--no-exclude deprecated: oldTotal is counted"
      (uncovered.contains "oldTotal") s!"got uncovered={repr uncovered}") && ok
    for n in syntaxDefs do
      ok := (← assertTrue s!"--no-exclude syntax: {n} is counted"
        (uncovered.contains n) s!"got uncovered={repr uncovered}") && ok
  match ← runCliJson #["--project", projDir.toString, "--no-exclude", "deprecated"] with
  | .error e =>
    ok := (← assertTrue "CLI --no-exclude deprecated succeeds" false e) && ok
  | .ok json =>
    let uncovered := jsonUncoveredNames json
    ok := (← assertTrue "--no-exclude deprecated alone keeps syntax excluded"
      (uncovered.qsort (· < ·) == #["oldTotal", "total"]) s!"got uncovered={repr uncovered}") && ok
  let bad ← runCliSubproc #["--project", projDir.toString, "--no-exclude", "bogus"]
  ok := (← assertTrue "--no-exclude bogus fails with exit code 2"
    (bad.exitCode == 2) s!"got exit code {bad.exitCode}") && ok
  return ok

/-- `--test-module`: theorems in test modules are reported and count as
    evidence, their defs are not in def coverage; `--exclude-module` modules
    are not reported but their proven theorems still count as evidence. -/
private unsafe def testTestModulesAndExcludedEvidence : IO Bool := do
  IO.println "Running: testTestModulesAndExcludedEvidence"
  let projDir ← buildFixture "test_modules" [
    (`MyLib, "def inc (n : Nat) : Nat := n + 1\ndef unused (n : Nat) : Nat := n\n"),
    (`MyLibTest, "import MyLib\n" ++
      "def two : Nat := inc 1\n" ++
      "def helper (n : Nat) : Nat := inc (inc n)\n" ++
      "theorem inc_zero : inc 0 = 1 := rfl\n" ++
      "theorem helper_zero : helper 0 = 2 := rfl\n")
  ]
  let mut ok := true
  let hasSubstr (s sub : String) : Bool := (s.splitOn sub).length > 1
  let summaryCov (json : Lean.Json) : Option Nat × Option Nat :=
    let summary := json.getObjValD "summary"
    ((summary.getObjValAs? Nat "defCovCovered").toOption, (summary.getObjValAs? Nat "defCovTotal").toOption)
  let testFlag (json : Lean.Json) (modName : String) : Option Bool :=
    match json.getObjValD "modules" with
    | .arr mods => mods.findSome? fun (m : Lean.Json) =>
      if (m.getObjValAs? String "moduleName").toOption == some modName then
        (m.getObjValAs? Bool "test").toOption
      else none
    | _ => none

  -- Default: test helpers count (helper covered via helper_zero; two uncovered)
  match ← runCliJson #["--project", projDir.toString] with
  | .error e => ok := (← assertTrue "CLI succeeds on test_modules fixture" false e) && ok
  | .ok json =>
    let (cov, tot) := summaryCov json
    ok := (← assertTrue "default: test helpers are counted (2/4)"
      (cov == some 2 && tot == some 4) s!"got {repr cov}/{repr tot}") && ok

  -- --test-module: helpers leave the denominator, theorems still count and are reported
  match ← runCliJson #["--project", projDir.toString, "--test-module", "MyLibTest"] with
  | .error e => ok := (← assertTrue "CLI --test-module succeeds" false e) && ok
  | .ok json =>
    let (cov, tot) := summaryCov json
    let uncovered := jsonUncoveredNames json
    ok := (← assertTrue "--test-module: only MyLib defs counted, inc covered (1/2)"
      (cov == some 1 && tot == some 2) s!"got {repr cov}/{repr tot}") && ok
    ok := (← assertTrue "--test-module: helper `two` not listed as uncovered"
      (!uncovered.contains "two") s!"got uncovered={repr uncovered}") && ok
    let thms := jsonDeclNames json (some "theorem")
    ok := (← assertTrue "--test-module: test theorems still reported"
      (thms.contains "inc_zero" && thms.contains "helper_zero") s!"got {repr thms}") && ok
    ok := (← assertTrue "--test-module: module flagged test=true in JSON"
      (testFlag json "MyLibTest" == some true && testFlag json "MyLib" == some false)) && ok
    let testMods := match json.getObjValD "testModules" with
      | .arr a => a.filterMap (·.getStr?.toOption)
      | _ => #[]
    ok := (← assertTrue "--test-module: testModules lists MyLibTest"
      (testMods == #["MyLibTest"]) s!"got {repr testMods}") && ok

  let termOut ← runCliSubproc #["--project", projDir.toString, "--test-module", "MyLibTest"]
  ok := (← assertTrue "terminal output marks the test module and lists the classification"
    (hasSubstr termOut.stdout "MyLibTest (test)" && hasSubstr termOut.stdout "Test modules")
    s!"stdout:\n{termOut.stdout}") && ok

  let typo ← runCliSubproc #["--project", projDir.toString, "--test-module", "NoSuchMod", "--format", "oneline"]
  ok := (← assertTrue "unmatched --test-module pattern warns on stderr"
    (typo.exitCode == 0 && hasSubstr typo.stderr "matched no project module")
    s!"exit={typo.exitCode} stderr:\n{typo.stderr}") && ok

  -- --exclude-module: module hidden, but its proven theorems still cover MyLib defs
  match ← runCliJson #["--project", projDir.toString, "--exclude-module", "MyLibTest"] with
  | .error e => ok := (← assertTrue "CLI --exclude-module succeeds" false e) && ok
  | .ok json =>
    let (cov, tot) := summaryCov json
    let mods := jsonModuleNames json
    ok := (← assertTrue "--exclude-module: excluded module not reported"
      (mods == #["MyLib"]) s!"got modules={repr mods}") && ok
    ok := (← assertTrue "--exclude-module: excluded theorems still cover inc (1/2)"
      (cov == some 1 && tot == some 2) s!"got {repr cov}/{repr tot}") && ok
  return ok

unsafe def main : IO UInt32 := do
  let mut ok := true
  ok := (← testEnvExtensionsLoaded) && ok
  ok := (← testExcludedTheoremsDoNotCoverDefs) && ok
  ok := (← testMinCoverageValidation) && ok
  ok := (← testMultiExeProject) && ok
  ok := (← testTrustedStatus) && ok
  ok := (← testInstPrefixedUserDefs) && ok
  ok := (← testIncludeDefsFiltersAutoGenerated) && ok
  ok := (← testTerminalStrictOutput) && ok
  ok := (← testModuleFilterPreservesDefCoverage) && ok
  ok := (← testProjectNameResolution) && ok
  ok := (← testBareAxiomStatus) && ok
  ok := (← testAxiomCachingPerfAndExactness) && ok
  ok := (← testAuxRecursorSubDeclsExcluded) && ok
  ok := (← testStaleOleanIgnored) && ok
  ok := (← testCrossToolchainProject) && ok
  ok := (← testPureVsAllDefCoverage) && ok
  ok := (← testDirectVsTransitiveSorry) && ok
  ok := (← testSorryTheoremDoesNotCoverDef) && ok
  ok := (← testLakeLocalPathDep) && ok
  ok := (← testMonadStacksAndTypeAliases) && ok
  ok := (← testMinDefCoverageAndZeroTheoremRepo) && ok
  ok := (← testPrivateDeclarations) && ok
  ok := (← testLiteralConstantsExcluded) && ok
  ok := (← testSyntaxAndDeprecatedExcluded) && ok
  ok := (← testTestModulesAndExcludedEvidence) && ok
  if ok then
    IO.println "\nAll integration tests passed."
    return 0
  else
    IO.eprintln "\nSome integration tests failed."
    return 1
