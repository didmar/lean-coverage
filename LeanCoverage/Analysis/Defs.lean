import Lean
import LeanCoverage.Util.Defs
import LeanCoverage.Types.Defs
import LeanCoverage.Filter.Defs

namespace LeanCoverage.Analysis

open Lean

/-- Check if an axiom name is one of the standard Lean axioms. -/
def isStandardAxiom (name : Name) : Bool :=
  name == ``propext || name == ``Classical.choice || name == ``Quot.sound

/-- Check if an axiom name is a compiler-trust axiom (introduced by `native_decide`).
    Handles both `Lean.trustCompiler`/`Lean.ofReduceBool`/`Lean.ofReduceNat` (Lean ≤ 4.26)
    and `*.native_decide.*` axioms (Lean ≥ 4.27). -/
def isTrustCompilerAxiom (name : Name) : Bool :=
  name == `Lean.trustCompiler ||
  name == `Lean.ofReduceBool ||
  name == `Lean.ofReduceNat ||
  hasNativeDecideComponent name
where
  hasNativeDecideComponent : Name → Bool
    | .str p s => s == "native_decide" || hasNativeDecideComponent p
    | .num p _ => hasNativeDecideComponent p
    | .anonymous => false

private structure AxiomSccState where
  index       : Std.HashMap Name Nat := {}
  lowlink     : Std.HashMap Name Nat := {}
  onStack     : NameHashSet := {}
  stack       : Array Name := #[]
  nextIdx     : Nat := 0
  localAxioms : Std.HashMap Name NameHashSet := {}
  cache       : Std.HashMap Name (Array Name) := {}

/-- Tarjan's SCC traversal for memoized transitive axiom collection.
    Visits each reachable constant at most once in O(V + E) time and handles
    cycles (e.g. inductive types/constructors and mutual recursion) exactly. -/
private partial def tarjanVisit (env : Environment) (v : Name) : StateM AxiomSccState Unit := do
  let st ← get
  if st.cache.contains v || st.index.contains v then return
  let vIdx := st.nextIdx
  set { st with
    index   := st.index.insert v vIdx
    lowlink := st.lowlink.insert v vIdx
    onStack := st.onStack.insert v
    stack   := st.stack.push v
    nextIdx := vIdx + 1
  }
  let (initAxs, deps) : NameHashSet × Array Name :=
    match env.find? v with
    | some (.axiomInfo ci)  => (({} : NameHashSet).insert v, ci.type.getUsedConstants)
    | some (.defnInfo ci)   => ({}, ci.type.getUsedConstants ++ ci.value.getUsedConstants)
    | some (.thmInfo ci)    => ({}, ci.type.getUsedConstants ++ ci.value.getUsedConstants)
    | some (.opaqueInfo ci) => ({}, ci.type.getUsedConstants ++ ci.value.getUsedConstants)
    | some (.quotInfo _)    => ({}, #[])
    | some (.ctorInfo ci)   => ({}, ci.type.getUsedConstants)
    | some (.recInfo ci)    => ({}, ci.type.getUsedConstants)
    | some (.inductInfo ci) => ({}, ci.type.getUsedConstants ++ ci.ctors.toArray)
    | none                  => ({}, #[])
  let mut vAxs := initAxs
  let mut vLow := vIdx
  for w in deps do
    let st ← get
    if let some wAxs := st.cache.get? w then
      for ax in wAxs do
        vAxs := vAxs.insert ax
    else if !st.index.contains w then
      tarjanVisit env w
      let st' ← get
      let wLow := st'.lowlink.getD w vLow
      if wLow < vLow then vLow := wLow
      if let some wAxs := st'.cache.get? w then
        for ax in wAxs do
          vAxs := vAxs.insert ax
    else if st.onStack.contains w then
      let wIdx := st.index.getD w vLow
      if wIdx < vLow then vLow := wIdx
  modify fun st => { st with
    lowlink     := st.lowlink.insert v vLow
    localAxioms := st.localAxioms.insert v vAxs
  }
  if vLow == vIdx then
    -- Pop the SCC rooted at `v`
    let mut sccNodes : Array Name := #[]
    let mut sccAxs : NameHashSet := {}
    let mut st ← get
    let mut done := false
    while !done do
      match st.stack.back? with
      | none => done := true
      | some w =>
        st := { st with
          stack   := st.stack.pop
          onStack := st.onStack.erase w
        }
        if let some wLocal := st.localAxioms.get? w then
          sccAxs := wLocal.fold (init := sccAxs) (·.insert ·)
          st := { st with localAxioms := st.localAxioms.erase w }
        sccNodes := sccNodes.push w
        if w == v then done := true
    let sccArr := sccAxs.toArray
    for w in sccNodes do
      st := { st with cache := st.cache.insert w sccArr }
    set st

/-- Collect the transitive axiom closure of `name` using a shared Tarjan SCC cache. -/
private def collectAxiomsCached (env : Environment) (name : Name)
    (st : AxiomSccState) : Array Name × AxiomSccState :=
  if let some axs := st.cache.get? name then
    (axs, st)
  else
    let (_, st') := (tarjanVisit env name).run st
    (st'.cache.getD name #[], st')

/-- Whether `name` is a private declaration hidden from the report: with
    `--public-only`, private definitions, instances, and opaques are omitted.
    Private theorems and axioms are always reported, since being private does
    not change what they prove or assume. -/
def isHiddenPrivate (config : Config) (env : Environment) (name : Name) : Bool :=
  config.publicOnly && isPrivateName name &&
  match env.find? name with
  | some (.thmInfo _) | some (.axiomInfo _) => false
  | _ => true

/-- Check whether a constant directly uses `sorryAx` (traversing only into
    excluded compiler-generated helpers and hidden private declarations,
    stopping at any reported user declaration). -/
private partial def hasDirectSorry (config : Config) (env : Environment) (root : Name) : Bool :=
  go #[root] ({} : NameHashSet)
where
  go (worklist : Array Name) (visited : NameHashSet) : Bool :=
    match worklist.back? with
    | none => false
    | some v =>
      let rest := worklist.pop
      if visited.contains v then
        go rest visited
      else
        let visited := visited.insert v
        let deps : Array Name :=
          match env.find? v with
          | some (.axiomInfo ci)  => ci.type.getUsedConstants
          | some (.defnInfo ci)   => ci.type.getUsedConstants ++ ci.value.getUsedConstants
          | some (.thmInfo ci)    => ci.type.getUsedConstants ++ ci.value.getUsedConstants
          | some (.opaqueInfo ci) => ci.type.getUsedConstants ++ ci.value.getUsedConstants
          | _                     => #[]
        if deps.any (· == ``sorryAx) then
          true
        else
          let next := deps.foldl (init := rest) fun acc w =>
            if !visited.contains w &&
                (Filter.isExcludedDecl env w || isHiddenPrivate config env w) then
              acc.push w
            else acc
          go next visited

/-- Get the transitive axiom closure for a constant. -/
def getAxioms (env : Environment) (name : Name) : Array Name :=
  (collectAxiomsCached env name {}).1

/-- Classify a ConstantInfo into a DeclKind. -/
def classifyDecl (env : Environment) (ci : ConstantInfo) : DeclKind :=
  match ci with
  | .thmInfo _   => .thm
  | .axiomInfo _ => .ax
  | .defnInfo _  =>
    if Lean.Meta.isInstanceCore env ci.name then .inst
    else .defn
  | .opaqueInfo _ => .opaq
  | .inductInfo _ =>
    if isStructure env ci.name then
      if isClass env ci.name then .cls
      else .struct
    else .ind
  | .ctorInfo _ => .ctor
  | .recInfo _  => .recr
  | .quotInfo _ => .quot

/-- Determine verification status from axiom list. -/
def determineStatus (config : Config) (axiomList : Array Name) : VerificationStatus :=
  if axiomList.any (· == ``sorryAx) then .hasSorry
  else
    let nonStandard := axiomList.filter (!isStandardAxiom ·)
    if nonStandard.isEmpty then .proven
    else if !config.strict then .proven
    else if nonStandard.all isTrustCompilerAxiom then .trusted
    else .axiomatic

/-- Check if a declaration kind should be analyzed. -/
def shouldAnalyze (config : Config) (kind : DeclKind) : Bool :=
  match kind with
  | .thm  => true
  | .ax   => true
  | .defn => config.includeDefs
  | .inst => config.includeInstances
  | .opaq => config.includeOpaques
  | _     => false

/-- Recursively walk a directory and return all file paths. -/
private partial def walkDir (dir : System.FilePath) : IO (Array System.FilePath) := do
  let mut result := #[]
  for entry in ← dir.readDir do
    if ← entry.path.isDir then
      result := result ++ (← walkDir entry.path)
    else
      result := result.push entry.path
  return result

/-- Convert a relative path like "Foo/Bar/Baz" into the Name `Foo.Bar.Baz`. -/
private def pathToModuleName (relPath : String) : Name :=
  let parts := relPath.splitOn "/"
  parts.foldl (fun acc part => .str acc part) .anonymous

/-- Deduplicate a list of file paths preserving order. -/
private def dedupPaths (paths : List System.FilePath) : List System.FilePath :=
  let (_, rev) := paths.foldl (init := (({} : Std.HashSet String), [])) fun (seen, acc) p =>
    let s := p.toString
    if s.isEmpty || seen.contains s then (seen, acc)
    else (seen.insert s, p :: acc)
  rev.reverse

/-- Query Lake for the project's actual `LEAN_PATH` (handling local path deps,
    workspaces, custom `packagesDir`, and custom `buildDir`). Returns `[]` for
    non-Lake directories or if `lake` is unavailable. -/
private def discoverLakeSearchPaths (projectDir : System.FilePath) : IO (List System.FilePath) := do
  let hasLakefile :=
    (← (projectDir / "lakefile.lean").pathExists) ||
    (← (projectDir / "lakefile.toml").pathExists)
  if !hasLakefile then return []
  try
    let out ← IO.Process.output {
      cmd := "lake"
      args := #["env", "printenv", "LEAN_PATH"]
      cwd := some projectDir
      env := #[("LEAN_PATH", none)]
    }
    if out.exitCode != 0 then return []
    let raw := trimStr out.stdout
    if raw.isEmpty then return []
    let parsed := System.SearchPath.parse raw
    let mut existing : List System.FilePath := []
    for p in parsed do
      if !p.toString.isEmpty && (← p.isDir) then
        existing := p :: existing
    return existing.reverse
  catch _ =>
    return []

/-- Resolve the olean build directory for a project (Lake v4.25+ uses .lake/build/lib/lean;
    also checks Lake's reported `LEAN_PATH` for custom `buildDir` configurations). -/
private def resolveBuildDir (projectDir : System.FilePath)
    (lakePaths : List System.FilePath := []) : IO System.FilePath := do
  let leanDir := projectDir / ".lake" / "build" / "lib" / "lean"
  if ← leanDir.pathExists then return leanDir
  let libDir := projectDir / ".lake" / "build" / "lib"
  if ← libDir.pathExists then return libDir
  if !lakePaths.isEmpty then
    let realProj := (← IO.FS.realPath projectDir).toString
    let projPrefix := realProj ++ "/"
    for p in lakePaths do
      let realP := (← IO.FS.realPath p).toString
      if realP.startsWith projPrefix && (realP.splitOn "/.lake/packages/").length == 1 then
        return p
  throw <| IO.userError s!"Build directory not found: {leanDir}\nPlease run `lake build` first."

/-- Discover build lib directories for all Lake packages (dependencies). -/
private def discoverPackagePaths (projectDir : System.FilePath) : IO (List System.FilePath) := do
  let pkgDir := projectDir / ".lake" / "packages"
  if !(← pkgDir.pathExists) then return []
  let mut paths : List System.FilePath := []
  for entry in ← pkgDir.readDir do
    if ← entry.path.isDir then
      let leanDir := entry.path / ".lake" / "build" / "lib" / "lean"
      if ← leanDir.pathExists then
        paths := leanDir :: paths
      else
        let libDir := entry.path / ".lake" / "build" / "lib"
        if ← libDir.pathExists then
          paths := libDir :: paths
  return paths

/-- Collect relative `.lean` source file paths under `projectDir`, skipping `.lake`,
    `.git`, and `build` directories. -/
private partial def collectLeanSources (dir : System.FilePath) (prefix_ : String := "")
    : IO (Array String) := do
  let mut result := #[]
  for entry in ← dir.readDir do
    let name := entry.fileName
    if name == ".lake" || name == ".git" || name == "build" then
      continue
    let rel := if prefix_.isEmpty then name else s!"{prefix_}/{name}"
    if ← entry.path.isDir then
      result := result ++ (← collectLeanSources entry.path rel)
    else if name.endsWith ".lean" && rel != "lakefile.lean" then
      result := result.push rel
  return result

/-- Discover project module names by scanning `.olean` files in `buildDir`,
    filtering out stale `.olean` files whose `.lean` source no longer exists. -/
private def discoverProjectModulesIn (projectDir buildDir : System.FilePath) : IO (Array Name) := do
  let allFiles ← walkDir buildDir
  let leanSources ← collectLeanSources projectDir
  let hasSource (relPath : String) : Bool :=
    if leanSources.isEmpty then true
    else
      let target := relPath ++ ".lean"
      leanSources.any fun src => src == target || src.endsWith ("/" ++ target)
  let buildDirStr := buildDir.toString
  let mut modules := #[]
  for file in allFiles do
    let path := file.toString
    if path.endsWith ".olean" then
      -- Strip build dir prefix and .olean suffix, convert / to .
      let cs := path.toList.drop (buildDirStr.length + 1)
      let relPath := ((cs.take (cs.length - 6)).foldl String.push "").replace "\\" "/"
      if hasSource relPath then
        let modName := pathToModuleName relPath
        modules := modules.push modName
  return modules.qsort (fun a b => toString a < toString b)

/-- Discover project module names by scanning .olean files in the build dir,
    filtering out stale `.olean` files whose `.lean` source no longer exists. -/
def discoverProjectModules (projectDir : System.FilePath) : IO (Array Name) := do
  let lakePaths ← discoverLakeSearchPaths projectDir
  let buildDir ← resolveBuildDir projectDir lakePaths
  discoverProjectModulesIn projectDir buildDir

/-- Import modules into non-conflicting environment batches, splitting only if
    two modules define conflicting declarations (e.g., multiple executables defining `main`). -/
private unsafe def importModulesPartitioned (mods : Array Name)
    : IO (Array (Array Name × Environment)) := do
  if mods.isEmpty then return #[]
  let imports := mods.map fun m => { module := m : Import }
  try
    enableInitializersExecution
    let env ← importModules imports {} (loadExts := true)
    return #[(mods, env)]
  catch e =>
    let msg := toString e
    if mods.size > 1 && (msg.splitOn "environment already contains").length > 1 then
      let mid := mods.size / 2
      let left ← importModulesPartitioned (mods.extract 0 mid)
      let right ← importModulesPartitioned (mods.extract mid mods.size)
      return left ++ right
    else
      throw e

/-- Load the Lean environment for a project. -/
unsafe def loadProjectEnv (projectDir : System.FilePath) : IO Environment := do
  let sysroot ← findSysroot
  let lakePaths ← discoverLakeSearchPaths projectDir
  let buildDir ← resolveBuildDir projectDir lakePaths
  let pkgPaths ← discoverPackagePaths projectDir
  initSearchPath sysroot (dedupPaths (buildDir :: (lakePaths ++ pkgPaths)))
  let projectModules ← discoverProjectModulesIn projectDir buildDir
  if projectModules.isEmpty then
    throw <| IO.userError s!"No .olean files found in {buildDir}\nPlease run `lake build` first."
  enableInitializersExecution
  let imports := projectModules.map fun m => { module := m : Import }
  importModules imports {} (loadExts := true)

private def peelTypeBinders : Expr → Expr
  | .forallE _ _ body _ => peelTypeBinders body
  | .mdata _ body       => peelTypeBinders body
  | .letE _ _ _ body _  => peelTypeBinders body
  | e                   => e

private def peelBinders : Expr → Expr
  | .forallE _ _ body _ => peelBinders body
  | .mdata _ body       => peelBinders body
  | .letE _ _ _ body _  => peelBinders body
  | .lam _ _ body _     => peelBinders body
  | e                   => e

private def isIOBaseName (name : Name) : Bool :=
  name == `IO || name == `EIO || name == `BaseIO || name == `EST

private def isMonadTransformerName (name : Name) : Bool :=
  name == `ReaderT || name == `StateT || name == `StateRefT ||
  name == `StateRefT' || name == `ExceptT || name == `OptionT

private def appArgsAny (f : Expr → Bool) : Expr → Bool
  | .app fn arg => f arg || appArgsAny f fn
  | _           => false

private def isIOTypeAux : Nat → Expr → Bool
  | 0, _ => false
  | fuel + 1, e =>
    let body := peelBinders e
    match body.getAppFn with
    | .const name _ =>
      if isIOBaseName name then true
      else if isMonadTransformerName name then
        appArgsAny (isIOTypeAux fuel) body
      else false
    | _ => false

/-- Check if a type's return type (after peeling binders) is an IO monad
    (`IO`, `EIO`, `BaseIO`, `EST`, or a standard monad transformer wrapping one). -/
def isIOType (e : Expr) : Bool :=
  isIOTypeAux 16 e

/-- Environment-aware IO type check that also unfolds `abbrev` / type-synonym
    monad definitions (such as `CoreM`, `MetaM`, `CommandElabM`, or custom
    `abbrev AppM := ReaderT Ctx IO`) up to `fuel` steps. -/
def isIOTypeInEnv (env : Environment) (e : Expr) (fuel : Nat := 16) : Bool :=
  match fuel with
  | 0 => false
  | fuel' + 1 =>
    let body := peelBinders e
    match body.getAppFn with
    | .const name _ =>
      if isIOBaseName name then true
      else if isMonadTransformerName name then
        appArgsAny (isIOTypeInEnv env · fuel') body
      else
        match env.find? name with
        | some (.defnInfo di) =>
          isIOTypeInEnv env (di.value.beta body.getAppArgs) fuel'
        | _ => false
    | _ => false

/-- Check if a type's return type is `Type u` / `Sort u` with `u ≠ 0`
    (identifying type aliases and type families, while keeping `Prop` predicates). -/
def isTypeLevelType (e : Expr) : Bool :=
  match peelTypeBinders e with
  | .sort .zero => false
  | .sort _     => true
  | _           => false

/-- Check if `e` is an unsigned literal as elaborated by Lean: a string or raw
    natural literal, a numeral (`OfNat.ofNat T n inst`), a char (`Char.ofNat n`)
    or a scientific literal (`OfScientific.ofScientific T inst m b e`).
    (`true`/`false` are nullary constructors, handled by `isLiteralValue`.) -/
def isUnsignedLiteral (e : Expr) : Bool :=
  match e.consumeMData with
  | .lit _ => true
  | e =>
    let isRawLit (a : Expr) : Bool := match a.consumeMData with
      | .lit _ => true
      | _ => false
    match e.getAppFn with
    | .const c _ =>
      -- `==` rather than name patterns, so proofs can rule out a head `c`
      let args := e.getAppArgs
      if c == ``OfNat.ofNat then args.size == 3 && isRawLit args[1]!
      else if c == ``Char.ofNat then args.size == 1 && isRawLit args[0]!
      else if c == ``OfScientific.ofScientific then
        args.size == 5 && isRawLit args[2]! && isRawLit args[4]!
      else false
    | _ => false

/-- Check if `e` is a scalar literal: an unsigned literal, possibly negated,
    such as `"0.2.0"`, `3`, `-1.5e-3` or `'a'`. -/
def isScalarLiteral (e : Expr) : Bool :=
  isUnsignedLiteral e ||
  match e.consumeMData.getAppFn with
  | .const c _ =>
    let args := e.consumeMData.getAppArgs
    c == ``Neg.neg && args.size == 3 && isUnsignedLiteral args[2]!
  | _ => false

/-- Number of arguments of the application spine `e`: `n` for `f a₁ … aₙ`.
    Same as `Expr.getAppNumArgs`, which proofs cannot unfold. -/
def appArity : Expr → Nat
  | .app f _ => appArity f + 1
  | _ => 0

/-- The functions Lean's elaborator inserts for literal syntax: numerals
    (`OfNat.ofNat`), chars (`Char.ofNat`), scientific literals
    (`OfScientific.ofScientific`), negation (`Neg.neg`) and `#[…]`
    (`List.toArray`). This list is fixed by Lean's syntax, not by user code. -/
def literalSyntaxHeads : List Name :=
  [``OfNat.ofNat, ``Char.ofNat, ``OfScientific.ofScientific, ``Neg.neg, ``List.toArray]

/-- `(numParams, numFields)` of `c` if it is a constructor that may build a
    literal-valued term: any constructor in `ctorShape` other than a literal
    syntax head. -/
def literalCtorShape? (ctorShape : Name → Option (Nat × Nat)) (c : Name) :
    Option (Nat × Nat) :=
  if literalSyntaxHeads.contains c then none else ctorShape c

mutual
/-- Check if a definition body computes nothing: it is a scalar literal
    (`"0.2.0"`, `3`, `-1.5e-3`, `'a'`), or a full constructor application
    whose fields are all literal-valued (`false`, `Color.red`, `some 3`,
    `⟨8080⟩`, `("a", 1)`, `["json", "text"]`, `#[1, 2]`, or a structure
    instance such as `{ url := "…", retries := 3 }` with its defaults filled
    in). The only theorem stating such a constant would restate the source,
    so it is excluded from definition coverage (unless `--no-exclude literals`).

    Anything that references another definition, calls a function, takes an
    argument or carries a proof field is kept. `ctorShape` maps constructor
    names to `(numParams, numFields)`: `ctorShapeOf env` in the tool.
    Specified in `LeanCoverage/Analysis/Lemmas.lean`. -/
def isLiteralValue (ctorShape : Name → Option (Nat × Nat)) : Expr → Bool
  | .mdata _ e => isLiteralValue ctorShape e
  | .const c _ =>
    match literalCtorShape? ctorShape c with
    | some (np, nf) => np + nf == 0
    | none => false
  | e@(.app f a) =>
    isScalarLiteral e ||
    (f.isAppOfArity ``List.toArray 1 && isLiteralValue ctorShape a) ||
    match f.getAppFn with
    | .const c _ =>
      match literalCtorShape? ctorShape c with
      | some (np, nf) =>
        appArity f + 1 == np + nf &&
        (appArity f < np || isLiteralValue ctorShape a) &&
        ctorFieldsLiteral ctorShape np f
      | none => false
    | _ => false
  | e => isScalarLiteral e

/-- Check that each argument of the application spine `e` at position
    `numParams` or later (a constructor field) is literal-valued; earlier
    arguments are type parameters. -/
def ctorFieldsLiteral (ctorShape : Name → Option (Nat × Nat)) (numParams : Nat) :
    Expr → Bool
  | .app f a =>
    (appArity f < numParams || isLiteralValue ctorShape a) &&
    ctorFieldsLiteral ctorShape numParams f
  | _ => true
end

/-- Check if a def's type marks it as a parser declaration, as generated by
    `syntax`, `notation`, `macro "…"`, `elab "…"` and `declare_syntax_cat`
    (or a hand-written parser). Nothing about these is stated in theorems. -/
def isSyntaxDefType (ty : Expr) : Bool :=
  match ty.consumeMData with
  | .const n _ =>
    n == `Lean.ParserDescr || n == `Lean.TrailingParserDescr ||
    n == `Lean.Parser.Parser || n == `Lean.Parser.TrailingParser ||
    n == `Lean.Parser.Category
  | _ => false

/-- Constructor shapes from the environment: `name ↦ (numParams, numFields)`
    when `name` is a constructor, for `isLiteralValue`. -/
def ctorShapeOf (env : Environment) (name : Name) : Option (Nat × Nat) :=
  match env.find? name with
  | some (.ctorInfo ci) => some (ci.numParams, ci.numFields)
  | _ => none

/-- Check if `name` is a `where`-block helper sub-definition of another `def`. -/
private def isWhereHelper (env : Environment) (name : Name) : Bool :=
  match name with
  | .str parent _ =>
    match env.find? parent with
    | some (.defnInfo _) => true
    | _ => false
  | _ => false

/-- Check if any ancestor of `name` is a typeclass instance (e.g. derived
    instance helper defs like `instBEqFoo.beq`, `instReprFoo.repr`). -/
private def hasInstanceAncestor (env : Environment) : Name → Bool
  | .str parent _ => Lean.Meta.isInstanceCore env parent || hasInstanceAncestor env parent
  | .num parent _ => hasInstanceAncestor env parent
  | .anonymous    => false

/-- Check if a name is an auto-generated def that should be excluded from
    definition coverage (and `--include defs`). -/
private def isAutoGeneratedDef (env : Environment) (name : Name) : Bool :=
  match name with
  | .str _ s =>
    s == "noConfusion" || s == "ctorElimType" || hasInstanceAncestor env name
  | _ => false

/-- Collect all safe project def `(moduleName, defName) -> isIO` entries in a batch.
    Excludes compiler-generated defs, instances, projections, `unsafe` defs (which
    Lean's kernel forbids theorems from referencing), `where`-block helper sub-defs,
    type-level definitions (`abbrev`/`def` returning `Type u`), and (unless
    disabled with `--no-exclude`) literal-valued constants, syntax-generated
    parser defs and `@[deprecated]` defs. Defs in test modules
    (`--test-module`) are scaffolding, not code under verification. -/
private def collectProjectDefs (env : Environment) (moduleNames : Array Name)
    (batchModuleSet : Lean.NameHashSet) (config : Config)
    (init : Std.HashMap (Name × Name) Bool) : Std.HashMap (Name × Name) Bool :=
  env.const2ModIdx.fold (fun (acc : Std.HashMap (Name × Name) Bool) (name : Name) (modIdx : ModuleIdx) =>
    if modIdx.toNat < moduleNames.size then
      let modName := moduleNames[modIdx]!
      if !batchModuleSet.contains modName then acc
      else if !(Filter.shouldIncludeModule config modName) then acc
      else if Filter.isTestModule config modName then acc
      else if Filter.isExcludedDecl env name then acc
      else if config.publicOnly && isPrivateName name then acc
      else if isAutoGeneratedDef env name then acc
      else if isWhereHelper env name then acc
      else
        match env.find? name with
        | some (.defnInfo di) =>
          if di.safety == .unsafe then acc
          else if Lean.Meta.isInstanceCore env di.name then acc
          else if env.isProjectionFn di.name then acc
          else if isTypeLevelType di.type then acc
          else if config.excludeLiterals && isLiteralValue (ctorShapeOf env) di.value then acc
          else if config.excludeSyntaxDefs && isSyntaxDefType di.type then acc
          else if config.excludeDeprecated && Linter.isDeprecated env name then acc
          else acc.insert (modName, name) (isIOTypeInEnv env di.type)
        | _ => acc
    else acc) init

/-- Collect defs referenced by proven theorem type expressions in a batch.
    Theorems that use `sorry` (or fail `--strict` verification) do not count
    as covering definitions. -/
private def collectCoveredDefs (config : Config) (env : Environment) (moduleNames : Array Name)
    (batchModuleSet : Lean.NameHashSet)
    (projectDefs : Std.HashMap (Name × Name) Bool)
    (init : Std.HashSet (Name × Name))
    (axiomCache : AxiomSccState) : Std.HashSet (Name × Name) × AxiomSccState :=
  env.const2ModIdx.fold (fun (st : Std.HashSet (Name × Name) × AxiomSccState)
      (name : Name) (modIdx : ModuleIdx) =>
    let (acc, cache) := st
    if modIdx.toNat < moduleNames.size then
      let modName := moduleNames[modIdx]!
      if !batchModuleSet.contains modName then st
      else if Filter.isExcludedDecl env name then st
      else
        match env.find? name with
        | some (.thmInfo ti) =>
          let (axiomList, cache) := collectAxiomsCached env name cache
          if determineStatus config axiomList != .proven then
            (acc, cache)
          else
            let acc' := ti.type.foldConsts acc fun c acc =>
              match env.const2ModIdx.get? c with
              | some cModIdx =>
                if cModIdx.toNat < moduleNames.size then
                  let key := (moduleNames[cModIdx]!, c)
                  if projectDefs.contains key then acc.insert key else acc
                else acc
              | none => acc
            (acc', cache)
        | _ => st
    else st) (init, axiomCache)

/-- Analyze a project and return results. -/
unsafe def analyzeProject (config : Config) : IO AnalysisResult := do
  let sysroot ← findSysroot
  let lakePaths ← discoverLakeSearchPaths config.projectDir
  let buildDir ← resolveBuildDir config.projectDir lakePaths
  let pkgPaths ← discoverPackagePaths config.projectDir
  initSearchPath sysroot (dedupPaths (buildDir :: (lakePaths ++ pkgPaths)))
  let projectModuleNames ← discoverProjectModulesIn config.projectDir buildDir
  if projectModuleNames.isEmpty then
    throw <| IO.userError s!"No .olean files found in {buildDir}\nPlease run `lake build` first."
  enableInitializersExecution

  -- Load every project module, including those excluded by --module /
  -- --exclude-module: excluded modules are not reported and their defs are not
  -- counted, but their proven theorems still count as evidence for def coverage.
  let modulesToLoad := projectModuleNames

  let envBatches ← importModulesPartitioned modulesToLoad

  -- Initialize module declarations map
  let initDecls : Std.HashMap Name (Array DeclInfo) :=
    modulesToLoad.foldl (init := {}) fun acc modName =>
      if Filter.shouldIncludeModule config modName then acc.insert modName #[]
      else acc

  -- Process all constants across batches (each batch owns a disjoint subset of project modules)
  let mut processedDecls := initDecls
  let mut projectDefs : Std.HashMap (Name × Name) Bool := {}
  let mut batchCaches : Array (Array Name × Environment × AxiomSccState) := #[]
  for (batchMods, env) in envBatches do
    let batchModuleSet : Lean.NameHashSet :=
      batchMods.foldl (init := {}) (·.insert ·)
    let moduleNames := env.allImportedModuleNames
    let (batchDecls, axiomCache) := env.const2ModIdx.fold
      (fun (st : Std.HashMap Name (Array DeclInfo) × AxiomSccState)
           (name : Name) (modIdx : ModuleIdx) =>
        let (acc, axiomCache) := st
        if modIdx.toNat < moduleNames.size then
          let modName := moduleNames[modIdx]!
          if !batchModuleSet.contains modName then st
          else if !(Filter.shouldIncludeModule config modName) then st
          else if Filter.isExcludedDecl env name then st
          else if isHiddenPrivate config env name then st
          else
            match env.find? name with
            | none => st
            | some ci =>
              let kind := classifyDecl env ci
              if !(shouldAnalyze config kind) then st
              -- Test modules: report theorems/axioms only, not their scaffolding defs
              else if Filter.isTestModule config modName && kind != .thm && kind != .ax then st
              else if kind == .ax && (isStandardAxiom name || name == ``sorryAx) then st
              else if kind == .defn && (isAutoGeneratedDef env name || env.isProjectionFn name) then st
              else
                let (axiomList, axiomCache) := collectAxiomsCached env name axiomCache
                let rawStatus := determineStatus config axiomList
                let status := if kind == .ax && rawStatus == .proven then .axiomatic else rawStatus
                let directSorry := status == .hasSorry && hasDirectSorry config env name
                let decl : DeclInfo := {
                  name        := name
                  moduleName  := modName
                  kind        := kind
                  status      := status
                  axioms      := axiomList
                  directSorry := directSorry
                }
                let current := acc.getD modName #[]
                (acc.insert modName (current.push decl), axiomCache)
        else st
      )
      (processedDecls, {})
    processedDecls := batchDecls
    projectDefs := collectProjectDefs env moduleNames batchModuleSet config projectDefs
    batchCaches := batchCaches.push (batchMods, env, axiomCache)

  -- Collect defs referenced by proven theorem types across all loaded batches
  let mut coveredDefs : Std.HashSet (Name × Name) := {}
  for (batchMods, env, axiomCache) in batchCaches do
    let batchModuleSet : Lean.NameHashSet :=
      batchMods.foldl (init := {}) (·.insert ·)
    let moduleNames := env.allImportedModuleNames
    let (covered', _) := collectCoveredDefs config env moduleNames batchModuleSet projectDefs coveredDefs axiomCache
    coveredDefs := covered'

  -- Resolve project name
  let realDir ← IO.FS.realPath config.projectDir
  let projectName := realDir.fileName.getD "unknown"

  -- Compute per-module def counts (pure vs all safe defs)
  let modPureTotal : Std.HashMap Name Nat := projectDefs.fold (init := {}) fun acc (modName, _) isIO =>
    if isIO then acc else acc.insert modName (acc.getD modName 0 + 1)
  let modPureCovered : Std.HashMap Name Nat := coveredDefs.fold (init := {}) fun acc (modName, defName) =>
    match projectDefs.get? (modName, defName) with
    | some false => acc.insert modName (acc.getD modName 0 + 1)
    | _ => acc
  let modAllTotal : Std.HashMap Name Nat := projectDefs.fold (init := {}) fun acc (modName, _) _ =>
    acc.insert modName (acc.getD modName 0 + 1)
  let modAllCovered : Std.HashMap Name Nat := coveredDefs.fold (init := {}) fun acc (modName, _) =>
    acc.insert modName (acc.getD modName 0 + 1)

  -- Build module results (sorted deterministically by module name)
  let modules := (modulesToLoad.filterMap fun modName =>
    match processedDecls.get? modName with
    | some decls =>
      let sorted := decls.qsort (fun a b => displayName a.name < displayName b.name)
      some { moduleName := modName, declarations := sorted,
             defTotal := modPureTotal.getD modName 0,
             defCovered := modPureCovered.getD modName 0,
             allDefTotal := modAllTotal.getD modName 0,
             allDefCovered := modAllCovered.getD modName 0,
             isTest := Filter.isTestModule config modName : ModuleResult }
    | none => none).qsort (fun a b => toString a.moduleName < toString b.moduleName)
  let testModules := (modules.filter (·.isTest)).map (·.moduleName)
  let unmatchedTestPatterns := config.testPatterns.filter fun pat =>
    !projectModuleNames.any (Filter.matchesGlob pat ·.toString)

  -- Build uncovered pure and IO defs lists
  let sortDefs (arr : Array DefCoverageInfo) : Array DefCoverageInfo :=
    arr.qsort fun a b =>
      if displayName a.name == displayName b.name then toString a.moduleName < toString b.moduleName
      else displayName a.name < displayName b.name
  let (pureTotal, uncoveredPure, uncoveredIO) :=
    projectDefs.fold (init := (0, #[], #[])) fun (pTot, uPure, uIO) (modName, defName) isIO =>
      let pTot' := if isIO then pTot else pTot + 1
      if coveredDefs.contains (modName, defName) then
        (pTot', uPure, uIO)
      else
        let info : DefCoverageInfo := { name := defName, moduleName := modName }
        if isIO then (pTot', uPure, uIO.push info)
        else (pTot', uPure.push info, uIO)
  let uncoveredPure := sortDefs uncoveredPure
  let uncoveredIO := sortDefs uncoveredIO

  return {
    projectName      := projectName
    leanVersion      := Lean.versionString
    modules          := modules
    defCovTotal      := pureTotal
    defCovCovered    := pureTotal - uncoveredPure.size
    allDefCovTotal   := projectDefs.size
    allDefCovCovered := projectDefs.size - uncoveredPure.size - uncoveredIO.size
    uncoveredDefs    := uncoveredPure
    uncoveredIODefs  := uncoveredIO
    testModules      := testModules
    unmatchedTestPatterns := unmatchedTestPatterns
  }

end LeanCoverage.Analysis
