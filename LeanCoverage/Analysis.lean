import Lean
import LeanCoverage.Types
import LeanCoverage.Filter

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

/-- Resolve the olean build directory for a project (Lake v4.25+ uses .lake/build/lib/lean). -/
private def resolveBuildDir (projectDir : System.FilePath) : IO System.FilePath := do
  let leanDir := projectDir / ".lake" / "build" / "lib" / "lean"
  if ← leanDir.pathExists then return leanDir
  let libDir := projectDir / ".lake" / "build" / "lib"
  if ← libDir.pathExists then return libDir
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

/-- Discover project module names by scanning .olean files in the build dir,
    filtering out stale `.olean` files whose `.lean` source no longer exists. -/
def discoverProjectModules (projectDir : System.FilePath) : IO (Array Name) := do
  let buildDir ← resolveBuildDir projectDir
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
  return modules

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
  let buildDir ← resolveBuildDir projectDir
  let pkgPaths ← discoverPackagePaths projectDir
  initSearchPath sysroot (buildDir :: pkgPaths)
  let projectModules ← discoverProjectModules projectDir
  if projectModules.isEmpty then
    throw <| IO.userError s!"No .olean files found in {buildDir}\nPlease run `lake build` first."
  enableInitializersExecution
  let imports := projectModules.map fun m => { module := m : Import }
  importModules imports {} (loadExts := true)

/-- Check if a type's return type (after peeling `forallE`/`letE`/`mdata` binders)
    is an IO monad (`IO`, `EIO`, `BaseIO`, or `EST`). -/
def isIOType : Expr → Bool
  | .forallE _ _ body _ => isIOType body
  | .mdata _ body       => isIOType body
  | .letE _ _ _ body _  => isIOType body
  | e =>
    match e.getAppFn with
    | .const name _ =>
      name == `IO || name == `EIO || name == `BaseIO || name == `EST
    | _ => false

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
    Lean's kernel forbids theorems from referencing), and `where`-block helper sub-defs. -/
private def collectProjectDefs (env : Environment) (moduleNames : Array Name)
    (batchModuleSet : Lean.NameHashSet) (config : Config)
    (init : Std.HashMap (Name × Name) Bool) : Std.HashMap (Name × Name) Bool :=
  env.const2ModIdx.fold (fun (acc : Std.HashMap (Name × Name) Bool) (name : Name) (modIdx : ModuleIdx) =>
    if modIdx.toNat < moduleNames.size then
      let modName := moduleNames[modIdx]!
      if !batchModuleSet.contains modName then acc
      else if !(Filter.shouldIncludeModule config modName) then acc
      else if Filter.isExcludedDecl env name then acc
      else if isAutoGeneratedDef env name then acc
      else if isWhereHelper env name then acc
      else
        match env.find? name with
        | some (.defnInfo di) =>
          if di.safety == .unsafe then acc
          else if Lean.Meta.isInstanceCore env di.name then acc
          else if env.isProjectionFn di.name then acc
          else acc.insert (modName, name) (isIOType di.type)
        | _ => acc
    else acc) init

/-- Collect defs referenced by theorem type expressions in a batch. -/
private def collectCoveredDefs (env : Environment) (moduleNames : Array Name)
    (batchModuleSet : Lean.NameHashSet)
    (projectDefs : Std.HashMap (Name × Name) Bool)
    (init : Std.HashSet (Name × Name)) : Std.HashSet (Name × Name) :=
  env.const2ModIdx.fold (fun (acc : Std.HashSet (Name × Name)) (name : Name) (modIdx : ModuleIdx) =>
    if modIdx.toNat < moduleNames.size then
      let modName := moduleNames[modIdx]!
      if !batchModuleSet.contains modName then acc
      else if Filter.isExcludedDecl env name then acc
      else
        match env.find? name with
        | some (.thmInfo ti) =>
          ti.type.foldConsts acc fun c acc =>
            match env.const2ModIdx.get? c with
            | some cModIdx =>
              if cModIdx.toNat < moduleNames.size then
                let key := (moduleNames[cModIdx]!, c)
                if projectDefs.contains key then acc.insert key else acc
              else acc
            | none => acc
        | _ => acc
    else acc) init

/-- Analyze a project and return results. -/
unsafe def analyzeProject (config : Config) : IO AnalysisResult := do
  let sysroot ← findSysroot
  let buildDir ← resolveBuildDir config.projectDir
  let pkgPaths ← discoverPackagePaths config.projectDir
  initSearchPath sysroot (buildDir :: pkgPaths)
  let projectModuleNames ← discoverProjectModules config.projectDir
  if projectModuleNames.isEmpty then
    throw <| IO.userError s!"No .olean files found in {buildDir}\nPlease run `lake build` first."
  enableInitializersExecution

  -- Skip modules excluded by --exclude-module before importing
  let modulesToLoad :=
    if config.excludePatterns.isEmpty then projectModuleNames
    else projectModuleNames.filter fun modName =>
      !(Filter.matchesAnyPattern config.excludePatterns modName)

  let envBatches ← importModulesPartitioned modulesToLoad

  -- Initialize module declarations map
  let initDecls : Std.HashMap Name (Array DeclInfo) :=
    modulesToLoad.foldl (init := {}) fun acc modName =>
      if Filter.shouldIncludeModule config modName then acc.insert modName #[]
      else acc

  -- Process all constants across batches (each batch owns a disjoint subset of project modules)
  let mut processedDecls := initDecls
  let mut projectDefs : Std.HashMap (Name × Name) Bool := {}
  for (batchMods, env) in envBatches do
    let batchModuleSet : Lean.NameHashSet :=
      batchMods.foldl (init := {}) (·.insert ·)
    let moduleNames := env.allImportedModuleNames
    let (batchDecls, _) := env.const2ModIdx.fold
      (fun (st : Std.HashMap Name (Array DeclInfo) × AxiomSccState)
           (name : Name) (modIdx : ModuleIdx) =>
        let (acc, axiomCache) := st
        if modIdx.toNat < moduleNames.size then
          let modName := moduleNames[modIdx]!
          if !batchModuleSet.contains modName then st
          else if !(Filter.shouldIncludeModule config modName) then st
          else if Filter.isExcludedDecl env name then st
          else
            match env.find? name with
            | none => st
            | some ci =>
              let kind := classifyDecl env ci
              if !(shouldAnalyze config kind) then st
              else if kind == .ax && (isStandardAxiom name || name == ``sorryAx) then st
              else if kind == .defn && (isAutoGeneratedDef env name || env.isProjectionFn name) then st
              else
                let (axiomList, axiomCache) := collectAxiomsCached env name axiomCache
                let rawStatus := determineStatus config axiomList
                let status := if kind == .ax && rawStatus == .proven then .axiomatic else rawStatus
                let decl : DeclInfo := {
                  name       := name
                  moduleName := modName
                  kind       := kind
                  status     := status
                  axioms     := axiomList
                }
                let current := acc.getD modName #[]
                (acc.insert modName (current.push decl), axiomCache)
        else st
      )
      (processedDecls, {})
    processedDecls := batchDecls
    projectDefs := collectProjectDefs env moduleNames batchModuleSet config projectDefs

  -- Collect defs referenced by theorem types across all loaded batches
  let mut coveredDefs : Std.HashSet (Name × Name) := {}
  for (batchMods, env) in envBatches do
    let batchModuleSet : Lean.NameHashSet :=
      batchMods.foldl (init := {}) (·.insert ·)
    let moduleNames := env.allImportedModuleNames
    coveredDefs := collectCoveredDefs env moduleNames batchModuleSet projectDefs coveredDefs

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

  -- Build module results
  let modules := modulesToLoad.filterMap fun modName =>
    match processedDecls.get? modName with
    | some decls =>
      let sorted := decls.qsort (fun a b => toString a.name < toString b.name)
      some { moduleName := modName, declarations := sorted,
             defTotal := modPureTotal.getD modName 0,
             defCovered := modPureCovered.getD modName 0,
             allDefTotal := modAllTotal.getD modName 0,
             allDefCovered := modAllCovered.getD modName 0 : ModuleResult }
    | none => none

  -- Build uncovered pure and IO defs lists
  let sortDefs (arr : Array DefCoverageInfo) : Array DefCoverageInfo :=
    arr.qsort fun a b =>
      if toString a.name == toString b.name then toString a.moduleName < toString b.moduleName
      else toString a.name < toString b.name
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
  }

end LeanCoverage.Analysis
