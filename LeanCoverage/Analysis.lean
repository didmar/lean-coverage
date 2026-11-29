import Lean
import LeanCoverage.Types
import LeanCoverage.Filter

namespace LeanCoverage.Analysis

open Lean

/-- Check if an axiom name is one of the standard Lean axioms. -/
def isStandardAxiom (name : Name) : Bool :=
  name == ``propext || name == ``Classical.choice || name == ``Quot.sound

/-- Check if an axiom name is a compiler-trust axiom (introduced by `native_decide`). -/
def isTrustCompilerAxiom (name : Name) : Bool :=
  name == ``Lean.trustCompiler || name == ``Lean.ofReduceBool || name == ``Lean.ofReduceNat

/-- Get the transitive axiom closure for a constant. -/
def getAxioms (env : Environment) (name : Name) : Array Name :=
  ((CollectAxioms.collect name).run env |>.run {}).2.axioms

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

/-- Discover project module names by scanning .olean files in the build dir. -/
def discoverProjectModules (projectDir : System.FilePath) : IO (Array Name) := do
  let buildDir ← resolveBuildDir projectDir
  let allFiles ← walkDir buildDir
  let buildDirStr := buildDir.toString
  let mut modules := #[]
  for file in allFiles do
    let path := file.toString
    if path.endsWith ".olean" then
      -- Strip build dir prefix and .olean suffix, convert / to .
      let relPath := path.drop (buildDirStr.length + 1) |>.dropRight 6
      let modName := pathToModuleName (relPath.replace "\\" "/")
      modules := modules.push modName
  return modules

/-- Import modules into non-conflicting environment batches, splitting only if
    two modules define conflicting declarations (e.g., multiple executables defining `main`). -/
private unsafe def importModulesPartitioned (mods : Array Name)
    : IO (Array (Array Name × Environment)) := do
  if mods.isEmpty then return #[]
  let imports := mods.map fun m => { module := m : Import }
  try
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
  let mut projectDefs : Std.HashSet (Name × Name) := {}
  for (batchMods, env) in envBatches do
    let batchModuleSet : Lean.NameHashSet :=
      batchMods.foldl (init := {}) (·.insert ·)
    let moduleNames := env.allImportedModuleNames
    processedDecls := env.const2ModIdx.fold
      (fun (acc : Std.HashMap Name (Array DeclInfo)) (name : Name) (modIdx : ModuleIdx) =>
        if modIdx.toNat < moduleNames.size then
          let modName := moduleNames[modIdx]!
          if !batchModuleSet.contains modName then acc
          else if !(Filter.shouldIncludeModule config modName) then acc
          else if Filter.isExcludedDecl env name then acc
          else
            match env.find? name with
            | none => acc
            | some ci =>
              let kind := classifyDecl env ci
              if !(shouldAnalyze config kind) then acc
              else if kind == .ax && (isStandardAxiom name || name == ``sorryAx) then acc
              else if kind == .defn && (isAutoGeneratedDef env name || env.isProjectionFn name) then acc
              else
                let axiomList := getAxioms env name
                let status := determineStatus config axiomList
                let decl : DeclInfo := {
                  name       := name
                  moduleName := modName
                  kind       := kind
                  status     := status
                  axioms     := axiomList
                }
                let current := acc.getD modName #[]
                acc.insert modName (current.push decl)
        else acc
      )
      processedDecls
    projectDefs := collectProjectDefs env moduleNames batchModuleSet config projectDefs

  -- Collect defs referenced by theorem types across all loaded batches
  let mut coveredDefs : Std.HashSet (Name × Name) := {}
  for (batchMods, env) in envBatches do
    let batchModuleSet : Lean.NameHashSet :=
      batchMods.foldl (init := {}) (·.insert ·)
    let moduleNames := env.allImportedModuleNames
    coveredDefs := collectCoveredDefs env moduleNames batchModuleSet config projectDefs coveredDefs

  -- Resolve project name
  let projectName ← if config.projectDir.toString == "." then do
      let cwd ← IO.currentDir
      pure (cwd.fileName.getD "unknown")
    else
      pure (config.projectDir.normalize.fileName.getD "unknown")

  -- Compute per-module def counts
  let modDefTotal : Std.HashMap Name Nat := projectDefs.fold (init := {}) fun acc (modName, _) =>
    acc.insert modName (acc.getD modName 0 + 1)
  let modDefCovered : Std.HashMap Name Nat := coveredDefs.fold (init := {}) fun acc (modName, _) =>
    acc.insert modName (acc.getD modName 0 + 1)

  -- Build module results
  let modules := modulesToLoad.filterMap fun modName =>
    match processedDecls.get? modName with
    | some decls =>
      let sorted := decls.qsort (fun a b => toString a.name < toString b.name)
      some { moduleName := modName, declarations := sorted,
             defTotal := modDefTotal.getD modName 0,
             defCovered := modDefCovered.getD modName 0 : ModuleResult }
    | none => none

  -- Build uncovered defs list
  let uncoveredDefs : Array DefCoverageInfo := projectDefs.fold (init := #[]) fun acc (modName, defName) =>
    if coveredDefs.contains (modName, defName) then acc
    else acc.push { name := defName, moduleName := modName }
  let uncoveredDefs := uncoveredDefs.qsort (fun a b =>
    if toString a.name == toString b.name then toString a.moduleName < toString b.moduleName
    else toString a.name < toString b.name)

  return {
    projectName    := projectName
    leanVersion    := Lean.versionString
    modules        := modules
    defCovTotal    := projectDefs.size
    defCovCovered  := projectDefs.size - uncoveredDefs.size
    uncoveredDefs  := uncoveredDefs
  }

where
  /-- Check if any ancestor of `name` is a typeclass instance (e.g. derived
      instance helper defs like `instBEqFoo.beq`, `instReprFoo.repr`). -/
  hasInstanceAncestor (env : Environment) : Name → Bool
    | .str parent _ => Lean.Meta.isInstanceCore env parent || hasInstanceAncestor env parent
    | .num parent _ => hasInstanceAncestor env parent
    | .anonymous    => false

  /-- Check if a name is an auto-generated def that should be excluded from
      definition coverage (but not from proof completeness). -/
  isAutoGeneratedDef (env : Environment) (name : Name) : Bool :=
    match name with
    | .str _ s =>
      s == "noConfusion" || s == "ctorElimType" || hasInstanceAncestor env name
    | _ => false

  /-- Collect all project def (moduleName, defName) pairs in a batch. -/
  collectProjectDefs (env : Environment) (moduleNames : Array Name)
      (batchModuleSet : Lean.NameHashSet) (config : Config)
      (init : Std.HashSet (Name × Name)) : Std.HashSet (Name × Name) :=
    env.const2ModIdx.fold (fun (acc : Std.HashSet (Name × Name)) (name : Name) (modIdx : ModuleIdx) =>
      if modIdx.toNat < moduleNames.size then
        let modName := moduleNames[modIdx]!
        if !batchModuleSet.contains modName then acc
        else if !(Filter.shouldIncludeModule config modName) then acc
        else if Filter.isExcludedDecl env name then acc
        else if isAutoGeneratedDef env name then acc
        else
          match env.find? name with
          | some (.defnInfo di) =>
            if Lean.Meta.isInstanceCore env di.name then acc
            else if env.isProjectionFn di.name then acc
            else acc.insert (modName, name)
          | _ => acc
      else acc) init

  /-- Collect defs referenced by theorem type expressions in a batch. -/
  collectCoveredDefs (env : Environment) (moduleNames : Array Name)
      (batchModuleSet : Lean.NameHashSet) (config : Config)
      (projectDefs : Std.HashSet (Name × Name))
      (init : Std.HashSet (Name × Name)) : Std.HashSet (Name × Name) :=
    env.const2ModIdx.fold (fun (acc : Std.HashSet (Name × Name)) (name : Name) (modIdx : ModuleIdx) =>
      if modIdx.toNat < moduleNames.size then
        let modName := moduleNames[modIdx]!
        if !batchModuleSet.contains modName then acc
        else if !(Filter.shouldIncludeModule config modName) then acc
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

end LeanCoverage.Analysis
