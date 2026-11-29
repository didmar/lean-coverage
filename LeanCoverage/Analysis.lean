import Lean
import LeanCoverage.Types
import LeanCoverage.Filter

namespace LeanCoverage.Analysis

open Lean

/-- Check if an axiom name is one of the standard Lean axioms. -/
def isStandardAxiom (name : Name) : Bool :=
  name == ``propext || name == ``Classical.choice || name == ``Quot.sound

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
    else if config.strict then .axiomatic else .proven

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
  let env ← loadProjectEnv config.projectDir
  let projectModuleNames ← discoverProjectModules config.projectDir
  let projectModuleSet : Lean.NameHashSet :=
    projectModuleNames.foldl (init := {}) (·.insert ·)
  let moduleNames := env.allImportedModuleNames

  -- Initialize module declarations map
  let initDecls : Std.HashMap Name (Array DeclInfo) :=
    projectModuleNames.foldl (init := {}) fun acc modName =>
      if Filter.shouldIncludeModule config modName then acc.insert modName #[]
      else acc

  -- Process all constants by iterating over const2ModIdx
  let processedDecls := env.const2ModIdx.fold
    (fun (acc : Std.HashMap Name (Array DeclInfo)) (name : Name) (modIdx : ModuleIdx) =>
      if modIdx.toNat < moduleNames.size then
        let modName := moduleNames[modIdx]!
        if !projectModuleSet.contains modName then acc
        else if !(Filter.shouldIncludeModule config modName) then acc
        else if Filter.isExcludedDecl env name then acc
        else
          match env.find? name with
          | none => acc
          | some ci =>
            let kind := classifyDecl env ci
            if !(shouldAnalyze config kind) then acc
            else if kind == .ax && (isStandardAxiom name || name == ``sorryAx) then acc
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
    initDecls

  -- Resolve project name
  let projectName ← if config.projectDir.toString == "." then do
      let cwd ← IO.currentDir
      pure (cwd.fileName.getD "unknown")
    else
      pure (config.projectDir.normalize.fileName.getD "unknown")

  -- Collect all project defs (independent of --include defs)
  let projectDefs := collectProjectDefs env moduleNames projectModuleSet config
  -- Collect defs referenced by theorem types
  let coveredDefs := collectCoveredDefs env moduleNames projectModuleSet config projectDefs

  -- Compute per-module def counts
  let modDefTotal : Std.HashMap Name Nat := projectDefs.fold (init := {}) fun acc _ modName =>
    acc.insert modName (acc.getD modName 0 + 1)
  let modDefCovered : Std.HashMap Name Nat := coveredDefs.fold (init := {}) fun acc defName =>
    match projectDefs.get? defName with
    | some modName => acc.insert modName (acc.getD modName 0 + 1)
    | none => acc

  -- Build module results
  let modules := projectModuleNames.filterMap fun modName =>
    match processedDecls.get? modName with
    | some decls =>
      let sorted := decls.qsort (fun a b => toString a.name < toString b.name)
      some { moduleName := modName, declarations := sorted,
             defTotal := modDefTotal.getD modName 0,
             defCovered := modDefCovered.getD modName 0 : ModuleResult }
    | none => none

  -- Build uncovered defs list
  let uncoveredDefs : Array DefCoverageInfo := projectDefs.fold (init := #[]) fun acc defName modName =>
    if coveredDefs.contains defName then acc
    else acc.push { name := defName, moduleName := modName }
  let uncoveredDefs := uncoveredDefs.qsort (fun a b => toString a.name < toString b.name)

  return {
    projectName    := projectName
    leanVersion    := Lean.versionString
    modules        := modules
    defCovTotal    := projectDefs.size
    defCovCovered  := projectDefs.size - uncoveredDefs.size
    uncoveredDefs  := uncoveredDefs
  }

where
  /-- Check if a name is an auto-generated def that should be excluded from
      definition coverage (but not from proof completeness). -/
  isAutoGeneratedDef (name : Name) : Bool :=
    match name with
    | .str _ s =>
      s == "noConfusion" || s == "ctorElimType" ||
      -- Derived instances (instReprFoo, instBEqFoo, instToStringFoo, etc.)
      s.startsWith "inst" ||
      -- Sub-definitions of derived instances (e.g. instBEqFoo.beq, instReprFoo.repr)
      (match name with
       | .str (.str _ parent) _ => parent.startsWith "inst"
       | _ => false)
    | _ => false

  /-- Collect all project def names and their module names. -/
  collectProjectDefs (env : Environment) (moduleNames : Array Name)
      (projectModuleSet : Lean.NameHashSet) (config : Config) : Std.HashMap Name Name :=
    env.const2ModIdx.fold (fun (acc : Std.HashMap Name Name) (name : Name) (modIdx : ModuleIdx) =>
      if modIdx.toNat < moduleNames.size then
        let modName := moduleNames[modIdx]!
        if !projectModuleSet.contains modName then acc
        else if !(Filter.shouldIncludeModule config modName) then acc
        else if Filter.isExcludedDecl env name then acc
        else if isAutoGeneratedDef name then acc
        else
          match env.find? name with
          | some (.defnInfo di) =>
            if Lean.Meta.isInstanceCore env di.name then acc
            else if env.isProjectionFn di.name then acc
            else acc.insert name modName
          | _ => acc
      else acc) {}

  /-- Collect defs referenced by theorem type expressions. -/
  collectCoveredDefs (env : Environment) (moduleNames : Array Name)
      (projectModuleSet : Lean.NameHashSet) (config : Config)
      (projectDefs : Std.HashMap Name Name) : Lean.NameHashSet :=
    env.const2ModIdx.fold (fun (acc : Lean.NameHashSet) (name : Name) (modIdx : ModuleIdx) =>
      if modIdx.toNat < moduleNames.size then
        let modName := moduleNames[modIdx]!
        if !projectModuleSet.contains modName then acc
        else if !(Filter.shouldIncludeModule config modName) then acc
        else if Filter.isExcludedDecl env name then acc
        else
          match env.find? name with
          | some (.thmInfo ti) =>
            ti.type.foldConsts acc fun c acc =>
              if projectDefs.contains c then acc.insert c else acc
          | _ => acc
      else acc) {}

end LeanCoverage.Analysis
