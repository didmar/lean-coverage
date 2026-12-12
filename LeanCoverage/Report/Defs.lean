import Lean.Data.Json
import LeanCoverage.Types.Defs

namespace LeanCoverage.Report

open LeanCoverage

/-- Update a running summary with a single declaration. -/
def updateSummary (acc : Summary) (decl : DeclInfo) : Summary :=
  match decl.status with
  | .proven    => { acc with totalDeclarations := acc.totalDeclarations + 1, proven := acc.proven + 1 }
  | .hasSorry  => { acc with
      totalDeclarations := acc.totalDeclarations + 1,
      sorryCount := acc.sorryCount + 1,
      directSorryCount := if decl.directSorry then acc.directSorryCount + 1 else acc.directSorryCount
    }
  | .trusted   => { acc with totalDeclarations := acc.totalDeclarations + 1, trusted := acc.trusted + 1 }
  | .axiomatic => { acc with totalDeclarations := acc.totalDeclarations + 1, axiomatic := acc.axiomatic + 1 }

/-- Compute summary statistics from analysis results. -/
def computeSummary (result : AnalysisResult) : Summary :=
  result.modules.foldl
    (init := { totalDeclarations := 0, proven := 0, sorryCount := 0, directSorryCount := 0, trusted := 0, axiomatic := 0 })
    fun acc mod =>
      mod.declarations.foldl updateSummary acc

private def repeatChar (c : Char) (n : Nat) : String :=
  (List.replicate n c).foldl String.push ""

private def padRight (s : String) (width : Nat) : String :=
  s ++ repeatChar ' ' (width - s.length)

private def padLeft (s : String) (width : Nat) : String :=
  repeatChar ' ' (width - s.length) ++ s

/-- Format a Float coverage ratio as a percentage string like "92.3%". -/
def formatPercent (f : Float) : String :=
  let pct10 := (f * 1000.0 + 0.5).toUInt64.toNat
  let whole := pct10 / 10
  let frac := pct10 % 10
  s!"{whole}.{frac}%"

/-- Format a covered/total ratio, returning `zeroLabel` (e.g. `"N/A"` or `"-"`) when `total == 0`. -/
def formatRatio (covered total : Nat) (zeroLabel : String := "N/A") : String :=
  if total == 0 then zeroLabel
  else formatPercent (Float.ofNat covered / Float.ofNat total)

/-- Format pure def coverage with optional all-def coverage in parentheses when IO defs exist. -/
def formatDefCell (pureCov pureTot allCov allTot : Nat) (hasIO : Bool)
    (zeroLabel : String) : String :=
  if !hasIO then
    formatRatio pureCov pureTot zeroLabel
  else if pureTot == 0 && allTot == 0 then
    zeroLabel
  else
    s!"{formatRatio pureCov pureTot zeroLabel} ({formatRatio allCov allTot zeroLabel})"

/-- Label of a module in the terminal table: test modules get a `(test)` suffix. -/
def moduleLabel (mod : ModuleResult) : String :=
  if mod.isTest then s!"{mod.moduleName} (test)" else mod.moduleName.toString

/-- A module with no theorems and no definitions, such as a file that only
    re-exports other modules. The terminal table leaves it out. -/
def isEmptyModule (mod : ModuleResult) : Bool :=
  mod.declarations.isEmpty && mod.allDefTotal == 0

/-- Width of the module column: at least 40, and one more than the longest label. -/
def moduleColWidth (mods : Array ModuleResult) : Nat :=
  mods.foldl (fun w mod => max w ((moduleLabel mod).length + 1)) 40

/-- Print terminal table output. -/
private def printTerminal (result : AnalysisResult) (summary : Summary) : IO Unit := do
  IO.println s!"lean-coverage report: {result.projectName}\n"
  let showStrictCols := summary.trusted > 0 || summary.axiomatic > 0
  let hasIO := result.allDefCovTotal > result.defCovTotal
  let defColWidth := if hasIO then 18 else 10
  let defColHeader := if hasIO then "Def Cov (All)" else "Def Cov"
  let shownModules := result.modules.filter (!isEmptyModule ·)
  let modColWidth := moduleColWidth shownModules
  let hdr := padRight "Module" modColWidth ++ padLeft "Total" 8 ++ padLeft "Proven" 8 ++
             padLeft "Sorry" 8 ++
             (if showStrictCols then padLeft "Trusted" 9 ++ padLeft "Axiom" 8 else "") ++
             padLeft "Proof Cov" 10 ++ padLeft defColHeader defColWidth
  IO.println hdr
  IO.println (repeatChar '─' hdr.length)
  for mod in shownModules do
    let total := mod.declarations.size
    let proven := mod.declarations.filter (·.status == .proven) |>.size
    let sryN := mod.declarations.filter (·.status == .hasSorry) |>.size
    let trustedN := mod.declarations.filter (·.status == .trusted) |>.size
    let axiomN := mod.declarations.filter (·.status == .axiomatic) |>.size
    let row := padRight (moduleLabel mod) modColWidth ++
               padLeft (toString total) 8 ++
               padLeft (toString proven) 8 ++
               padLeft (toString sryN) 8 ++
               (if showStrictCols then padLeft (toString trustedN) 9 ++ padLeft (toString axiomN) 8 else "") ++
               padLeft (formatRatio proven total "-") 10 ++
               padLeft (formatDefCell mod.defCovered mod.defTotal mod.allDefCovered mod.allDefTotal hasIO "-") defColWidth
    IO.println row
  IO.println (repeatChar '─' hdr.length)
  let totalRow := padRight "TOTAL" modColWidth ++
                  padLeft (toString summary.totalDeclarations) 8 ++
                  padLeft (toString summary.proven) 8 ++
                  padLeft (toString summary.sorryCount) 8 ++
                  (if showStrictCols then padLeft (toString summary.trusted) 9 ++ padLeft (toString summary.axiomatic) 8 else "") ++
                  padLeft (formatRatio summary.proven summary.totalDeclarations "N/A") 10 ++
                  padLeft (formatDefCell result.defCovCovered result.defCovTotal result.allDefCovCovered result.allDefCovTotal hasIO "N/A") defColWidth
  IO.println totalRow
  if !result.testModules.isEmpty then
    let names := ", ".intercalate (result.testModules.map toString).toList
    IO.println s!"\nTest modules (theorems count as evidence, their definitions are not in definition coverage): {names}"
  -- List sorry declarations (distinguishing direct sorrys from transitive dependents)
  let directSorryDecls := result.modules.foldl (init := #[]) fun acc mod =>
    mod.declarations.foldl (init := acc) fun acc decl =>
      if decl.status == .hasSorry && decl.directSorry then acc.push decl else acc
  let transitiveSorryDecls := result.modules.foldl (init := #[]) fun acc mod =>
    mod.declarations.foldl (init := acc) fun acc decl =>
      if decl.status == .hasSorry && !decl.directSorry then acc.push decl else acc
  if !directSorryDecls.isEmpty then
    IO.println s!"\nDeclarations with direct sorry ({directSorryDecls.size}):"
    for decl in directSorryDecls do
      IO.println s!"  - {displayName decl.name} ({decl.kind})"
  if !transitiveSorryDecls.isEmpty then
    IO.println s!"\nDeclarations transitively depending on sorry ({transitiveSorryDecls.size}):"
    for decl in transitiveSorryDecls do
      IO.println s!"  - {displayName decl.name} ({decl.kind})"
  -- List trusted declarations (native_decide)
  let trustedDecls := result.modules.foldl (init := #[]) fun acc mod =>
    mod.declarations.foldl (init := acc) fun acc decl =>
      if decl.status == .trusted then acc.push decl else acc
  if !trustedDecls.isEmpty then
    IO.println s!"\nTrusted declarations (native_decide) ({trustedDecls.size}):"
    for decl in trustedDecls do
      IO.println s!"  - {displayName decl.name} ({decl.kind})"
  -- List axiomatic declarations
  let axiomaticDecls := result.modules.foldl (init := #[]) fun acc mod =>
    mod.declarations.foldl (init := acc) fun acc decl =>
      if decl.status == .axiomatic then acc.push decl else acc
  if !axiomaticDecls.isEmpty then
    IO.println s!"\nAxiomatic declarations ({axiomaticDecls.size}):"
    for decl in axiomaticDecls do
      IO.println s!"  - {displayName decl.name} ({decl.kind})"
  -- List user axioms
  let axiomDecls := result.modules.foldl (init := #[]) fun acc mod =>
    mod.declarations.foldl (init := acc) fun acc decl =>
      if decl.kind == .ax then acc.push decl else acc
  if !axiomDecls.isEmpty then
    IO.println s!"\nUser axioms ({axiomDecls.size}):"
    for decl in axiomDecls do
      IO.println s!"  - {displayName decl.name}"
  -- Definition coverage
  let purePct := formatRatio result.defCovCovered result.defCovTotal "N/A"
  let allPct := formatRatio result.allDefCovCovered result.allDefCovTotal "N/A"
  let allSuffix :=
    if hasIO then s!" (all defs: {result.allDefCovCovered}/{result.allDefCovTotal}, {allPct})"
    else ""
  IO.println s!"\nDefinition coverage: {result.defCovCovered}/{result.defCovTotal} pure definitions referenced by proven theorems ({purePct}){allSuffix}"
  if !result.uncoveredDefs.isEmpty then
    IO.println s!"\nUncovered pure definitions ({result.uncoveredDefs.size}):"
    for d in result.uncoveredDefs do
      IO.println s!"  - {displayName d.name} ({d.moduleName})"
  if !result.uncoveredIODefs.isEmpty then
    IO.println s!"\nUncovered IO definitions ({result.uncoveredIODefs.size}):"
    for d in result.uncoveredIODefs do
      IO.println s!"  - {displayName d.name} ({d.moduleName})"

/-- Build JSON output. -/
private def buildJson (result : AnalysisResult) (summary : Summary) : Lean.Json :=
  let natJson (n : Nat) : Lean.Json := Lean.Json.num ⟨Int.ofNat n, 0⟩
  let strJson := Lean.Json.str
  -- Private names are emitted without their `_private.<Module>.0.` prefix;
  -- object entries carry an explicit `private` flag.
  let userName (n : Lean.Name) : String := (Lean.privateToUserName n).toString
  let declToJson (d : DeclInfo) : Lean.Json := Lean.Json.mkObj [
    ("name", strJson (userName d.name)),
    ("private", Lean.Json.bool (Lean.isPrivateName d.name)),
    ("kind", strJson (toString d.kind)),
    ("status", strJson (toString d.status)),
    ("directSorry", Lean.Json.bool d.directSorry),
    ("axioms", Lean.Json.arr (d.axioms.map fun a => strJson a.toString))
  ]
  let modToJson (m : ModuleResult) : Lean.Json := Lean.Json.mkObj [
    ("moduleName", strJson m.moduleName.toString),
    ("test", Lean.Json.bool m.isTest),
    ("declarations", Lean.Json.arr (m.declarations.map declToJson))
  ]
  let sorryNames := result.modules.foldl (init := #[]) fun acc mod =>
    mod.declarations.foldl (init := acc) fun acc decl =>
      if decl.status == .hasSorry then acc.push (strJson (userName decl.name)) else acc
  let directSorryNames := result.modules.foldl (init := #[]) fun acc mod =>
    mod.declarations.foldl (init := acc) fun acc decl =>
      if decl.status == .hasSorry && decl.directSorry then acc.push (strJson (userName decl.name)) else acc
  let transitiveSorryNames := result.modules.foldl (init := #[]) fun acc mod =>
    mod.declarations.foldl (init := acc) fun acc decl =>
      if decl.status == .hasSorry && !decl.directSorry then acc.push (strJson (userName decl.name)) else acc
  let axiomNames := result.modules.foldl (init := #[]) fun acc mod =>
    mod.declarations.foldl (init := acc) fun acc decl =>
      if decl.kind == .ax then acc.push (strJson (userName decl.name)) else acc
  let defInfoToJson (d : DefCoverageInfo) : Lean.Json := Lean.Json.mkObj [
    ("name", strJson (userName d.name)),
    ("private", Lean.Json.bool (Lean.isPrivateName d.name)),
    ("moduleName", strJson d.moduleName.toString)
  ]
  let uncoveredDefJson := result.uncoveredDefs.map defInfoToJson
  let uncoveredIODefJson := result.uncoveredIODefs.map defInfoToJson
  let transitiveSorryCount := summary.sorryCount - summary.directSorryCount
  Lean.Json.mkObj [
    ("projectName", strJson result.projectName),
    ("leanVersion", strJson result.leanVersion),
    ("summary", Lean.Json.mkObj [
      ("totalDeclarations", natJson summary.totalDeclarations),
      ("proven", natJson summary.proven),
      ("sorry", natJson summary.sorryCount),
      ("directSorry", natJson summary.directSorryCount),
      ("transitiveSorry", natJson transitiveSorryCount),
      ("trusted", natJson summary.trusted),
      ("axiomatic", natJson summary.axiomatic),
      ("coverage", strJson (formatRatio summary.proven summary.totalDeclarations "N/A")),
      ("defCovTotal", natJson result.defCovTotal),
      ("defCovCovered", natJson result.defCovCovered),
      ("defCoverage", strJson (formatRatio result.defCovCovered result.defCovTotal "N/A")),
      ("allDefCovTotal", natJson result.allDefCovTotal),
      ("allDefCovCovered", natJson result.allDefCovCovered),
      ("allDefCoverage", strJson (formatRatio result.allDefCovCovered result.allDefCovTotal "N/A"))
    ]),
    ("modules", Lean.Json.arr (result.modules.map modToJson)),
    ("testModules", Lean.Json.arr (result.testModules.map (strJson ·.toString))),
    ("sorryDeclarations", Lean.Json.arr sorryNames),
    ("directSorryDeclarations", Lean.Json.arr directSorryNames),
    ("transitiveSorryDeclarations", Lean.Json.arr transitiveSorryNames),
    ("userAxioms", Lean.Json.arr axiomNames),
    ("uncoveredDefinitions", Lean.Json.arr uncoveredDefJson),
    ("uncoveredIODefinitions", Lean.Json.arr uncoveredIODefJson)
  ]

/-- Print oneline output. -/
private def printOneline (summary : Summary) (result : AnalysisResult) : IO Unit := do
  let total := summary.proven + summary.sorryCount + summary.trusted + summary.axiomatic
  let proofPct := formatRatio summary.proven total "N/A"
  let transitiveSorry := summary.sorryCount - summary.directSorryCount
  let sorryStr :=
    if transitiveSorry > 0 then
      s!"{summary.sorryCount} sorry ({summary.directSorryCount} direct, {transitiveSorry} transitive)"
    else
      s!"{summary.sorryCount} sorry"
  let purePct := formatRatio result.defCovCovered result.defCovTotal "N/A"
  let allPct := formatRatio result.allDefCovCovered result.allDefCovTotal "N/A"
  let allSuffix :=
    if result.allDefCovTotal > result.defCovTotal then
      s!" (all: {result.allDefCovCovered}/{result.allDefCovTotal}, {allPct})"
    else ""
  IO.println s!"lean-coverage: {summary.proven}/{total} declarations proven ({proofPct}) | {sorryStr}, {summary.trusted} trusted, {summary.axiomatic} axiomatic | {result.defCovCovered}/{result.defCovTotal} pure defs covered ({purePct}){allSuffix}"

/-- Print report in the configured format. -/
def printReport (config : Config) (result : AnalysisResult) (summary : Summary) : IO Unit := do
  match config.format with
  | .terminal => printTerminal result summary
  | .json     => IO.println (buildJson result summary).pretty
  | .oneline  => printOneline summary result

end LeanCoverage.Report
