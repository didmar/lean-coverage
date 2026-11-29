import Lean.Data.Json
import LeanCoverage.Types

namespace LeanCoverage.Report

open LeanCoverage

/-- Compute summary statistics from analysis results. -/
def computeSummary (result : AnalysisResult) : Summary :=
  result.modules.foldl
    (init := { totalDeclarations := 0, proven := 0, sorryCount := 0, trusted := 0, axiomatic := 0 })
    fun acc mod =>
      mod.declarations.foldl (init := acc) fun acc decl =>
        match decl.status with
        | .proven    => { acc with totalDeclarations := acc.totalDeclarations + 1, proven := acc.proven + 1 }
        | .hasSorry  => { acc with totalDeclarations := acc.totalDeclarations + 1, sorryCount := acc.sorryCount + 1 }
        | .trusted   => { acc with totalDeclarations := acc.totalDeclarations + 1, trusted := acc.trusted + 1 }
        | .axiomatic => { acc with totalDeclarations := acc.totalDeclarations + 1, axiomatic := acc.axiomatic + 1 }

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

/-- Format pure def coverage with optional all-def coverage in parentheses when IO defs exist. -/
private def formatDefCell (pureCov allCov : Float) (hasIO : Bool) : String :=
  if hasIO then
    s!"{formatPercent pureCov} ({formatPercent allCov})"
  else
    formatPercent pureCov

/-- Print terminal table output. -/
private def printTerminal (result : AnalysisResult) (summary : Summary) : IO Unit := do
  IO.println s!"lean-coverage report: {result.projectName}\n"
  let showStrictCols := summary.trusted > 0 || summary.axiomatic > 0
  let hasIO := result.allDefCovTotal > result.defCovTotal
  let defColWidth := if hasIO then 18 else 10
  let defColHeader := if hasIO then "Def Cov (All)" else "Def Cov"
  let hdr := padRight "Module" 40 ++ padLeft "Total" 8 ++ padLeft "Proven" 8 ++
             padLeft "Sorry" 8 ++
             (if showStrictCols then padLeft "Trusted" 9 ++ padLeft "Axiom" 8 else "") ++
             padLeft "Proof Cov" 10 ++ padLeft defColHeader defColWidth
  IO.println hdr
  IO.println (repeatChar '─' hdr.length)
  for mod in result.modules do
    let total := mod.declarations.size
    let proven := mod.declarations.filter (·.status == .proven) |>.size
    let sryN := mod.declarations.filter (·.status == .hasSorry) |>.size
    let trustedN := mod.declarations.filter (·.status == .trusted) |>.size
    let axiomN := mod.declarations.filter (·.status == .axiomatic) |>.size
    let cov := if total == 0 then 1.0 else Float.ofNat proven / Float.ofNat total
    let defCov := if mod.defTotal == 0 then 1.0
                  else Float.ofNat mod.defCovered / Float.ofNat mod.defTotal
    let allDefCov := if mod.allDefTotal == 0 then 1.0
                     else Float.ofNat mod.allDefCovered / Float.ofNat mod.allDefTotal
    let row := padRight mod.moduleName.toString 40 ++
               padLeft (toString total) 8 ++
               padLeft (toString proven) 8 ++
               padLeft (toString sryN) 8 ++
               (if showStrictCols then padLeft (toString trustedN) 9 ++ padLeft (toString axiomN) 8 else "") ++
               padLeft (formatPercent cov) 10 ++
               padLeft (formatDefCell defCov allDefCov hasIO) defColWidth
    IO.println row
  IO.println (repeatChar '─' hdr.length)
  let totalRow := padRight "TOTAL" 40 ++
                  padLeft (toString summary.totalDeclarations) 8 ++
                  padLeft (toString summary.proven) 8 ++
                  padLeft (toString summary.sorryCount) 8 ++
                  (if showStrictCols then padLeft (toString summary.trusted) 9 ++ padLeft (toString summary.axiomatic) 8 else "") ++
                  padLeft (formatPercent summary.coverage) 10 ++
                  padLeft (formatDefCell result.defCoverage result.allDefCoverage hasIO) defColWidth
  IO.println totalRow
  -- List sorry declarations
  let sorryDecls := result.modules.foldl (init := #[]) fun acc mod =>
    mod.declarations.foldl (init := acc) fun acc decl =>
      if decl.status == .hasSorry then acc.push decl else acc
  if !sorryDecls.isEmpty then
    IO.println s!"\nDeclarations using sorry ({sorryDecls.size}):"
    for decl in sorryDecls do
      IO.println s!"  - {decl.name} ({decl.kind})"
  -- List trusted declarations (native_decide)
  let trustedDecls := result.modules.foldl (init := #[]) fun acc mod =>
    mod.declarations.foldl (init := acc) fun acc decl =>
      if decl.status == .trusted then acc.push decl else acc
  if !trustedDecls.isEmpty then
    IO.println s!"\nTrusted declarations (native_decide) ({trustedDecls.size}):"
    for decl in trustedDecls do
      IO.println s!"  - {decl.name} ({decl.kind})"
  -- List axiomatic declarations
  let axiomaticDecls := result.modules.foldl (init := #[]) fun acc mod =>
    mod.declarations.foldl (init := acc) fun acc decl =>
      if decl.status == .axiomatic then acc.push decl else acc
  if !axiomaticDecls.isEmpty then
    IO.println s!"\nAxiomatic declarations ({axiomaticDecls.size}):"
    for decl in axiomaticDecls do
      IO.println s!"  - {decl.name} ({decl.kind})"
  -- List user axioms
  let axiomDecls := result.modules.foldl (init := #[]) fun acc mod =>
    mod.declarations.foldl (init := acc) fun acc decl =>
      if decl.kind == .ax then acc.push decl else acc
  if !axiomDecls.isEmpty then
    IO.println s!"\nUser axioms ({axiomDecls.size}):"
    for decl in axiomDecls do
      IO.println s!"  - {decl.name}"
  -- Definition coverage
  let allSuffix :=
    if hasIO then s!" (all defs: {result.allDefCovCovered}/{result.allDefCovTotal}, {formatPercent result.allDefCoverage})"
    else ""
  IO.println s!"\nDefinition coverage: {result.defCovCovered}/{result.defCovTotal} pure definitions referenced by theorems ({formatPercent result.defCoverage}){allSuffix}"
  if !result.uncoveredDefs.isEmpty then
    IO.println s!"\nUncovered pure definitions ({result.uncoveredDefs.size}):"
    for d in result.uncoveredDefs do
      IO.println s!"  - {d.name} ({d.moduleName})"
  if !result.uncoveredIODefs.isEmpty then
    IO.println s!"\nUncovered IO definitions ({result.uncoveredIODefs.size}):"
    for d in result.uncoveredIODefs do
      IO.println s!"  - {d.name} ({d.moduleName})"

/-- Build JSON output. -/
private def buildJson (result : AnalysisResult) (summary : Summary) : Lean.Json :=
  let natJson (n : Nat) : Lean.Json := Lean.Json.num ⟨Int.ofNat n, 0⟩
  let strJson := Lean.Json.str
  let declToJson (d : DeclInfo) : Lean.Json := Lean.Json.mkObj [
    ("name", strJson d.name.toString),
    ("kind", strJson (toString d.kind)),
    ("status", strJson (toString d.status)),
    ("axioms", Lean.Json.arr (d.axioms.map fun a => strJson a.toString))
  ]
  let modToJson (m : ModuleResult) : Lean.Json := Lean.Json.mkObj [
    ("moduleName", strJson m.moduleName.toString),
    ("declarations", Lean.Json.arr (m.declarations.map declToJson))
  ]
  let sorryNames := result.modules.foldl (init := #[]) fun acc mod =>
    mod.declarations.foldl (init := acc) fun acc decl =>
      if decl.status == .hasSorry then acc.push (strJson decl.name.toString) else acc
  let axiomNames := result.modules.foldl (init := #[]) fun acc mod =>
    mod.declarations.foldl (init := acc) fun acc decl =>
      if decl.kind == .ax then acc.push (strJson decl.name.toString) else acc
  let defInfoToJson (d : DefCoverageInfo) : Lean.Json := Lean.Json.mkObj [
    ("name", strJson d.name.toString),
    ("moduleName", strJson d.moduleName.toString)
  ]
  let uncoveredDefJson := result.uncoveredDefs.map defInfoToJson
  let uncoveredIODefJson := result.uncoveredIODefs.map defInfoToJson
  Lean.Json.mkObj [
    ("projectName", strJson result.projectName),
    ("leanVersion", strJson result.leanVersion),
    ("summary", Lean.Json.mkObj [
      ("totalDeclarations", natJson summary.totalDeclarations),
      ("proven", natJson summary.proven),
      ("sorry", natJson summary.sorryCount),
      ("trusted", natJson summary.trusted),
      ("axiomatic", natJson summary.axiomatic),
      ("coverage", strJson (formatPercent summary.coverage)),
      ("defCovTotal", natJson result.defCovTotal),
      ("defCovCovered", natJson result.defCovCovered),
      ("defCoverage", strJson (formatPercent result.defCoverage)),
      ("allDefCovTotal", natJson result.allDefCovTotal),
      ("allDefCovCovered", natJson result.allDefCovCovered),
      ("allDefCoverage", strJson (formatPercent result.allDefCoverage))
    ]),
    ("modules", Lean.Json.arr (result.modules.map modToJson)),
    ("sorryDeclarations", Lean.Json.arr sorryNames),
    ("userAxioms", Lean.Json.arr axiomNames),
    ("uncoveredDefinitions", Lean.Json.arr uncoveredDefJson),
    ("uncoveredIODefinitions", Lean.Json.arr uncoveredIODefJson)
  ]

/-- Print oneline output. -/
private def printOneline (summary : Summary) (result : AnalysisResult) : IO Unit := do
  let total := summary.proven + summary.sorryCount + summary.trusted + summary.axiomatic
  let allSuffix :=
    if result.allDefCovTotal > result.defCovTotal then
      s!" (all: {result.allDefCovCovered}/{result.allDefCovTotal}, {formatPercent result.allDefCoverage})"
    else ""
  IO.println s!"lean-coverage: {summary.proven}/{total} declarations proven ({formatPercent summary.coverage}) | {summary.sorryCount} sorry, {summary.trusted} trusted, {summary.axiomatic} axiomatic | {result.defCovCovered}/{result.defCovTotal} pure defs covered ({formatPercent result.defCoverage}){allSuffix}"

/-- Print report in the configured format. -/
def printReport (config : Config) (result : AnalysisResult) (summary : Summary) : IO Unit := do
  match config.format with
  | .terminal => printTerminal result summary
  | .json     => IO.println (buildJson result summary).pretty
  | .oneline  => printOneline summary result

end LeanCoverage.Report
