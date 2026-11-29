import Cli
import LeanCoverage.Types
import LeanCoverage.Analysis
import LeanCoverage.Report

namespace LeanCoverage

open Cli

private def pow10 : Nat → Float
  | 0 => 1.0
  | n + 1 => 10.0 * pow10 n

private def parseFloat? (s : String) : Option Float :=
  match s.splitOn "." with
  | [whole] => whole.toNat?.map Float.ofNat
  | [whole, frac] => do
    let w ← whole.toNat?
    let f ← frac.toNat?
    return Float.ofNat w + Float.ofNat f / pow10 frac.length
  | _ => none

private def parseConfig (p : Parsed) : Except String Config := do
  let format := if p.hasFlag "format" then
    match (p.flag! "format").as! String with
    | "json"    => OutputFormat.json
    | "oneline" => OutputFormat.oneline
    | _         => OutputFormat.terminal
  else OutputFormat.terminal
  let minCoverage ← if p.hasFlag "min-coverage" then
    let raw := (p.flag! "min-coverage").as! String
    match parseFloat? raw with
    | some v =>
      if v.isFinite && 0.0 <= v && v <= 1.0 then
        pure (some v)
      else
        throw s!"Invalid --min-coverage value '{raw}': expected a number between 0.0 and 1.0"
    | none =>
      throw s!"Invalid --min-coverage value '{raw}': expected a number between 0.0 and 1.0"
  else pure none
  let (inclDefs, inclInst, inclOpaq) := if p.hasFlag "include" then
    let vals := ((p.flag! "include").as! String).splitOn ","
    (vals.elem "defs", vals.elem "instances", vals.elem "opaques")
  else (false, false, false)
  let modPats := if p.hasFlag "module" then
    ((p.flag! "module").as! String).splitOn "," |>.toArray
  else #[]
  let exclPats := if p.hasFlag "exclude-module" then
    ((p.flag! "exclude-module").as! String).splitOn "," |>.toArray
  else #[]
  let projectDir := if p.hasFlag "project" then
    (p.flag! "project").as! String
  else "."
  return {
    format           := format
    minCoverage      := minCoverage
    includeDefs      := inclDefs
    includeInstances := inclInst
    includeOpaques   := inclOpaq
    strict           := p.hasFlag "strict"
    modulePatterns   := modPats
    excludePatterns  := exclPats
    projectDir       := projectDir
  }

unsafe def runLeanCoverage (p : Parsed) : IO UInt32 := do
  let config ← match parseConfig p with
    | .ok cfg => pure cfg
    | .error msg =>
      IO.eprintln s!"Error: {msg}"
      return 2
  let result ← Analysis.analyzeProject config
  let summary := Report.computeSummary result
  Report.printReport config result summary
  match config.minCoverage with
  | some threshold =>
    if summary.coverage < threshold then
      if config.format == .terminal then
        IO.eprintln s!"Coverage {Report.formatPercent summary.coverage} is below threshold {Report.formatPercent threshold}"
      return 1
    else return 0
  | none => return 0

unsafe def leanCoverageCmd : Cmd := `[Cli|
  "lean-coverage" VIA runLeanCoverage; ["0.1.0"]
  "Analyze proof coverage in Lean 4 projects."

  FLAGS:
    format : String;             "Output format: terminal, json, or oneline (default: terminal)"
    "min-coverage" : String;     "Minimum coverage threshold (0.0-1.0), exit code 1 if below"
    "include" : String;          "Include extra declaration types: defs,instances,opaques (comma-separated)"
    strict;                      "Classify declarations depending on native_decide as trusted and user axioms as axiomatic (by default they count as proven)"
    module : String;             "Only analyze modules matching glob patterns (comma-separated)"
    "exclude-module" : String;   "Exclude modules matching glob patterns (comma-separated)"
    project : String;            "Path to target project directory (default: current directory)"
]

end LeanCoverage
