import LeanCoverage.Util.Defs
import LeanCoverage.Types.Defs
import LeanCoverage.Analysis.Defs
import LeanCoverage.Report.Defs
import LeanCoverage.Toolchain.Defs

namespace LeanCoverage

private def versionStr : String := "0.3.0"

private def helpText : String :=
"lean-coverage " ++ versionStr ++ "
Analyze proof coverage in Lean 4 projects.

USAGE:
  lean-coverage [FLAGS]

FLAGS:
  -h, --help                         Print this help message
  -v, --version                      Print version
  --format <terminal|json|oneline>   Output format (default: terminal)
  --min-coverage <0.0-1.0>           Minimum proof coverage threshold; exit 1 if below
  --min-def-coverage <0.0-1.0>       Minimum pure definition coverage threshold; exit 1 if below
  --include <list>                   Extra declaration types: defs,instances,opaques (comma-separated)
  --no-exclude <list>                Keep defs that def coverage excludes by default:
                                     literals,syntax,deprecated (comma-separated)
  --public-only                      Leave private definitions/instances/opaques out of the
                                     report and def coverage (private theorems still count)
  --strict                           Classify native_decide as trusted and user axioms as axiomatic
  --module <patterns>                Only analyze modules matching glob patterns (comma-separated)
  --exclude-module <patterns>        Exclude modules matching glob patterns (comma-separated);
                                     their proven theorems still count as evidence
  --test-module <patterns>           Test/spec modules (comma-separated globs): their theorems
                                     count, their definitions are not in def coverage
  --project <path>                   Path to target project directory (default: current directory)"

inductive CliAction where
  | run (config : Config)
  | showHelp
  | showVersion
  deriving Repr

private def pow10 : Nat → Float
  | 0 => 1.0
  | n + 1 => 10.0 * pow10 n

/-- Parse a non-negative decimal like `0.85` or `1`; anything else is `none`. -/
def parseFloat? (s : String) : Option Float :=
  match s.splitOn "." with
  | [whole] => whole.toNat?.map Float.ofNat
  | [whole, frac] => do
    let w ← whole.toNat?
    let f ← frac.toNat?
    return Float.ofNat w + Float.ofNat f / pow10 frac.length
  | _ => none

/-- Split `--flag=value` at the first `=`; `none` if there is no `=`. -/
def splitEqArg (arg : String) : Option (String × String) :=
  match arg.splitOn "=" with
  | k :: rest =>
    if rest.isEmpty then none
    else some (k, "=".intercalate rest)
  | [] => none

private def applyFlagValue (cfg : Config) (flag val : String) : Except String Config :=
  match flag with
  | "--format" =>
    match val with
    | "terminal" => .ok { cfg with format := .terminal }
    | "json"     => .ok { cfg with format := .json }
    | "oneline"  => .ok { cfg with format := .oneline }
    | _ => .error s!"Invalid --format value '{val}': expected terminal, json, or oneline"
  | "--min-coverage" =>
    match parseFloat? val with
    | some v =>
      if v.isFinite && 0.0 <= v && v <= 1.0 then
        .ok { cfg with minCoverage := some v }
      else
        .error s!"Invalid --min-coverage value '{val}': expected a number between 0.0 and 1.0"
    | none =>
      .error s!"Invalid --min-coverage value '{val}': expected a number between 0.0 and 1.0"
  | "--min-def-coverage" =>
    match parseFloat? val with
    | some v =>
      if v.isFinite && 0.0 <= v && v <= 1.0 then
        .ok { cfg with minDefCoverage := some v }
      else
        .error s!"Invalid --min-def-coverage value '{val}': expected a number between 0.0 and 1.0"
    | none =>
      .error s!"Invalid --min-def-coverage value '{val}': expected a number between 0.0 and 1.0"
  | "--include" => do
    let mut cfg := cfg
    for raw in val.splitOn "," do
      let tok := trimStr raw
      if tok.isEmpty then continue
      match tok with
      | "defs"      => cfg := { cfg with includeDefs := true }
      | "instances" => cfg := { cfg with includeInstances := true }
      | "opaques"   => cfg := { cfg with includeOpaques := true }
      | _ => throw s!"Invalid --include value '{tok}': expected defs, instances, or opaques"
    return cfg
  | "--no-exclude" => do
    let mut cfg := cfg
    for raw in val.splitOn "," do
      let tok := trimStr raw
      if tok.isEmpty then continue
      match tok with
      | "literals"   => cfg := { cfg with excludeLiterals := false }
      | "syntax"     => cfg := { cfg with excludeSyntaxDefs := false }
      | "deprecated" => cfg := { cfg with excludeDeprecated := false }
      | _ => throw s!"Invalid --no-exclude value '{tok}': expected literals, syntax, or deprecated"
    return cfg
  | "--module" =>
    let pats := (val.splitOn ",").map trimStr |>.filter (!·.isEmpty) |>.toArray
    .ok { cfg with modulePatterns := cfg.modulePatterns ++ pats }
  | "--exclude-module" =>
    let pats := (val.splitOn ",").map trimStr |>.filter (!·.isEmpty) |>.toArray
    .ok { cfg with excludePatterns := cfg.excludePatterns ++ pats }
  | "--test-module" =>
    let pats := (val.splitOn ",").map trimStr |>.filter (!·.isEmpty) |>.toArray
    .ok { cfg with testPatterns := cfg.testPatterns ++ pats }
  | "--project" =>
    if val.isEmpty then .error "Invalid --project value: path cannot be empty"
    else .ok { cfg with projectDir := val }
  | _ => .error s!"Unknown flag '{flag}'"

/-- Parse command-line arguments into a `CliAction`. -/
def parseArgs (args : List String) : Except String CliAction :=
  go args {}
where
  go : List String → Config → Except String CliAction
    | [], cfg => .ok (.run cfg)
    | "-h" :: _, _ | "--help" :: _, _ => .ok .showHelp
    | "-v" :: _, _ | "--version" :: _, _ => .ok .showVersion
    | "--strict" :: rest, cfg => go rest { cfg with strict := true }
    | "--public-only" :: rest, cfg => go rest { cfg with publicOnly := true }
    | arg :: rest, cfg =>
      if let some (flag, val) := splitEqArg arg then
        match applyFlagValue cfg flag val with
        | .ok cfg' => go rest cfg'
        | .error e => .error e
      else if arg == "--format" || arg == "--min-coverage" || arg == "--min-def-coverage" ||
              arg == "--include" || arg == "--no-exclude" || arg == "--module" || arg == "--exclude-module" || arg == "--test-module" ||
              arg == "--project" then
        match rest with
        | val :: rest' =>
          match applyFlagValue cfg arg val with
          | .ok cfg' => go rest' cfg'
          | .error e => .error e
        | [] => .error s!"Missing value for flag '{arg}'"
      else
        .error s!"Unknown argument '{arg}'. Use --help for usage."

unsafe def runCli (args : List String) : IO UInt32 := do
  match parseArgs args with
  | .error msg =>
    IO.eprintln s!"Error: {msg}"
    return 2
  | .ok .showHelp =>
    IO.println helpText
    return 0
  | .ok .showVersion =>
    IO.println versionStr
    return 0
  | .ok (.run config) =>
    if let some code ← Toolchain.dispatchIfNeeded config.projectDir args then
      return code
    let result ← Analysis.analyzeProject config
    for pat in result.unmatchedTestPatterns do
      IO.eprintln s!"Warning: --test-module pattern '{pat}' matched no project module"
    let summary := Report.computeSummary result
    Report.printReport config result summary
    let mut failed := false
    if let some threshold := config.minCoverage then
      if summary.totalDeclarations == 0 && threshold > 0.0 then
        if config.format == .terminal then
          IO.eprintln s!"No analyzed declarations found (0 declarations); cannot meet --min-coverage {Report.formatPercent threshold}"
        failed := true
      else if summary.coverage < threshold then
        if config.format == .terminal then
          IO.eprintln s!"Proof coverage {Report.formatPercent summary.coverage} is below threshold {Report.formatPercent threshold}"
        failed := true
    if let some defThreshold := config.minDefCoverage then
      if result.defCovTotal == 0 && defThreshold > 0.0 then
        if config.format == .terminal then
          IO.eprintln s!"No pure definitions found (0 pure definitions); cannot meet --min-def-coverage {Report.formatPercent defThreshold}"
        failed := true
      else if result.defCoverage < defThreshold then
        if config.format == .terminal then
          IO.eprintln s!"Definition coverage {Report.formatPercent result.defCoverage} is below threshold {Report.formatPercent defThreshold}"
        failed := true
    return if failed then 1 else 0

end LeanCoverage
