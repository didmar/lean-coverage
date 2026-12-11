import Lean.PrivateName

namespace LeanCoverage

inductive OutputFormat where
  | terminal
  | json
  | oneline
  deriving BEq, Repr

inductive DeclKind where
  | thm
  | ax
  | defn
  | opaq
  | inst
  | struct
  | cls
  | ind
  | ctor
  | recr
  | quot
  deriving BEq, Repr

namespace DeclKind

def label : DeclKind → String
  | .thm    => "theorem"
  | .ax     => "axiom"
  | .defn   => "definition"
  | .opaq   => "opaque"
  | .inst   => "instance"
  | .struct => "structure"
  | .cls    => "class"
  | .ind    => "inductive"
  | .ctor   => "constructor"
  | .recr   => "recursor"
  | .quot   => "quotient"

instance : ToString DeclKind := ⟨DeclKind.label⟩

end DeclKind

inductive VerificationStatus where
  | proven
  | hasSorry
  | trusted
  | axiomatic
  deriving BEq, Repr

namespace VerificationStatus

def label : VerificationStatus → String
  | .proven    => "proven"
  | .hasSorry  => "sorry"
  | .trusted   => "trusted"
  | .axiomatic => "axiomatic"

instance : ToString VerificationStatus := ⟨VerificationStatus.label⟩

end VerificationStatus

/-- User-facing rendering of a declaration name: private names
    (`_private.<Module>.0.foo`) are shown as `foo (private)`. -/
def displayName (name : Lean.Name) : String :=
  match Lean.privateToUserName? name with
  | some userName => s!"{userName} (private)"
  | none          => toString name

structure DeclInfo where
  name        : Lean.Name
  moduleName  : Lean.Name
  kind        : DeclKind
  status      : VerificationStatus
  axioms      : Array Lean.Name
  directSorry : Bool := false
  deriving Repr

structure ModuleResult where
  moduleName    : Lean.Name
  declarations  : Array DeclInfo
  defTotal      : Nat := 0
  defCovered    : Nat := 0
  allDefTotal   : Nat := 0
  allDefCovered : Nat := 0
  /-- Matched `--test-module`: theorems are reported and count as evidence,
      definitions are not part of definition coverage. -/
  isTest        : Bool := false
  deriving Repr

structure DefCoverageInfo where
  name       : Lean.Name
  moduleName : Lean.Name
  deriving Repr

structure AnalysisResult where
  projectName      : String
  leanVersion      : String
  modules          : Array ModuleResult
  defCovTotal      : Nat := 0
  defCovCovered    : Nat := 0
  allDefCovTotal   : Nat := 0
  allDefCovCovered : Nat := 0
  uncoveredDefs    : Array DefCoverageInfo := #[]
  uncoveredIODefs  : Array DefCoverageInfo := #[]
  /-- Reported modules classified as test modules (`--test-module`). -/
  testModules      : Array Lean.Name := #[]
  /-- `--test-module` patterns that matched no project module (likely typos). -/
  unmatchedTestPatterns : Array String := #[]
  deriving Repr

namespace AnalysisResult

def defCoverage (r : AnalysisResult) : Float :=
  if r.defCovTotal == 0 then 0.0
  else Float.ofNat r.defCovCovered / Float.ofNat r.defCovTotal

def allDefCoverage (r : AnalysisResult) : Float :=
  if r.allDefCovTotal == 0 then 0.0
  else Float.ofNat r.allDefCovCovered / Float.ofNat r.allDefCovTotal

end AnalysisResult

structure Summary where
  totalDeclarations : Nat
  proven            : Nat
  sorryCount        : Nat
  directSorryCount  : Nat := 0
  trusted           : Nat
  axiomatic         : Nat
  deriving Repr

namespace Summary

def coverage (s : Summary) : Float :=
  let total := s.proven + s.sorryCount + s.trusted + s.axiomatic
  if total == 0 then 0.0
  else Float.ofNat s.proven / Float.ofNat total

end Summary

structure Config where
  format           : OutputFormat := .terminal
  minCoverage      : Option Float := none
  minDefCoverage   : Option Float := none
  includeDefs      : Bool := false
  includeInstances : Bool := false
  includeOpaques   : Bool := false
  publicOnly       : Bool := false
  /-- Leave literal-valued constants (`def version := "1.0"`) out of def coverage. -/
  excludeLiterals   : Bool := true
  /-- Leave syntax-generated parser defs (`syntax`, `notation`, …) out of def coverage. -/
  excludeSyntaxDefs : Bool := true
  /-- Leave `@[deprecated]` defs out of def coverage. -/
  excludeDeprecated : Bool := true
  strict           : Bool := false
  modulePatterns   : Array String := #[]
  excludePatterns  : Array String := #[]
  /-- Modules holding tests/specifications: their theorems count, their
      definitions are not code under verification. -/
  testPatterns     : Array String := #[]
  projectDir       : System.FilePath := "."
  deriving Repr

end LeanCoverage
