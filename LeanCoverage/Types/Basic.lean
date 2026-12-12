import LeanCoverage.Types.Defs

namespace LeanCoverage

/-! ## AnalysisResult.defCoverage -/

theorem defCoverage_empty (p v : String) :
    (AnalysisResult.defCoverage { projectName := p, leanVersion := v, modules := #[] }) = 0.0 := by
  rfl

theorem allDefCoverage_empty (p v : String) :
    (AnalysisResult.allDefCoverage { projectName := p, leanVersion := v, modules := #[] }) = 0.0 := by
  rfl

/-! ## Summary.coverage -/

theorem summaryCoverage_empty :
    Summary.coverage { totalDeclarations := 0, proven := 0, sorryCount := 0, directSorryCount := 0, trusted := 0, axiomatic := 0 } = 0.0 := by
  rfl

end LeanCoverage
