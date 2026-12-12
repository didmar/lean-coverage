import LeanCoverage.Report.Defs

namespace LeanCoverage.Report

open LeanCoverage

/-! ## computeSummary -/

theorem computeSummary_empty (p v : String) :
    computeSummary { projectName := p, leanVersion := v, modules := #[] } =
    { totalDeclarations := 0, proven := 0, sorryCount := 0, directSorryCount := 0, trusted := 0, axiomatic := 0 } := by
  rfl

/-! ## formatRatio & formatDefCell -/

theorem formatRatio_zero_total (covered : Nat) (lbl : String) :
    formatRatio covered 0 lbl = lbl := by
  rfl

theorem formatDefCell_noIO (pc pt ac at_ : Nat) (z : String) :
    formatDefCell pc pt ac at_ false z = formatRatio pc pt z := by
  simp [formatDefCell]

theorem formatDefCell_io_empty (pc ac : Nat) (z : String) :
    formatDefCell pc 0 ac 0 true z = z := by
  simp [formatDefCell]

end LeanCoverage.Report
