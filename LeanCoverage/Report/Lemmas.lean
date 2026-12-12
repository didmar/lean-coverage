import LeanCoverage.Report.Basic

namespace LeanCoverage.Report

open LeanCoverage

/-! ## formatPercent -/

theorem formatPercent_zero : formatPercent 0.0 = "0.0%" := by native_decide

theorem formatPercent_one : formatPercent 1.0 = "100.0%" := by native_decide

theorem formatPercent_half : formatPercent 0.5 = "50.0%" := by native_decide

/-! ## formatDefCell -/

theorem formatDefCell_io_concrete :
    formatDefCell 1 2 1 4 true "-" = "50.0% (25.0%)" := by native_decide

/-! ## moduleLabel & isEmptyModule -/

theorem moduleLabel_test :
    moduleLabel { moduleName := `A.B, declarations := #[], isTest := true } = "A.B (test)" := by
  native_decide

theorem moduleLabel_plain :
    moduleLabel { moduleName := `A.B, declarations := #[] } = "A.B" := by native_decide

/-- A re-export module (no theorems, no definitions) is hidden from the table. -/
theorem isEmptyModule_reexport :
    isEmptyModule { moduleName := `A, declarations := #[] } = true := by rfl

/-- A module with only definitions is shown. -/
theorem isEmptyModule_defsOnly :
    isEmptyModule { moduleName := `A.Defs, declarations := #[], allDefTotal := 3 } = false := by rfl

end LeanCoverage.Report
