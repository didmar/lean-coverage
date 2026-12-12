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

end LeanCoverage.Report
