import LeanCoverage.Util.Defs

namespace LeanCoverage

/-! ## trimStr -/

theorem trimStr_both_sides : trimStr "  leanprover/lean4:v4.36.0\n" = "leanprover/lean4:v4.36.0" := by
  native_decide
theorem trimStr_inner_space_kept : trimStr " a b " = "a b" := by native_decide
theorem trimStr_blank : trimStr " \t\n" = "" := by native_decide

end LeanCoverage
