import LeanCoverage.Util.Defs

namespace LeanCoverage

/-! ## trimStr -/

theorem trimStr_both_sides : trimStr "  leanprover/lean4:v4.36.0\n" = "leanprover/lean4:v4.36.0" := by
  native_decide
theorem trimStr_inner_space_kept : trimStr " a b " = "a b" := by native_decide
theorem trimStr_blank : trimStr " \t\n" = "" := by native_decide

/-! ## parseFloat? -/

theorem parseFloat_leading_zero_frac : (parseFloat? "0.05" == some 0.05) = true := by native_decide
theorem parseFloat_frac : (parseFloat? "0.85" == some 0.85) = true := by native_decide
theorem parseFloat_whole : (parseFloat? "1" == some 1.0) = true := by native_decide
theorem parseFloat_trailing_dot : (parseFloat? "1.").isNone = true := by native_decide
theorem parseFloat_leading_dot : (parseFloat? ".5").isNone = true := by native_decide
theorem parseFloat_empty : (parseFloat? "").isNone = true := by native_decide
theorem parseFloat_two_dots : (parseFloat? "1.2.3").isNone = true := by native_decide
theorem parseFloat_negative : (parseFloat? "-0.1").isNone = true := by native_decide
theorem parseFloat_percent : (parseFloat? "80%").isNone = true := by native_decide
theorem parseFloat_exponent : (parseFloat? "1e-1").isNone = true := by native_decide

end LeanCoverage
