import LeanCoverage.Filter.Basic

namespace LeanCoverage.Filter

open Lean

/-! ## isExcludedUserName -/

theorem isExcludedUserName_anonymous : isExcludedUserName .anonymous = false := by native_decide

-- User names no longer wrongly excluded
theorem isExcludedUserName_eq_comm :
    isExcludedUserName (.str .anonymous "eq_comm") = false := by native_decide
theorem isExcludedUserName_match_criteria :
    isExcludedUserName (.str .anonymous "match_criteria") = false := by native_decide

-- Auto-generated still excluded
theorem isExcludedUserName_eq_1 :
    isExcludedUserName (.str .anonymous "eq_1") = true := by native_decide
theorem isExcludedUserName_eq_def :
    isExcludedUserName (.str .anonymous "eq_def") = true := by native_decide
theorem isExcludedUserName_match_1 :
    isExcludedUserName (.str .anonymous "match_1") = true := by native_decide

/-! ## isExcludedName (private-aware) -/

-- User-written private declarations are kept
theorem isExcludedName_private_def :
    isExcludedName (mkPrivateNameCore `M.N `foo) = false := by native_decide
theorem isExcludedName_private_nested :
    isExcludedName (mkPrivateNameCore `M `Foo.bar_spec) = false := by native_decide

-- Compiler-generated names under a private prefix are still excluded
theorem isExcludedName_private_match :
    isExcludedName (mkPrivateNameCore `M `foo.match_1) = true := by native_decide
theorem isExcludedName_private_eq_1 :
    isExcludedName (mkPrivateNameCore `M `foo.eq_1) = true := by native_decide
theorem isExcludedName_private_proof :
    isExcludedName (mkPrivateNameCore `M `foo._proof_1) = true := by native_decide
theorem isExcludedName_private_splitter :
    isExcludedName (mkPrivateNameCore `M `Foo.bar.match_1.splitter) = true := by native_decide
theorem isExcludedUserName_splitter :
    isExcludedUserName `Foo.bar.match_1.splitter = true := by native_decide
theorem isExcludedUserName_eq_comm_child :
    isExcludedUserName `Foo.eq_comm.symm = false := by native_decide
theorem isExcludedName_private_prefix_only :
    isExcludedName (mkPrivateNameCore `M .anonymous) = true := by native_decide

/-! ## matchesGlob -/

theorem matchesGlob_prefix_concrete :
    matchesGlob "Foo.*" "Foo.Bar.Baz" = true := by native_decide

theorem matchesGlob_suffix_concrete :
    matchesGlob "*.Baz" "Foo.Bar.Baz" = true := by native_decide

/-! ## isTestModule -/

theorem isTestModule_match :
    isTestModule { testPatterns := #["MyLibTest.*"] } `MyLibTest.Proofs = true := by native_decide
theorem isTestModule_root_match :
    isTestModule { testPatterns := #["MyLibTest.*"] } `MyLibTest = true := by native_decide
theorem isTestModule_noMatch :
    isTestModule { testPatterns := #["MyLibTest.*"] } `MyLib.Core = false := by native_decide

/-! ## shouldIncludeModule -/

theorem shouldIncludeModule_excludeAll_concrete :
    shouldIncludeModule { excludePatterns := #["*"] } (`Foo) = false := by native_decide

/-! ## matchesAnyPattern -/

theorem matchesAnyPattern_match_concrete :
    matchesAnyPattern #["Foo.*", "Bar.*"] `Foo.Baz = true := by native_decide

theorem matchesAnyPattern_noMatch_concrete :
    matchesAnyPattern #["Foo.*"] `Bar.Baz = false := by native_decide

end LeanCoverage.Filter
