import LeanCoverage.Filter.Defs

namespace LeanCoverage.Filter

open Lean

/-! ## isExcludedUserName -/

theorem isExcludedUserName_num (parent : Name) (n : Nat) :
    isExcludedUserName (.num parent n) = true := by
  simp [isExcludedUserName, Name.isInternalDetail]

theorem isExcludedUserName_underscore (s : String) (h : s.startsWith "_" = true) :
    isExcludedUserName (.str .anonymous s) = true := by
  simp [isExcludedUserName, Name.isInternalDetail, Name.isInternalOrNum, h]

/-! ## isExcludedName (private-aware) -/

theorem isExcludedName_of_not_private (name : Name) (h : privateToUserName? name = none) :
    isExcludedName name = isExcludedUserName name := by
  simp [isExcludedName, h]

/-! ## isExcludedDecl -/

theorem isExcludedDecl_of_isExcludedName (env : Environment) (name : Name)
    (h : isExcludedName name = true) :
    isExcludedDecl env name = true := by
  simp [isExcludedDecl, h]

theorem isExcludedDecl_of_isAuxRecursor (env : Environment) (name : Name)
    (h : isAuxRecursor env name = true) :
    isExcludedDecl env name = true := by
  simp [isExcludedDecl, h]

/-! ## matchesGlob -/

theorem matchesGlob_star (name : String) : matchesGlob "*" name = true := by
  simp [matchesGlob]

/-! ## isTestModule -/

theorem isTestModule_default (name : Name) : isTestModule {} name = false := by
  simp [isTestModule]

/-! ## shouldIncludeModule -/

theorem shouldIncludeModule_default (name : Name) :
    shouldIncludeModule {} name = true := by
  simp [shouldIncludeModule]

/-! ## matchesAnyPattern -/

theorem matchesAnyPattern_empty (name : Name) :
    matchesAnyPattern #[] name = true := by
  simp [matchesAnyPattern]

end LeanCoverage.Filter
