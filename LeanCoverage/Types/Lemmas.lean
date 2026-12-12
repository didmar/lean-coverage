import LeanCoverage.Types.Basic

namespace LeanCoverage

open Lean

/-! ## DeclKind.label -/

theorem label_nonempty (k : DeclKind) : k.label ≠ "" := by
  cases k <;> simp [DeclKind.label]

/-! ## VerificationStatus.label -/

theorem statusLabel_nonempty (s : VerificationStatus) : s.label ≠ "" := by
  cases s <;> simp [VerificationStatus.label]

/-! ## displayName -/

theorem displayName_public : displayName `Foo.bar = "Foo.bar" := by native_decide
theorem displayName_private :
    displayName (mkPrivateNameCore `M.N `Foo.bar) = "Foo.bar (private)" := by native_decide

end LeanCoverage
