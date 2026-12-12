import LeanCoverage.Analysis

/-!
# Lemmas for `LiteralSpec`

Facts about application spines `c a₁ … aₙ` built with `mkAppN`, used to
prove the requirements in `LeanCoverageTest/LiteralSpec.lean`.
-/

namespace LeanCoverageTest.LiteralSpec

open Lean LeanCoverage.Analysis

/-- Induction on a list from its last element, matching how `mkAppN` adds
    arguments. -/
theorem snocInduction {α : Type} {motive : List α → Prop} (nil : motive [])
    (snoc : ∀ l a, motive l → motive (l ++ [a])) (l : List α) : motive l := by
  rw [← List.reverse_reverse l]
  induction l.reverse with
  | nil => exact nil
  | cons a t ih => rw [List.reverse_cons]; exact snoc _ _ ih

/-- The application spine `c a₁ … aₙ` of a constant, over a list. -/
abbrev spine (c : Name) (us : List Level) (l : List Expr) : Expr :=
  l.foldl mkApp (.const c us)

theorem mkAppN_const (c : Name) (us : List Level) (args : Array Expr) :
    mkAppN (.const c us) args = spine c us args.toList := by
  simp [mkAppN, spine]

theorem spine_concat (c : Name) (us : List Level) (l : List Expr) (a : Expr) :
    spine c us (l ++ [a]) = .app (spine c us l) a := by
  simp [spine, List.foldl_append, mkApp]

theorem spine_getAppFn (c : Name) (us : List Level) (l : List Expr) :
    (spine c us l).getAppFn = .const c us := by
  induction l using snocInduction with
  | nil => rfl
  | snoc l a ih => rw [spine_concat]; simpa [Expr.getAppFn] using ih

theorem spine_appArity (c : Name) (us : List Level) (l : List Expr) :
    appArity (spine c us l) = l.length := by
  induction l using snocInduction with
  | nil => rfl
  | snoc l a ih => rw [spine_concat]; simp [appArity, ih]

theorem spine_isAppOfArity (c : Name) (us : List Level) (l : List Expr) (n : Name) (k : Nat) :
    (spine c us l).isAppOfArity n k = (c == n && l.length == k) := by
  induction l using snocInduction generalizing k with
  | nil => cases k <;> simp [Expr.isAppOfArity]
  | snoc l a ih => rw [spine_concat]; cases k <;> simp [Expr.isAppOfArity, ih]

theorem spine_consumeMData (c : Name) (us : List Level) (l : List Expr) :
    (spine c us l).consumeMData = spine c us l := by
  rcases List.eq_nil_or_concat l with rfl | ⟨l', a, rfl⟩
  · rfl
  · simp only [List.concat_eq_append, spine_concat, Expr.consumeMData]

theorem not_mem_literalSyntaxHeads {c : Name} (hc : c ∉ literalSyntaxHeads) :
    c ≠ ``OfNat.ofNat ∧ c ≠ ``Char.ofNat ∧ c ≠ ``OfScientific.ofScientific ∧
      c ≠ ``Neg.neg ∧ c ≠ ``List.toArray := by
  simpa [literalSyntaxHeads] using hc

/-- Outside the literal syntax heads, `literalCtorShape?` is the table itself. -/
theorem literalCtorShape?_eq (s : Name → Option (Nat × Nat)) {c : Name}
    (hc : c ∉ literalSyntaxHeads) : literalCtorShape? s c = s c := by
  simp only [literalCtorShape?]; simp [hc]

/-- A spine headed by anything but a literal syntax head is not a scalar. -/
theorem spine_isScalarLiteral (c : Name) (us : List Level) (l : List Expr)
    (hc : c ∉ literalSyntaxHeads) : isScalarLiteral (spine c us l) = false := by
  obtain ⟨h1, h2, h3, h4, -⟩ := not_mem_literalSyntaxHeads hc
  have hu : isUnsignedLiteral (spine c us l) = false := by
    unfold isUnsignedLiteral
    rw [spine_consumeMData]
    rcases List.eq_nil_or_concat l with rfl | ⟨l', a, rfl⟩
    · simp [Expr.getAppFn, h1, h2, h3]
    · simp only [List.concat_eq_append, spine_concat]
      simp [Expr.getAppFn, spine_getAppFn, h1, h2, h3]
  simp [isScalarLiteral, hu, spine_consumeMData, spine_getAppFn, h4]

/-- `ctorFieldsLiteral` checks exactly the arguments after the parameters. -/
theorem spine_ctorFieldsLiteral (s : Name → Option (Nat × Nat)) (c : Name) (us : List Level)
    (np : Nat) (l : List Expr) :
    ctorFieldsLiteral s np (spine c us l) = true ↔
      ∀ f ∈ l.drop np, isLiteralValue s f = true := by
  induction l using snocInduction with
  | nil => simp [ctorFieldsLiteral]
  | snoc l a ih =>
    rw [spine_concat]
    simp only [ctorFieldsLiteral, spine_appArity, Bool.and_eq_true, Bool.or_eq_true,
      decide_eq_true_eq, ih, List.drop_append, List.mem_append]
    by_cases h : l.length < np
    · have h1 : l.drop np = [] := List.drop_eq_nil_of_le (by omega)
      simp [h, h1, List.drop_eq_nil_of_le (show [a].length ≤ np - l.length by simp; omega)]
    · have : np - l.length = 0 := by omega
      simp [h, this]
      constructor
      · rintro ⟨ha, hl⟩ f (hf | hf)
        · exact hl f hf
        · exact hf ▸ ha
      · intro hall; exact ⟨hall a (Or.inr rfl), fun f hf => hall f (Or.inl hf)⟩

end LeanCoverageTest.LiteralSpec
