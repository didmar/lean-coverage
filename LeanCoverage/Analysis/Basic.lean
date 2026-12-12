import LeanCoverage.Analysis.Defs

/-!
# Analysis: basic API

Equations for the classification functions, and facts about application
spines `c a₁ … aₙ` built with `mkAppN`, used to prove the `isLiteralValue`
requirements in `LeanCoverage/Analysis/Lemmas.lean`.
-/

namespace LeanCoverage.Analysis

open Lean

/-! ## determineStatus -/

theorem determineStatus_hasSorry (config : Config) (axiomList : Array Name)
    (h : axiomList.any (· == ``sorryAx) = true) :
    determineStatus config axiomList = .hasSorry := by
  simp [determineStatus, h]

theorem determineStatus_empty (config : Config) :
    determineStatus config #[] = .proven := by
  simp [determineStatus]

theorem determineStatus_allStandard (config : Config) (axiomList : Array Name)
    (hNoSorry : axiomList.any (· == ``sorryAx) = false)
    (hAllStd : (axiomList.filter (!isStandardAxiom ·)).isEmpty = true) :
    determineStatus config axiomList = .proven := by
  simp [determineStatus, hNoSorry, hAllStd]

theorem determineStatus_trusted (config : Config) (axiomList : Array Name)
    (hNoSorry : axiomList.any (· == ``sorryAx) = false)
    (hNonStd : (axiomList.filter (!isStandardAxiom ·)).isEmpty = false)
    (hStrict : config.strict = true)
    (hAllTrust : (axiomList.filter (!isStandardAxiom ·)).all isTrustCompilerAxiom = true) :
    determineStatus config axiomList = .trusted := by
  simp [determineStatus, hNoSorry, hNonStd, hStrict, hAllTrust]

theorem determineStatus_axiomatic (config : Config) (axiomList : Array Name)
    (hNoSorry : axiomList.any (· == ``sorryAx) = false)
    (hNonStd : (axiomList.filter (!isStandardAxiom ·)).isEmpty = false)
    (hStrict : config.strict = true)
    (hNotAllTrust : (axiomList.filter (!isStandardAxiom ·)).all isTrustCompilerAxiom = false) :
    determineStatus config axiomList = .axiomatic := by
  simp [determineStatus, hNoSorry, hNonStd, hStrict, hNotAllTrust]

/-! ## shouldAnalyze -/

theorem shouldAnalyze_thm (config : Config) : shouldAnalyze config .thm = true := by rfl
theorem shouldAnalyze_ax (config : Config) : shouldAnalyze config .ax = true := by rfl
theorem shouldAnalyze_defn (config : Config) :
    shouldAnalyze config .defn = config.includeDefs := by rfl
theorem shouldAnalyze_inst (config : Config) :
    shouldAnalyze config .inst = config.includeInstances := by rfl
theorem shouldAnalyze_opaq (config : Config) :
    shouldAnalyze config .opaq = config.includeOpaques := by rfl
theorem shouldAnalyze_struct (config : Config) : shouldAnalyze config .struct = false := by rfl
theorem shouldAnalyze_cls (config : Config) : shouldAnalyze config .cls = false := by rfl
theorem shouldAnalyze_ind (config : Config) : shouldAnalyze config .ind = false := by rfl
theorem shouldAnalyze_ctor (config : Config) : shouldAnalyze config .ctor = false := by rfl
theorem shouldAnalyze_recr (config : Config) : shouldAnalyze config .recr = false := by rfl
theorem shouldAnalyze_quot (config : Config) : shouldAnalyze config .quot = false := by rfl

/-! ## classifyDecl -/

theorem classifyDecl_thm (env : Environment) (v : TheoremVal) :
    classifyDecl env (.thmInfo v) = .thm := by rfl

theorem classifyDecl_axiom (env : Environment) (v : AxiomVal) :
    classifyDecl env (.axiomInfo v) = .ax := by rfl

theorem classifyDecl_opaque (env : Environment) (v : OpaqueVal) :
    classifyDecl env (.opaqueInfo v) = .opaq := by rfl

theorem classifyDecl_ctor (env : Environment) (v : ConstructorVal) :
    classifyDecl env (.ctorInfo v) = .ctor := by rfl

theorem classifyDecl_rec (env : Environment) (v : RecursorVal) :
    classifyDecl env (.recInfo v) = .recr := by rfl

theorem classifyDecl_quot (env : Environment) (v : QuotVal) :
    classifyDecl env (.quotInfo v) = .quot := by rfl

theorem classifyDecl_defn_inst (env : Environment) (v : DefinitionVal)
    (h : Lean.Meta.isInstanceCore env v.name = true) :
    classifyDecl env (.defnInfo v) = .inst := by
  simp [classifyDecl, ConstantInfo.name, ConstantInfo.toConstantVal, h]

theorem classifyDecl_defn_nonInst (env : Environment) (v : DefinitionVal)
    (h : Lean.Meta.isInstanceCore env v.name = false) :
    classifyDecl env (.defnInfo v) = .defn := by
  simp [classifyDecl, ConstantInfo.name, ConstantInfo.toConstantVal, h]

/-! ## isHiddenPrivate -/

theorem isHiddenPrivate_default (config : Config) (env : Environment) (name : Name)
    (h : config.publicOnly = false) :
    isHiddenPrivate config env name = false := by
  simp [isHiddenPrivate, h]

theorem isHiddenPrivate_public (config : Config) (env : Environment) (name : Name)
    (h : isPrivateName name = false) :
    isHiddenPrivate config env name = false := by
  simp [isHiddenPrivate, h]

/-! ## isIOTypeInEnv -/

theorem isIOTypeInEnv_zero_fuel (env : Environment) (e : Expr) :
    isIOTypeInEnv env e 0 = false := by
  rfl

theorem isIOTypeInEnv_io (env : Environment) (fuel : Nat) :
    isIOTypeInEnv env (.app (.const `IO []) (.const `Unit [])) (fuel + 1) = true := by
  rfl

/-! ## ctorShapeOf -/

/-- In the tool, the constructor table reads constructors' parameter and
    field counts from the environment, and nothing else. -/
theorem ctorShapeOf_spec (env : Environment) (n : Name) :
    ctorShapeOf env n = match env.find? n with
      | some (.ctorInfo ci) => some (ci.numParams, ci.numFields)
      | _ => none := rfl

/-! ## Application spines -/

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

/-- `List.drop` over an append. Core names this `drop_append_eq_append_drop`
    in Lean 4.20 and `drop_append` in later versions (where `drop_append` used
    to mean something else), so it is proved here to build on both. -/
private theorem drop_append' {α : Type} (l₁ l₂ : List α) (i : Nat) :
    (l₁ ++ l₂).drop i = l₁.drop i ++ l₂.drop (i - l₁.length) := by
  induction l₁ generalizing i with
  | nil => simp
  | cons x l ih => cases i <;> simp [ih, Nat.add_sub_add_right]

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
      decide_eq_true_eq, ih, drop_append', List.mem_append]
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

end LeanCoverage.Analysis
