import LeanCoverage.Analysis.Basic

/-!
# Analysis: lemmas

Examples for the classification functions, and the specification of
`isLiteralValue`.

## isLiteralValue

Written sorry-driven: these theorems stated what `isLiteralValue` must do
before it handled constructor applications, as `sorry`, and were proven once
the implementation landed. Supporting lemmas are in `Analysis/Basic.lean`.

The rule: a def whose value computes nothing is excluded. Its body is a
literal-valued term, meaning either a scalar literal (as before) or a full
constructor application whose fields are all literal-valued. That covers
config records, wrappers, enums, `some 3`, pairs, and lists and arrays of
literals alike.

`isLiteralValue` takes the constructor table as a function
`name ↦ (numParams, numFields)`, so the requirements below quantify over any
table; in the tool it is `ctorShapeOf env`.

The requirements are the spec. The examples at the end elaborate real
declarations with the project's toolchain and check them against the real
environment, so a Lean version that changes how literals elaborate breaks
the build here.
-/

namespace LeanCoverage.Analysis

open Lean

/-! ## isStandardAxiom -/

theorem isStandardAxiom_propext : isStandardAxiom ``propext = true := by decide

theorem isStandardAxiom_choice : isStandardAxiom ``Classical.choice = true := by decide

theorem isStandardAxiom_quotSound : isStandardAxiom ``Quot.sound = true := by decide

theorem isStandardAxiom_sorryAx_false : isStandardAxiom ``sorryAx = false := by decide

/-! ## isTrustCompilerAxiom -/

theorem isTrustCompilerAxiom_trustCompiler : isTrustCompilerAxiom `Lean.trustCompiler = true := by decide

theorem isTrustCompilerAxiom_ofReduceBool : isTrustCompilerAxiom `Lean.ofReduceBool = true := by decide

theorem isTrustCompilerAxiom_ofReduceNat : isTrustCompilerAxiom `Lean.ofReduceNat = true := by decide

theorem isTrustCompilerAxiom_nativeDecide : isTrustCompilerAxiom `foo._native.native_decide.ax_1_1 = true := by decide

theorem isTrustCompilerAxiom_propext_false : isTrustCompilerAxiom ``propext = false := by decide

/-! ## isIOType, isTypeLevelType -/

theorem isIOType_io :
    isIOType (.app (.const `IO []) (.const `Unit [])) = true := by decide

theorem isIOType_forall_io :
    isIOType (.forallE `x (.const `Nat []) (.app (.const `IO []) (.const `Unit [])) .default) = true := by decide

theorem isIOType_baseIO :
    isIOType (.app (.const `BaseIO []) (.const `Nat [])) = true := by decide

theorem isIOType_readerT_io :
    isIOType (.app (.app (.app (.const `ReaderT []) (.const `Nat [])) (.const `IO [])) (.const `Unit [])) = true := by decide

theorem isIOType_stateT_id_false :
    isIOType (.app (.app (.app (.const `StateT []) (.const `Nat [])) (.const `Id [])) (.const `Bool [])) = false := by decide

theorem isIOType_nat_false :
    isIOType (.const `Nat []) = false := by decide

theorem isTypeLevelType_type :
    isTypeLevelType (.sort (.succ .zero)) = true := by decide

theorem isTypeLevelType_arrow_type :
    isTypeLevelType (.forallE `α (.sort (.succ .zero)) (.sort (.succ .zero)) .default) = true := by decide

theorem isTypeLevelType_prop_false :
    isTypeLevelType (.sort .zero) = false := by decide

theorem isTypeLevelType_nat_false :
    isTypeLevelType (.const `Nat []) = false := by decide

/-! ## isSyntaxDefType -/

theorem isSyntaxDefType_parserDescr :
    isSyntaxDefType (.const `Lean.ParserDescr []) = true := by native_decide
theorem isSyntaxDefType_trailing :
    isSyntaxDefType (.const `Lean.TrailingParserDescr []) = true := by native_decide
theorem isSyntaxDefType_category :
    isSyntaxDefType (.const `Lean.Parser.Category []) = true := by native_decide
theorem isSyntaxDefType_nat : isSyntaxDefType (.const `Nat []) = false := by native_decide
theorem isSyntaxDefType_fn_returning_parser :
    isSyntaxDefType (.forallE `n (.const `Nat []) (.const `Lean.ParserDescr []) .default) = false := by
  native_decide

/-! ## isLiteralValue: scalar examples

Shapes below are exactly what Lean elaborates for each source form. -/

/-- No constructors known: only the scalar rule applies. -/
private def noCtors : Name → Option (Nat × Nat) := fun _ => none
private def natLit (n : Nat) : Expr := .lit (.natVal n)
private def ofNatE (ty : Name) (n : Nat) : Expr :=
  mkApp3 (.const ``OfNat.ofNat [.zero]) (.const ty []) (natLit n) (mkApp (.const `inst []) (natLit n))

-- Excluded: `"0.2.0"`, `3`, `-3`, `'a'`, `0.5`, `-0.5`. Constructor trees (`false`,
-- structures, lists) are covered by the requirements and examples below.
theorem isLiteralValue_string : isLiteralValue noCtors (.lit (.strVal "0.2.0")) = true := by native_decide
theorem isLiteralValue_nat : isLiteralValue noCtors (ofNatE `Nat 3) = true := by native_decide
theorem isLiteralValue_negInt :
    isLiteralValue noCtors (mkApp3 (.const ``Neg.neg [.zero]) (.const `Int []) (.const `inst [])
      (ofNatE `Int 3)) = true := by native_decide
theorem isLiteralValue_char :
    isLiteralValue noCtors (mkApp (.const ``Char.ofNat []) (natLit 97)) = true := by native_decide
theorem isLiteralValue_float :
    isLiteralValue noCtors (mkApp5 (.const ``OfScientific.ofScientific [.zero]) (.const `Float [])
      (.const `inst []) (natLit 5) (.const ``Bool.true []) (natLit 1)) = true := by native_decide
theorem isLiteralValue_mdata_ofNat :
    isLiteralValue noCtors (.mdata {} (ofNatE `Nat 3)) = true := by native_decide

-- Kept: `"a" ++ "b"`, `#[1]`, `fun n => n`, `Cfg.mk 1`, a reference to another constant
theorem isLiteralValue_append :
    isLiteralValue noCtors (mkApp6 (.const ``HAppend.hAppend [.zero, .zero, .zero]) (.const `String [])
      (.const `String []) (.const `String []) (.const `inst [])
      (.lit (.strVal "a")) (.lit (.strVal "b"))) = false := by native_decide
theorem isLiteralValue_array :
    isLiteralValue noCtors (mkApp2 (.const ``List.toArray [.zero]) (.const `Nat [])
      (mkApp3 (.const ``List.cons [.zero]) (.const `Nat []) (ofNatE `Nat 1)
        (mkApp (.const ``List.nil [.zero]) (.const `Nat [])))) = false := by native_decide
theorem isLiteralValue_lambda :
    isLiteralValue noCtors (.lam `n (.const `Nat []) (.bvar 0) .default) = false := by native_decide
theorem isLiteralValue_structure :
    isLiteralValue noCtors (mkApp (.const `Cfg.mk []) (ofNatE `Nat 1)) = false := by native_decide
theorem isLiteralValue_constRef : isLiteralValue noCtors (.const `otherConst []) = false := by native_decide
theorem isLiteralValue_ofNat_nonLiteral :
    isLiteralValue noCtors (mkApp3 (.const ``OfNat.ofNat [.zero]) (.const `Nat []) (.bvar 0)
      (.const `inst [])) = false := by native_decide

/-! ## isLiteralValue: requirements

`isLiteralValue s e = true` means the def whose body is `e` is excluded from
definition coverage (unless `--no-exclude literals`). `false` means it stays in
the denominator, reported as uncovered until a proven theorem mentions it. -/

/- `literalSyntaxHeads` (defined with `isLiteralValue`) lists the functions
   Lean's elaborator inserts for literal syntax: `OfNat.ofNat`, `Char.ofNat`,
   `OfScientific.ofScientific`, `Neg.neg` and `List.toArray`. -/

/-- Scalar literals (`"0.2.0"`, `3`, `-3`, `'a'`, `1.5`) are excluded, as before. -/
theorem isLiteralValue_scalar (s : Name → Option (Nat × Nat)) (e : Expr)
    (h : isUnsignedLiteral e = true) :
    isLiteralValue s e = true := by
  induction e with
  | mdata d e ih =>
    simp only [isLiteralValue]
    exact ih (by simpa [isUnsignedLiteral, Expr.consumeMData] using h)
  | const c us =>
    have hargs : (Expr.const c us).getAppArgs = #[] := rfl
    simp [isUnsignedLiteral, Expr.consumeMData, Expr.getAppFn, hargs] at h
  | app | lit | bvar | fvar | mvar | sort | lam | forallE | letE | proj =>
    simp [isLiteralValue, isScalarLiteral, h]

/-- A constructor application is excluded exactly when it is a full
    application (type parameters, then every field) and every field is
    itself literal-valued. Type parameters are not checked. Nullary
    constructors (`Color.red`, `false`, `none`, `[]`) are excluded. -/
theorem isLiteralValue_ctor_iff (s : Name → Option (Nat × Nat)) (c : Name) (us : List Level)
    (args : Array Expr) (np nf : Nat) (hs : s c = some (np, nf))
    (hc : c ∉ literalSyntaxHeads) :
    isLiteralValue s (mkAppN (.const c us) args) = true ↔
      args.size = np + nf ∧ ∀ f ∈ args.toList.drop np, isLiteralValue s f = true := by
  have hshape : literalCtorShape? s c = some (np, nf) := by
    rw [literalCtorShape?_eq s hc, hs]
  have hta : c ≠ ``List.toArray := (not_mem_literalSyntaxHeads hc).2.2.2.2
  rw [mkAppN_const, ← Array.length_toList]
  generalize args.toList = l
  rcases List.eq_nil_or_concat l with rfl | ⟨l', a, rfl⟩
  · simp [spine, isLiteralValue, hshape]; omega
  · rw [← spine_ctorFieldsLiteral s c us np]
    simp only [List.concat_eq_append]
    have hsc := spine_isScalarLiteral c us (l' ++ [a]) hc
    rw [spine_concat] at hsc ⊢
    simp [isLiteralValue, hsc, spine_isAppOfArity, hta, spine_getAppFn, hshape,
      spine_appArity, ctorFieldsLiteral, Bool.and_assoc]

/-- `#[…]` (elaborated as `List.toArray T l`) is excluded exactly when its
    list is. -/
theorem isLiteralValue_toArray (s : Name → Option (Nat × Nat)) (us : List Level)
    (t l : Expr) :
    isLiteralValue s (mkApp2 (.const ``List.toArray us) t l) = isLiteralValue s l := by
  simp [isLiteralValue, isScalarLiteral, isUnsignedLiteral, Expr.consumeMData,
    Expr.getAppFn, Expr.isAppOfArity, literalCtorShape?, literalSyntaxHeads]

/-- A def whose body is headed by any other constant stays in coverage: a
    reference to another definition, or a function call such as `++` or
    `Json.mkObj`. -/
theorem isLiteralValue_nonCtorConst (s : Name → Option (Nat × Nat)) (c : Name)
    (us : List Level) (args : Array Expr) (hs : s c = none) (hc : c ∉ literalSyntaxHeads) :
    isLiteralValue s (mkAppN (.const c us) args) = false := by
  have hshape : literalCtorShape? s c = none := by rw [literalCtorShape?_eq s hc, hs]
  have hta : c ≠ ``List.toArray := (not_mem_literalSyntaxHeads hc).2.2.2.2
  rw [mkAppN_const]
  generalize args.toList = l
  rcases List.eq_nil_or_concat l with rfl | ⟨l', a, rfl⟩
  · simp [spine, isLiteralValue, hshape]
  · have hsc := spine_isScalarLiteral c us (l' ++ [a]) hc
    simp only [List.concat_eq_append]
    rw [spine_concat] at hsc ⊢
    simp [isLiteralValue, hsc, spine_isAppOfArity, hta, spine_getAppFn, hshape]

/-- A function stays in coverage, including one returning a constant
    structure, such as `fun region => { region, model := "m" }`. -/
theorem isLiteralValue_lam (s : Name → Option (Nat × Nat)) (n : Name) (t b : Expr)
    (bi : BinderInfo) :
    isLiteralValue s (.lam n t b bi) = false := by
  simp [isLiteralValue, isScalarLiteral, isUnsignedLiteral, Expr.consumeMData, Expr.getAppFn]

/-- Wrapping a term in a metadata node (`.mdata`: annotations such as source
    info, which do not change the term's meaning) does not change the result. -/
theorem isLiteralValue_mdata (s : Name → Option (Nat × Nat)) (d : MData) (e : Expr) :
    isLiteralValue s (.mdata d e) = isLiteralValue s e := by
  simp [isLiteralValue]

/-! ## isLiteralValue: examples from real declarations

Real declarations, elaborated by the project's toolchain. Each check runs
`isLiteralValue` on the stored value with the real constructor table, at
build time: a failing check is a build error. The fixtures live in their own
namespace so they cannot shadow the tool's own names (such as `Config`). -/

namespace LiteralExamples

/-- Fail the build, listing every mismatch, unless each `(decl, expected)`
    has a value that is literal-valued iff `expected`. -/
private def expectLiterals (cases : List (Name × Bool)) : MetaM Unit := do
  let env ← getEnv
  let mut failures : Array MessageData := #[]
  for (decl, expected) in cases do
    let some v := (env.find? decl).bind (·.value?) | throwError "{decl} has no value"
    let got := isLiteralValue (ctorShapeOf env) v
    unless got == expected do
      failures := failures.push m!"{decl}: expected {expected}, got {got}\n  value: {v}"
  unless failures.isEmpty do
    throwError "isLiteralValue: {failures.size}/{cases.length} examples fail\n{MessageData.joinSep failures.toList "\n"}"

structure Config where
  apiUrl : String
  model : String
  maxOutputTokens : Nat := 1024
  systemPrompt : Option String := none
  extraHeaders : List (String × String) := []

structure Port where
  n : Nat

structure Server where
  port : Port
  name : String

inductive Color where
  | red
  | green

structure Range where
  lo : Nat
  hi : Nat
  h : lo ≤ hi := by decide

-- Private: these are fixtures, not code under verification (`--public-only`
-- leaves them out of lean-coverage's own definition coverage).

-- Excluded: scalars, as before
private def version : String := "0.2.0"
private def negInt : Int := -3
private def char : Char := 'a'
private def float : Float := -1.5e-3
private def flag : Bool := false

-- Excluded: constructor trees of literals
private def defaultConfig : Config :=
  { apiUrl := "https://api.openai.com/v1/chat/completions", model := "gpt-5" }
private def port : Port := ⟨8080⟩
private def server : Server := { port := ⟨8080⟩, name := "x" }
private def color : Color := .red
private def someNat : Option Nat := some 3
private def pair : Nat × String := (1, "a")
private def emptyList : List Nat := []
private def emptyArray : Array Nat := #[]
private def formats : List String := ["json", "text"]
private def table : Array Nat := #[1, 2, 3]
private def headers : List (String × String) := [("x-test", "1")]

-- Kept: references, computations, functions, proof fields
private def alias : String := version
private def withBase : Config := { defaultConfig with model := "x" }
private def appended : String := "a" ++ "b"
private def sum : Nat := 3 + 4
private def interpolated : String := s!"v{sum}"
private def computedList : List Nat := [1 + 1]
private def mkPort (n : Nat) : Port := ⟨n⟩
private def withPort : Nat → Server := fun n => { port := ⟨n⟩, name := "x" }
private def range : Range := { lo := 1, hi := 2 }

run_meta expectLiterals <|
  ([``version, ``negInt, ``char, ``float, ``flag,
    ``defaultConfig, ``port, ``server, ``color, ``someNat, ``pair,
    ``emptyList, ``emptyArray, ``formats, ``table, ``headers].map (·, true)) ++
  ([``alias, ``withBase, ``appended, ``sum, ``interpolated, ``computedList,
    ``mkPort, ``withPort, ``range].map (·, false))

end LiteralExamples

end LeanCoverage.Analysis
