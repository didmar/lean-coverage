import LeanCoverage.Analysis
import LeanCoverage.Filter
import LeanCoverage.Report
import LeanCoverage.Toolchain
import LeanCoverage.Cli

namespace LeanCoverageTest.Proofs

open LeanCoverage LeanCoverage.Analysis LeanCoverage.Filter LeanCoverage.Report LeanCoverage.Toolchain
open Lean

/-! ## Analysis.isStandardAxiom -/

theorem isStandardAxiom_propext : isStandardAxiom ``propext = true := by decide

theorem isStandardAxiom_choice : isStandardAxiom ``Classical.choice = true := by decide

theorem isStandardAxiom_quotSound : isStandardAxiom ``Quot.sound = true := by decide

theorem isStandardAxiom_sorryAx_false : isStandardAxiom ``sorryAx = false := by decide

/-! ## Analysis.isTrustCompilerAxiom -/

theorem isTrustCompilerAxiom_trustCompiler : isTrustCompilerAxiom `Lean.trustCompiler = true := by decide

theorem isTrustCompilerAxiom_ofReduceBool : isTrustCompilerAxiom `Lean.ofReduceBool = true := by decide

theorem isTrustCompilerAxiom_ofReduceNat : isTrustCompilerAxiom `Lean.ofReduceNat = true := by decide

theorem isTrustCompilerAxiom_nativeDecide : isTrustCompilerAxiom `foo._native.native_decide.ax_1_1 = true := by decide

theorem isTrustCompilerAxiom_propext_false : isTrustCompilerAxiom ``propext = false := by decide

/-! ## Analysis.determineStatus -/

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

/-! ## Analysis.shouldAnalyze -/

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

/-! ## Analysis.classifyDecl -/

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

/-! ## Filter.isExcludedUserName -/

theorem isExcludedUserName_anonymous : isExcludedUserName .anonymous = false := by native_decide

theorem isExcludedUserName_num (parent : Name) (n : Nat) :
    isExcludedUserName (.num parent n) = true := by
  simp [isExcludedUserName, Name.isInternalDetail]

theorem isExcludedUserName_underscore (s : String) (h : s.startsWith "_" = true) :
    isExcludedUserName (.str .anonymous s) = true := by
  simp [isExcludedUserName, Name.isInternalDetail, Name.isInternalOrNum, h]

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

/-! ## Filter.isExcludedName (private-aware) -/

theorem isExcludedName_of_not_private (name : Name) (h : privateToUserName? name = none) :
    isExcludedName name = isExcludedUserName name := by
  simp [isExcludedName, h]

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

/-! ## displayName -/

theorem displayName_public : displayName `Foo.bar = "Foo.bar" := by native_decide
theorem displayName_private :
    displayName (mkPrivateNameCore `M.N `Foo.bar) = "Foo.bar (private)" := by native_decide

/-! ## Analysis.isHiddenPrivate -/

theorem isHiddenPrivate_default (config : Config) (env : Environment) (name : Name)
    (h : config.publicOnly = false) :
    isHiddenPrivate config env name = false := by
  simp [isHiddenPrivate, h]

theorem isHiddenPrivate_public (config : Config) (env : Environment) (name : Name)
    (h : isPrivateName name = false) :
    isHiddenPrivate config env name = false := by
  simp [isHiddenPrivate, h]

/-! ## Filter.isExcludedDecl -/

theorem isExcludedDecl_of_isExcludedName (env : Environment) (name : Name)
    (h : isExcludedName name = true) :
    isExcludedDecl env name = true := by
  simp [isExcludedDecl, h]

theorem isExcludedDecl_of_isAuxRecursor (env : Environment) (name : Name)
    (h : isAuxRecursor env name = true) :
    isExcludedDecl env name = true := by
  simp [isExcludedDecl, h]

/-! ## Filter.matchesGlob -/

theorem matchesGlob_star (name : String) : matchesGlob "*" name = true := by
  simp [matchesGlob]

theorem matchesGlob_prefix_concrete :
    matchesGlob "Foo.*" "Foo.Bar.Baz" = true := by native_decide

theorem matchesGlob_suffix_concrete :
    matchesGlob "*.Baz" "Foo.Bar.Baz" = true := by native_decide

/-! ## Filter.isTestModule -/

theorem isTestModule_default (name : Name) : isTestModule {} name = false := by
  simp [isTestModule]
theorem isTestModule_match :
    isTestModule { testPatterns := #["MyLibTest.*"] } `MyLibTest.Proofs = true := by native_decide
theorem isTestModule_root_match :
    isTestModule { testPatterns := #["MyLibTest.*"] } `MyLibTest = true := by native_decide
theorem isTestModule_noMatch :
    isTestModule { testPatterns := #["MyLibTest.*"] } `MyLib.Core = false := by native_decide

/-! ## Filter.shouldIncludeModule -/

theorem shouldIncludeModule_default (name : Name) :
    shouldIncludeModule {} name = true := by
  simp [shouldIncludeModule]

theorem shouldIncludeModule_excludeAll_concrete :
    shouldIncludeModule { excludePatterns := #["*"] } (`Foo) = false := by native_decide

/-! ## Report.computeSummary & Report.updateSummary -/

theorem computeSummary_empty (p v : String) :
    computeSummary { projectName := p, leanVersion := v, modules := #[] } =
    { totalDeclarations := 0, proven := 0, sorryCount := 0, directSorryCount := 0, trusted := 0, axiomatic := 0 } := by
  rfl

theorem updateSummary_total_invariant (acc : Summary) (decl : DeclInfo)
    (h : acc.totalDeclarations = acc.proven + acc.sorryCount + acc.trusted + acc.axiomatic) :
    let acc' := updateSummary acc decl
    acc'.totalDeclarations = acc'.proven + acc'.sorryCount + acc'.trusted + acc'.axiomatic := by
  cases hst : decl.status <;> simp [updateSummary, hst] <;> omega

theorem updateSummary_directSorry_le (acc : Summary) (decl : DeclInfo)
    (h : acc.directSorryCount ≤ acc.sorryCount) :
    (updateSummary acc decl).directSorryCount ≤ (updateSummary acc decl).sorryCount := by
  cases hst : decl.status <;> cases hdir : decl.directSorry <;> simp [updateSummary, hst, hdir] <;> omega

/-! ## DeclKind.label -/

theorem label_nonempty (k : DeclKind) : k.label ≠ "" := by
  cases k <;> simp [DeclKind.label]

/-! ## AnalysisResult.defCoverage -/

theorem defCoverage_empty (p v : String) :
    (AnalysisResult.defCoverage { projectName := p, leanVersion := v, modules := #[] }) = 0.0 := by
  rfl

theorem allDefCoverage_empty (p v : String) :
    (AnalysisResult.allDefCoverage { projectName := p, leanVersion := v, modules := #[] }) = 0.0 := by
  rfl

/-! ## Analysis.isIOType, isIOTypeInEnv, isTypeLevelType -/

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

theorem isIOTypeInEnv_zero_fuel (env : Environment) (e : Expr) :
    isIOTypeInEnv env e 0 = false := by
  rfl

theorem isIOTypeInEnv_io (env : Environment) (fuel : Nat) :
    isIOTypeInEnv env (.app (.const `IO []) (.const `Unit [])) (fuel + 1) = true := by
  rfl

theorem isTypeLevelType_type :
    isTypeLevelType (.sort (.succ .zero)) = true := by decide

theorem isTypeLevelType_arrow_type :
    isTypeLevelType (.forallE `α (.sort (.succ .zero)) (.sort (.succ .zero)) .default) = true := by decide

theorem isTypeLevelType_prop_false :
    isTypeLevelType (.sort .zero) = false := by decide

theorem isTypeLevelType_nat_false :
    isTypeLevelType (.const `Nat []) = false := by decide

/-! ## Analysis.isLiteralValue

Shapes below are exactly what Lean elaborates for each source form. -/

/-- No constructors known: only the scalar rule applies. -/
private def noCtors : Name → Option (Nat × Nat) := fun _ => none
private def natLit (n : Nat) : Expr := .lit (.natVal n)
private def ofNatE (ty : Name) (n : Nat) : Expr :=
  mkApp3 (.const ``OfNat.ofNat [.zero]) (.const ty []) (natLit n) (mkApp (.const `inst []) (natLit n))

-- Excluded: `"0.2.0"`, `3`, `-3`, `'a'`, `0.5`, `-0.5`. Constructor trees (`false`,
-- structures, lists) are specified in `LiteralSpec.lean`.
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
theorem isLiteralValue_mdata :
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

/-! ## Analysis.isSyntaxDefType -/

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

/-! ## Toolchain.sanitizeToolchain

The runner-cache directory is named after the analyzed project's
`lean-toolchain`, which is untrusted input: the sanitized name must be a
single, non-special path component. -/

theorem sanitizeToolchainChar_ne_slash (c : Char) : sanitizeToolchainChar c ≠ '/' := by
  unfold sanitizeToolchainChar
  split
  · next h =>
    intro hc; subst hc
    revert h; decide
  · decide

theorem sanitizeToolchainChars_no_slash (cs : List Char) :
    '/' ∉ sanitizeToolchainChars cs := by
  dsimp only [sanitizeToolchainChars]
  have hmap : '/' ∉ cs.map sanitizeToolchainChar := by
    simp only [List.mem_map, not_exists, not_and]
    intro x _ hx
    exact sanitizeToolchainChar_ne_slash x hx
  split
  · simp only [List.mem_cons]
    rintro (h | h)
    · exact absurd h (by decide)
    · exact hmap h
  · exact hmap

/-- Never empty, `.`, `..`, or any other all-dots name. -/
theorem sanitizeToolchainChars_not_all_dots (cs : List Char) :
    (sanitizeToolchainChars cs).all (· == '.') = false := by
  dsimp only [sanitizeToolchainChars]
  split
  · simp
  · next h => simpa using h

theorem sanitizeToolchain_safe (tc : String) :
    '/' ∉ (sanitizeToolchain tc).toList ∧
    (sanitizeToolchain tc).toList.all (· == '.') = false := by
  -- The `toList ∘ String.mk` round trip has no common lemma across toolchains:
  -- `simp` proves it up to 4.25; from 4.36 `String.mk` is a deprecated def
  -- equal to `String.ofList`, which `toList_ofList` covers.
  have h : (sanitizeToolchain tc).toList = sanitizeToolchainChars tc.toList := by
    first
      | simp [sanitizeToolchain]; done
      | exact String.toList_ofList
  rw [h]
  exact ⟨sanitizeToolchainChars_no_slash _, sanitizeToolchainChars_not_all_dots _⟩

theorem sanitizeToolchain_standard :
    sanitizeToolchain "leanprover/lean4:v4.36.0" = "leanprover_lean4_v4.36.0" := by native_decide
theorem sanitizeToolchain_dotdot : sanitizeToolchain ".." = "_.." := by native_decide

/-! ## trimStr -/

theorem trimStr_both_sides : trimStr "  leanprover/lean4:v4.36.0\n" = "leanprover/lean4:v4.36.0" := by
  native_decide
theorem trimStr_inner_space_kept : trimStr " a b " = "a b" := by native_decide
theorem trimStr_blank : trimStr " \t\n" = "" := by native_decide

/-! ## Toolchain.extractVersion -/

theorem extractVersion_standard :
    Toolchain.extractVersion "leanprover/lean4:v4.36.0\n" = "4.36.0" := by native_decide

theorem extractVersion_bare :
    Toolchain.extractVersion "4.25.0" = "4.25.0" := by native_decide

theorem extractVersion_vPrefix :
    Toolchain.extractVersion "v4.25.0-rc1" = "4.25.0-rc1" := by native_decide

/-! ## VerificationStatus.label -/

theorem statusLabel_nonempty (s : VerificationStatus) : s.label ≠ "" := by
  cases s <;> simp [VerificationStatus.label]

/-! ## Summary.coverage -/

theorem summaryCoverage_empty :
    Summary.coverage { totalDeclarations := 0, proven := 0, sorryCount := 0, directSorryCount := 0, trusted := 0, axiomatic := 0 } = 0.0 := by
  rfl

/-! ## Filter.matchesAnyPattern -/

theorem matchesAnyPattern_empty (name : Name) :
    matchesAnyPattern #[] name = true := by
  simp [matchesAnyPattern]

theorem matchesAnyPattern_match_concrete :
    matchesAnyPattern #["Foo.*", "Bar.*"] `Foo.Baz = true := by native_decide

theorem matchesAnyPattern_noMatch_concrete :
    matchesAnyPattern #["Foo.*"] `Bar.Baz = false := by native_decide

/-! ## Report.formatPercent & Report.formatRatio -/

theorem formatPercent_zero : formatPercent 0.0 = "0.0%" := by native_decide

theorem formatPercent_one : formatPercent 1.0 = "100.0%" := by native_decide

theorem formatPercent_half : formatPercent 0.5 = "50.0%" := by native_decide

theorem formatRatio_zero_total (covered : Nat) (lbl : String) :
    formatRatio covered 0 lbl = lbl := by
  rfl

/-! ## Report.formatDefCell -/

theorem formatDefCell_noIO (pc pt ac at_ : Nat) (z : String) :
    formatDefCell pc pt ac at_ false z = formatRatio pc pt z := by
  simp [formatDefCell]

theorem formatDefCell_io_empty (pc ac : Nat) (z : String) :
    formatDefCell pc 0 ac 0 true z = z := by
  simp [formatDefCell]

theorem formatDefCell_io_concrete :
    formatDefCell 1 2 1 4 true "-" = "50.0% (25.0%)" := by native_decide

/-! ## Cli.parseFloat? -/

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

/-! ## Cli.splitEqArg -/

theorem splitEqArg_simple : splitEqArg "--format=json" = some ("--format", "json") := by native_decide
theorem splitEqArg_value_keeps_eq :
    splitEqArg "--project=/a=b" = some ("--project", "/a=b") := by native_decide
theorem splitEqArg_no_eq : splitEqArg "--strict" = none := by native_decide
theorem splitEqArg_empty_value : splitEqArg "--project=" = some ("--project", "") := by native_decide

/-! ## Cli.parseArgs -/

theorem parseArgs_default_excludes :
    (match parseArgs [] with
     | .ok (.run c) => c.excludeLiterals && c.excludeSyntaxDefs && c.excludeDeprecated
     | _ => false) = true := by native_decide

theorem parseArgs_noExclude_both :
    (match parseArgs ["--no-exclude", "syntax, deprecated"] with
     | .ok (.run c) => !c.excludeSyntaxDefs && !c.excludeDeprecated
     | _ => false) = true := by native_decide

theorem parseArgs_noExclude_literals :
    (match parseArgs ["--no-exclude", "literals"] with
     | .ok (.run c) => !c.excludeLiterals && c.excludeSyntaxDefs && c.excludeDeprecated
     | _ => false) = true := by native_decide

theorem parseArgs_noExclude_eq_form :
    (match parseArgs ["--no-exclude=deprecated"] with
     | .ok (.run c) => c.excludeSyntaxDefs && !c.excludeDeprecated
     | _ => false) = true := by native_decide

theorem parseArgs_testModule :
    (match parseArgs ["--test-module", "A.*, B", "--test-module=C"] with
     | .ok (.run c) => c.testPatterns == #["A.*", "B", "C"]
     | _ => false) = true := by native_decide

theorem parseArgs_noExclude_invalid :
    (match parseArgs ["--no-exclude", "numbers"] with
     | .error _ => true
     | _ => false) = true := by native_decide

theorem parseArgs_help :
    (match parseArgs ["--help"] with | .ok .showHelp => true | _ => false) = true := by rfl

theorem parseArgs_version :
    (match parseArgs ["--version"] with | .ok .showVersion => true | _ => false) = true := by rfl

theorem parseArgs_strict :
    (match parseArgs ["--strict", "--format", "json"] with
     | .ok (.run cfg) => cfg.strict && cfg.format == .json
     | _ => false) = true := by native_decide

theorem parseArgs_invalidFormat :
    (match parseArgs ["--format", "xml"] with | .error _ => true | _ => false) = true := by native_decide

theorem parseArgs_invalidMinCoverage :
    (match parseArgs ["--min-coverage", "80%"] with | .error _ => true | _ => false) = true := by native_decide

theorem parseArgs_minDefCoverage :
    (match parseArgs ["--min-def-coverage", "0.8"] with
     | .ok (.run cfg) => cfg.minDefCoverage.isSome
     | _ => false) = true := by native_decide

theorem parseArgs_invalidMinDefCoverage :
    (match parseArgs ["--min-def-coverage", "1.5"] with | .error _ => true | _ => false) = true := by native_decide

end LeanCoverageTest.Proofs
