import LeanCoverage.Analysis.Defs

/-!
# Analysis: `isLiteralValue` examples from real declarations

Real declarations, elaborated by the project's toolchain. Each check runs
`isLiteralValue` on the stored value with the real constructor table, at
build time: a failing check is a build error, so a Lean version that changes
how literals elaborate breaks the build here. The requirements these
illustrate are in `Analysis/Lemmas.lean`.

The declarations are fixtures, not code under verification: this module is a
test module (`--test-module 'LeanCoverage.Analysis.LiteralExamples'` in CI),
which leaves them out of lean-coverage's own definition coverage. They live in
their own namespace so they cannot shadow the tool's own names (such as
`Config`).
-/

namespace LeanCoverage.Analysis.LiteralExamples

open Lean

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

-- Private as well: `--public-only` runs that do not pass `--test-module` also
-- leave them out.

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

end LeanCoverage.Analysis.LiteralExamples
