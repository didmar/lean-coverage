import Lean
import LeanCoverage

open Lean
open LeanCoverage
open LeanCoverage.Analysis

private def assertTrue (name : String) (cond : Bool) (detail : String := "") : IO Bool := do
  if cond then
    IO.println s!"  PASS: {name}"
    return true
  else
    let suffix := if detail.isEmpty then "" else s!" ({detail})"
    IO.eprintln s!"  FAIL: {name}{suffix}"
    return false

/-- Tests for Issue #1: `loadProjectEnv` must load environment extensions (`loadExts := true`)
    so that `isInstanceCore`, `isMatcherCore`, and `isClass` work on imported modules. -/
private unsafe def testEnvExtensionsLoaded : IO Bool := do
  IO.println "Running: testEnvExtensionsLoaded (Issue #1)"
  let env ← loadProjectEnv "."
  let mut ok := true

  -- 1. Instance detection on explicit and derived instances
  ok := (← assertTrue "isInstanceCore detects explicit instance (DeclKind.instToString)"
    (Lean.Meta.isInstanceCore env `LeanCoverage.DeclKind.instToString)) && ok
  ok := (← assertTrue "isInstanceCore detects derived instance (instBEqDeclKind)"
    (Lean.Meta.isInstanceCore env `LeanCoverage.instBEqDeclKind)) && ok

  -- 2. classifyDecl distinguishes instances from definitions and classes from structures
  let instKind := (env.find? `LeanCoverage.DeclKind.instToString).map (classifyDecl env)
  ok := (← assertTrue "classifyDecl classifies DeclKind.instToString as .inst"
    (instKind == some .inst) s!"got {repr instKind}") && ok

  let clsKind := (env.find? `ToString).map (classifyDecl env)
  ok := (← assertTrue "classifyDecl classifies ToString as .cls"
    (clsKind == some .cls) s!"got {repr clsKind}") && ok

  -- 3. Matcher extension is populated
  let hasAnyMatcher := env.constants.map₁.fold (init := false) fun acc name _ =>
    acc || Lean.Meta.isMatcherCore env name
  ok := (← assertTrue "isMatcherCore detects matchers in loaded environment" hasAnyMatcher) && ok

  -- 4. End-to-end: analyzeProject with includeInstances finds instances
  let instRes ← analyzeProject {
    includeInstances := true
    modulePatterns := #["LeanCoverage.Types"]
  }
  let instDecls := instRes.modules.foldl (init := #[]) fun acc m =>
    acc ++ m.declarations.filter (·.kind == .inst)
  ok := (← assertTrue "analyzeProject --include instances finds instances in LeanCoverage.Types"
    (instDecls.any (·.name == `LeanCoverage.DeclKind.instToString))
    s!"found {instDecls.size} instances") && ok

  -- 5. End-to-end: analyzeProject with includeDefs (without includeInstances) excludes instances
  let defRes ← analyzeProject {
    includeDefs := true
    includeInstances := false
    modulePatterns := #["LeanCoverage.Types"]
  }
  let allDefNames := defRes.modules.foldl (init := #[]) fun acc m =>
    acc ++ m.declarations.map (·.name)
  ok := (← assertTrue "analyzeProject --include defs excludes instances (DeclKind.instToString)"
    (!allDefNames.contains `LeanCoverage.DeclKind.instToString)) && ok
  ok := (← assertTrue "analyzeProject --include defs excludes derived instances (instBEqDeclKind)"
    (!allDefNames.contains `LeanCoverage.instBEqDeclKind)) && ok

  return ok

unsafe def main : IO UInt32 := do
  let ok ← testEnvExtensionsLoaded
  if ok then
    IO.println "\nAll integration tests passed."
    return 0
  else
    IO.eprintln "\nSome integration tests failed."
    return 1
