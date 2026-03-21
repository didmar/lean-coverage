import Lake
open Lake DSL

package «lean-coverage» where
  leanOptions := #[
    ⟨`autoImplicit, false⟩
  ]
  testDriver := "LeanCoverageTest"

require Cli from git
  "https://github.com/leanprover/lean4-cli" @ "v4.25.0"

lean_lib LeanCoverage where
  srcDir := "."

lean_lib LeanCoverageTest where
  globs := #[.submodules `LeanCoverageTest]

@[default_target]
lean_exe «lean-coverage» where
  root := `Main
  supportInterpreter := true
