import Lake
open Lake DSL

package «lean-coverage» where
  leanOptions := #[
    ⟨`autoImplicit, false⟩
  ]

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

@[test_driver]
script test do
  let build ← IO.Process.spawn {
    cmd := "lake"
    args := #["build", "lean-coverage", "LeanCoverageTest"]
  }
  let buildCode ← build.wait
  if buildCode != 0 then
    return buildCode
  let run ← IO.Process.spawn {
    cmd := "lake"
    args := #["env", "lean", "--run", "test/Integration.lean"]
  }
  run.wait
