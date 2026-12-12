import Lake
open Lake DSL

package «lean-coverage» where
  leanOptions := #[
    ⟨`autoImplicit, false⟩
  ]

-- The library holds the code and its lemmas; `lake build` builds both it and
-- the executable, which imports only the code.
@[default_target]
lean_lib LeanCoverage where
  srcDir := "."

@[default_target]
lean_exe «lean-coverage» where
  root := `Main
  supportInterpreter := true

@[test_driver]
script test do
  let build ← IO.Process.spawn {
    cmd := "lake"
    args := #["build", "lean-coverage", "LeanCoverage"]
  }
  let buildCode ← build.wait
  if buildCode != 0 then
    return buildCode
  let run ← IO.Process.spawn {
    cmd := "lake"
    args := #["env", "lean", "--run", "test/Integration.lean"]
  }
  run.wait
