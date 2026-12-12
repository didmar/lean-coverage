-- Only the code (`Defs`), not the lemmas: the cross-toolchain runner builds
-- this executable with the analyzed project's Lean version, and proofs need
-- not compile on every supported toolchain.
import LeanCoverage.Cli.Defs

open LeanCoverage

unsafe def main (args : List String) : IO UInt32 :=
  runCli args
