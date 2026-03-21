import LeanCoverage

open LeanCoverage

unsafe def main (args : List String) : IO UInt32 :=
  leanCoverageCmd.validate args
