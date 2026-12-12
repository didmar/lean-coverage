namespace LeanCoverage

/-- Strip leading and trailing whitespace (stable across Lean versions,
    unlike `String.trim`, whose API changed between toolchains). -/
def trimStr (s : String) : String :=
  let cs := s.toList.dropWhile Char.isWhitespace
  let cs := cs.reverse.dropWhile Char.isWhitespace |>.reverse
  cs.foldl String.push ""

end LeanCoverage
