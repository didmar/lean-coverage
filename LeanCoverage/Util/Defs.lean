namespace LeanCoverage

/-- Strip leading and trailing whitespace (stable across Lean versions,
    unlike `String.trim`, whose API changed between toolchains). -/
def trimStr (s : String) : String :=
  let cs := s.toList.dropWhile Char.isWhitespace
  let cs := cs.reverse.dropWhile Char.isWhitespace |>.reverse
  cs.foldl String.push ""

private def pow10 : Nat → Float
  | 0 => 1.0
  | n + 1 => 10.0 * pow10 n

/-- Parse a non-negative decimal like `0.85` or `1`; anything else is `none`. -/
def parseFloat? (s : String) : Option Float :=
  match s.splitOn "." with
  | [whole] => whole.toNat?.map Float.ofNat
  | [whole, frac] => do
    let w ← whole.toNat?
    let f ← frac.toNat?
    return Float.ofNat w + Float.ofNat f / pow10 frac.length
  | _ => none

end LeanCoverage
