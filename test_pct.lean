def formatPercent (f : Float) : String :=
  let pct10 := (f * 1000.0 + 0.5).toUInt64.toNat
  let whole := pct10 / 10
  let frac := pct10 % 10
  s!"{whole}.{frac}%"

#eval formatPercent (16.0 / 18.0)
