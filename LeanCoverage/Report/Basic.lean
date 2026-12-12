import LeanCoverage.Report.Defs

namespace LeanCoverage.Report

open LeanCoverage

/-! ## computeSummary -/

theorem computeSummary_empty (p v : String) :
    computeSummary { projectName := p, leanVersion := v, modules := #[] } =
    { totalDeclarations := 0, proven := 0, sorryCount := 0, directSorryCount := 0, trusted := 0, axiomatic := 0 } := by
  rfl

/-! ## formatRatio & formatDefCell -/

theorem formatRatio_zero_total (covered : Nat) (lbl : String) :
    formatRatio covered 0 lbl = lbl := by
  rfl

theorem formatDefCell_noIO (pc pt ac at_ : Nat) (z : String) :
    formatDefCell pc pt ac at_ false z = formatRatio pc pt z := by
  simp [formatDefCell]

theorem formatDefCell_io_empty (pc ac : Nat) (z : String) :
    formatDefCell pc 0 ac 0 true z = z := by
  simp [formatDefCell]

/-! ## moduleColWidth -/

private theorem foldl_max_ge (l : List ModuleResult) (w : Nat) :
    w ≤ l.foldl (fun w mod => max w ((moduleLabel mod).length + 1)) w := by
  induction l generalizing w with
  | nil => simp
  | cons m l ih => exact Nat.le_trans (Nat.le_max_left _ _) (ih _)

private theorem foldl_max_label (l : List ModuleResult) (w : Nat) (mod : ModuleResult)
    (h : mod ∈ l) :
    (moduleLabel mod).length < l.foldl (fun w mod => max w ((moduleLabel mod).length + 1)) w := by
  induction l generalizing w with
  | nil => cases h
  | cons m l ih =>
    cases h with
    | head => exact Nat.lt_of_lt_of_le (by omega) (Nat.le_trans (Nat.le_max_right _ _) (foldl_max_ge l _))
    | tail _ h => exact ih _ h

/-- The module column is never narrower than 40. -/
theorem moduleColWidth_ge (mods : Array ModuleResult) : 40 ≤ moduleColWidth mods := by
  rw [moduleColWidth, ← Array.foldl_toList]
  exact foldl_max_ge _ _

/-- Every label is shorter than the column, so at least one space separates it
    from the next column: rows stay aligned whatever the module names. -/
theorem moduleLabel_lt_moduleColWidth (mods : Array ModuleResult) (mod : ModuleResult)
    (h : mod ∈ mods) : (moduleLabel mod).length < moduleColWidth mods := by
  rw [moduleColWidth, ← Array.foldl_toList]
  exact foldl_max_label _ _ _ (Array.mem_toList_iff.mpr h)

end LeanCoverage.Report
