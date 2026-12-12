import LeanCoverage.Report.Basic

namespace LeanCoverage.Report

open LeanCoverage

/-- Well-formedness of a `Summary`: every declaration has exactly one status
    (proven, sorry, trusted or axiomatic), and directly-sorried declarations
    are among the sorried ones. -/
def _root_.LeanCoverage.Summary.WF (s : Summary) : Prop :=
  s.totalDeclarations = s.proven + s.sorryCount + s.trusted + s.axiomatic ∧
    s.directSorryCount ≤ s.sorryCount

theorem _root_.LeanCoverage.Summary.wf_zero :
    ({ totalDeclarations := 0, proven := 0, sorryCount := 0, directSorryCount := 0,
       trusted := 0, axiomatic := 0 } : Summary).WF := by
  simp [Summary.WF]

theorem updateSummary_total_invariant (acc : Summary) (decl : DeclInfo)
    (h : acc.totalDeclarations = acc.proven + acc.sorryCount + acc.trusted + acc.axiomatic) :
    let acc' := updateSummary acc decl
    acc'.totalDeclarations = acc'.proven + acc'.sorryCount + acc'.trusted + acc'.axiomatic := by
  cases hst : decl.status <;> simp [updateSummary, hst] <;> omega

theorem updateSummary_directSorry_le (acc : Summary) (decl : DeclInfo)
    (h : acc.directSorryCount ≤ acc.sorryCount) :
    (updateSummary acc decl).directSorryCount ≤ (updateSummary acc decl).sorryCount := by
  cases hst : decl.status <;> cases hdir : decl.directSorry <;> simp [updateSummary, hst, hdir] <;> omega

/-- Adding a declaration to a summary preserves well-formedness. -/
theorem updateSummary_wf (acc : Summary) (decl : DeclInfo) (h : acc.WF) :
    (updateSummary acc decl).WF :=
  ⟨updateSummary_total_invariant acc decl h.1, updateSummary_directSorry_le acc decl h.2⟩

end LeanCoverage.Report
