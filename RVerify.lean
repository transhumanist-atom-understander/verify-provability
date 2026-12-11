import RVerify.Closed
import RVerify.Countermodel

/-!
# What `verified` verifies

`verified A`, of `RVerify.Check`, is what the executable `verifier` answers of a sentence `A`.
If it is true, then what the tableau procedure decides of `A` is so: its tableau closes just in
case `A` is a theorem, of GL if `A` is a sentence of GL, and of R⁻ if it has a comparison.

Nothing is proved of the procedure, which is the decider's and may be anything: `verified`
runs it, and checks what it made. Its tree, if the tableau closes, which is then a proof
(`Tree.proves_gl`, `Tree.proves_rminus`); the model of its first open branch, if it doesn't,
where the sentence then fails (`refuted_sound`).
-/

namespace Tableau

/-- The logic that the tableau for `A` is a tableau of: GL, or R⁻ if `A` has a comparison. -/
def Formula.logic (A : Tableau.Formula) : Logic Atom := if A.isGL then LogicGL else LogicRMinus

/-- If `verified A`, the tableau for `A` closes just in case `A` is a theorem. -/
theorem verified_sound {A : Tableau.Formula} (h : verified A = true) : closes A = true ↔ A.pl ∈ A.logic := by
  unfold verified at h
  unfold Formula.logic
  split at h
  · rename_i hc
    refine iff_of_true hc ?_
    split
    · exact Tree.proves_gl h ‹_›
    · exact Tree.proves_rminus h
  · rename_i hc
    refine iff_of_false hc ?_
    split at h
    · have hA := refuted_sound h
      split
      · exact fun hGL => hA (.gl hGL)
      · exact hA
    · simp at h

end Tableau
