import RVerify.Derivation
import RVerify.Countermodel

/-!
# The verdict of a tableau

What a tableau shows of its sentence, `Tableau.verdict`, as a theorem of Lean: `verified`. And
the tableau of a sentence, as the decision procedure builds it: `tableau% "A"`. So

    noncomputable def t : Tableau := tableau% "□p ≺ □q → □p"
    theorem proof : t.verdict := t.verified

proves of `□p ≺ □q → □p` what its tableau shows, which is closed: that it is a theorem of R⁻.
The definition is `noncomputable` for Lean to compile no code for the tableau, which nothing
runs.
-/

open LogicGL

/-! A tableau as a term of Lean, for `tableau%`. -/

deriving instance Lean.ToExpr for Tableau.Formula
deriving instance Lean.ToExpr for Tableau.Line
deriving instance Lean.ToExpr for Tableau.Tree
deriving instance Lean.ToExpr for Tableau

namespace Tableau

/-- The lines of the first open branch of `t`, oldest first, from the denial of its sentence. -/
def branch (t : Tableau) : List Line := .fml 0 (.neg t.sentence) :: t.tree.openBranch.getD []

/-- A proof that the sentence of `t` is not a theorem of R⁻, if it fails at the first world of
the model that the first open branch of `t` describes, and that is a tree. -/
def refuted (t : Tableau) : Option (PLift (t.sentence.pl ∉ LogicRMinus)) :=
  let M := KripkeModel.ofBranch t.branch
  given (∀ x y, M.sees x y → ∀ z, M.sees y z → M.sees x z) fun trans =>
  given (∀ x, ¬M.sees x x) fun irrefl =>
  given (∀ x z, M.sees x z → ∀ y, M.sees y z → M.sees x y ∨ x = y ∨ M.sees y x) fun linear =>
  given (¬M.Sat t.sentence 0) fun h => some ⟨KripkeModel.not_mem_fin ⟨trans, irrefl, linear⟩ h⟩

/-- The logic that the tableau of `A` decides: GL if `A` is a sentence of GL, with no
comparison in it, and R⁻ if it has one. -/
def Formula.logic (A : Tableau.Formula) : Logic Atom := if A.isGL then LogicGL else LogicRMinus

/-- What a tableau shows of its sentence: that it is a theorem if the tableau is closed, and
that it is not if the tableau is open, of GL if it is a sentence of GL and of R⁻ if it has a
comparison. It is stated so that nothing but Lean's kernel has to work out which of those it
is, from the tableau: a statement that unfolds to the one or the other is unfolded by Lean as
it reads a theorem with it, with means that are slow, and that a long branch is too much for. -/
def verdict (t : Tableau) : Prop := t.tree.isClosed = true ↔ t.sentence.pl ∈ t.sentence.logic

/-- The derivation of a closed tableau, or the countermodel of an open one, as a proof of its
verdict, if its rules were applied properly. -/
def certificate (t : Tableau) : Option (PLift t.verdict) :=
  match gl : t.sentence.isGL, closed : t.tree.isClosed with
  | true, true => (check t.tree ∅ ∅ {0 ∶ t.sentence.pl} (.init _)).map fun p =>
      ⟨iff_of_true closed (by rw [Formula.logic, gl]; exact iff_provableLabelledGentzen.mpr ⟨p⟩)⟩
  | false, true =>
    let Bs := distinct t.tree.lemmas .leaf []
    (check t.tree ∅ (root Bs) {0 ∶ t.sentence.pl} (.root _ Bs)).map fun p =>
      ⟨iff_of_true closed (by
        rw [Formula.logic, gl]
        exact of_root Bs (fun B hB => t.tree.lemmas_provable B
          ((mem_of_mem_distinct hB).resolve_right List.not_mem_nil)) ⟨p⟩)⟩
  | true, false => t.refuted.map fun h =>
      ⟨iff_of_false (by simp [closed]) (by rw [Formula.logic, gl]; exact fun hA => h.down (.gl hA))⟩
  | false, false => t.refuted.map fun h =>
      ⟨iff_of_false (by simp [closed]) (by rw [Formula.logic, gl]; exact h.down)⟩

/-- The verdict of `t`, proved by Lean's kernel evaluating its certificate. The kernel is given
the depth that a long branch takes: its usual limit is passed by one of some hundreds of
lines. -/
theorem verified (t : Tableau)
    (h : t.certificate.isSome := by set_option maxRecDepth 1000000 in decide +kernel) : t.verdict :=
  (t.certificate.get h).down

open Lean Elab Term in
/-- `tableau% "A"` is the tableau for the sentence `A`, as the decision procedure builds it: the
term that the Lean file of the tableau defines, without Lean reading that file, which takes it
much longer than building the tableau does. It says what the tableau shows, as a message, and
fails with `A`'s parse error. -/
elab "tableau% " s:str : term => do
  match Tableau.Formula.parse s.getString with
  | .error e => throwError "tableau%: {e}"
  | .ok A =>
    let t := Tableau.of A
    logInfo t.claim
    return toExpr t

end Tableau
