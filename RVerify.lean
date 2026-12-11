import RVerify.Derivation
import RVerify.Countermodel

/-!
# The verdict of a tableau

What a tableau shows of its sentence, as a theorem of Lean: `verified`.
-/

open LogicGL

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

/-- What a tableau shows of its sentence `A`: that it is or is not a theorem, as the tableau is
closed or not, and of GL if it is a sentence of GL, `gl`, with no comparison in it. -/
def Verdict (A : _root_.Formula Atom) : (gl closed : Bool) → Prop
  | true, true => A ∈ LogicGL
  | true, false => A ∉ LogicGL
  | false, true => A ∈ LogicRMinus
  | false, false => A ∉ LogicRMinus

abbrev verdict (t : Tableau) : Prop := Verdict t.sentence.pl t.sentence.isGL t.tree.isClosed

/-- The derivation of a closed tableau, or the countermodel of an open one, as a proof of its
verdict, if its rules were applied properly. -/
def certificate (t : Tableau) :
    Option (PLift (Verdict t.sentence.pl t.sentence.isGL t.tree.isClosed)) :=
  match t.sentence.isGL, t.tree.isClosed with
  | true, true => (check t.tree ∅ ∅ {0 ∶ t.sentence.pl}).map fun p =>
      ⟨iff_provableLabelledGentzen.mpr ⟨p⟩⟩
  | false, true =>
    let Bs := t.tree.lemmas.eraseDups
    (check t.tree ∅ (root Bs) {0 ∶ t.sentence.pl}).map fun p =>
      ⟨of_root Bs (fun B hB => t.tree.lemmas_provable B (List.mem_eraseDups.mp hB)) ⟨p⟩⟩
  | true, false => t.refuted.map fun h => ⟨fun hA => h.down (.gl hA)⟩
  | false, false => t.refuted

/-- The verdict of `t`, proved by Lean's kernel evaluating its certificate. -/
theorem verified (t : Tableau) (h : t.certificate.isSome := by decide +kernel) : t.verdict :=
  (t.certificate.get h).down

end Tableau
