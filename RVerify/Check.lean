import Std.Data.HashSet
import RTableau

/-!
# The check

`verified A` is what the verifier computes of a sentence: whether what the tableau procedure
decides of `A` is proved. The procedure is the decider's, and nothing is known of it: it is run,
and what it made is checked.

If the tableau closes, its tree is gone through from the root, with the lines of the branch so
far, and each line must be there by a rule: `Tree.proves`. If it doesn't, its first open branch
describes a model, and the sentence must fail at that model's first world: `refuted`.

This module is code, and nothing else: it is all of the executable `verifier`, and the rest of
the library is the proof that a sentence that passes is a theorem of R⁻, or of GL, if its
tableau closes, and is not if it doesn't.
-/

namespace Tableau

open Notation

deriving instance Hashable for Line

/-! ### Closed tableaux -/

namespace Formula

/-- What `A` at a world gives at that world, by a rule that doesn't branch. A comparison gives
its first formula. -/
def here : Formula → List Formula
  | ∼∼B => [B]
  | B ⋏ C => [B, C]
  | ∼(B ⋎ C) => [∼B, ∼C]
  | ∼(B 🡒 C) => [B, ∼C]
  | ∼◇B => [□∼B]
  | □B ≺ □_ => [□B]
  | □B ≼ □_ => [□B]
  | _ => []

/-- Whether `A` is a comparison: what holds at every world seen from one where it holds. -/
def persists : Formula → Bool
  | □_ ≺ □_ | □_ ≼ □_ => true
  | _ => false

/-- What `A` at a world gives at a world that it sees. -/
def down : Formula → List Formula
  | □B => [B]
  | A => if A.persists then [A] else []

/-- What `A` at a world gives at a world that sees it: a comparison held there already, or its
second formula didn't. -/
def up : Formula → List Formula
  | □B ≺ □C => [(□B ≺ □C) ⋎ ∼□C]
  | □B ≼ □C => [(□B ≼ □C) ⋎ ∼□C]
  | _ => []

/-- The formulas that each of the two branches gains from `A`, by a rule that branches. A
comparison that fails gives that its first formula does, or that the converse comparison
holds. -/
def alternatives : Formula → Option (List Formula × List Formula)
  | ∼(B ⋏ C) => some ([∼B], [∼C])
  | B ⋎ C => some ([B], [C])
  | B 🡒 C => some ([∼B], [C])
  | B 🡘 C => some ([B, C], [∼B, ∼C])
  | ∼(B 🡘 C) => some ([B, ∼C], [∼B, C])
  | ∼(□B ≺ □C) => some ([∼□B], [□C ≼ □B])
  | ∼(□B ≼ □C) => some ([∼□B], [□C ≺ □B])
  | _ => none

/-- Whether a rule for comparisons applies to `A`, or gives it. -/
def compares : Formula → Bool
  | □_ ≺ □_ | □_ ≼ □_ | ∼(□_ ≺ □_) | ∼(□_ ≼ □_) => true
  | _ => false

end Formula

namespace Line

/-- Whether the line is of worlds before `n`. -/
def within (n : Nat) : Line → Bool
  | fml i _ => i < n
  | rel i j => i < n && j < n

/-- What the rule for `¬□B, i`, or for `◇B, i`, gives: a new world `j` that `i` sees, where `B`
fails and `□B` holds, or `B` holds and `□¬B` does. -/
def starts (j : Nat) : Line → Option (List Line)
  | fml i (∼□B) => some [rel i j, fml j ∼B, fml j □B]
  | fml i (◇B) => some [rel i j, fml j B, fml j □∼B]
  | _ => none

def compares : Line → Bool
  | fml _ A => A.compares
  | rel .. => false

end Line

/-- Whether the line `m` is given by a rule that doesn't branch and starts no world, applied to
the line `l`, with what else the rule wants on the branch `b`. From `A, i`: what `A` gives
there, at a world `i` sees, or at a world that sees `i`. From `irj`: at `j`, the formula of a
boxed formula at `i` or a comparison at `i`, and what `r` being transitive gives. -/
def follows (b : Std.HashSet Line) : Line → Line → Bool
  | .fml i A, .fml j X =>
    (i = j && A.here.contains X) || (b.contains (.rel i j) && A.down.contains X)
      || (b.contains (.rel j i) && A.up.contains X)
  | .rel i j, .fml k X => k = j && (b.contains (.fml i □X) || (X.persists && b.contains (.fml i X)))
  | .rel i j, .rel k k' => (k' = j && b.contains (.rel k i)) || (k = i && b.contains (.rel j k'))
  | .fml .., .rel .. => false

/-- Whether the comparisons `cs` lead from `□X` to `□Y`: the first is of `□X`, each after it of
the second formula of the one before, and the last is with `□Y`. -/
def leads : List Formula → Formula → Formula → Bool
  | [], X, Y => X = Y
  | (□A ≺ □B) :: cs, X, Y | (□A ≼ □B) :: cs, X, Y => A = X && leads cs B Y
  | _, _, _ => false

/-- Whether the comparisons `cs` go round in a circle: the first is strict, `□A ≺ □B`, and the
rest lead from `□B` back to `□A`. -/
def circle : List Formula → Bool
  | (□A ≺ □B) :: cs => leads cs B A
  | _ => false

namespace Tree

/-- Whether the tree closes every branch below the branch whose lines are `b`, of worlds before
`n`, each line of it there by a rule applied to a line above it. A rule that starts a world
starts `n`, which is on no line yet. -/
def refutes : Tree → Std.HashSet Line → Nat → Bool
  | step l new t, b, n =>
    b.contains l &&
      if l.starts n = some new then t.refutes (b.insertMany new) (n + 1)
      else new.all (fun m => m.within n && follows b l m) && t.refutes (b.insertMany new) n
  | split (.fml i A) n₁ t₁ n₂ t₂, b, n =>
    b.contains (.fml i A) &&
      match A.alternatives with
      | some (X₁, X₂) =>
        n₁ = X₁.map (.fml i) && n₂ = X₂.map (.fml i)
          && t₁.refutes (b.insertMany n₁) n && t₂.refutes (b.insertMany n₂) n
      | none => false
  | split (.rel ..) .., _, _ => false
  | closed i A, b, _ => b.contains (.fml i A) && (A = ⊥ || b.contains (.fml i ∼A))
  | cycle i cs, b, _ => cs.all (fun c => b.contains (.fml i c)) && circle cs
  | exhausted, _, _ => false

/-- Whether a rule for comparisons is applied in the tree. -/
def compares : Tree → Bool
  | step l new t => l.compares || new.any Line.compares || t.compares
  | split l _ t₁ _ t₂ => l.compares || t₁.compares || t₂.compares
  | cycle .. => true
  | closed .. | exhausted => false

/-- Whether the tree is a closed tableau for `A`: it closes every branch below `¬A, 0`, and by
GL's rules alone if `A` is a sentence of GL. -/
def proves (t : Tree) (A : Formula) : Bool :=
  t.refutes (({} : Std.HashSet Line).insert (.fml 0 ∼A)) 1 && !(A.isGL && t.compares)

end Tree

/-! ### Open tableaux -/

/-- The first open branch of a tableau, if it has one: nothing is made to the right of it. -/
instance : Made (Option Branch) where
  leaf t b := if t.isClosed then none else some b
  step _ _ o := o
  split _ _ o₁ _ o₂ := match o₁ with
    | some b => some b
    | none => o₂ ()

/-- A model on the worlds before `n`, as what the check asks of one: for each world, the worlds
it sees and the worlds that see it, which letters hold at it, and the rank there of a boxed
formula, `A` for `□A`. -/
structure Countermodel (n : Nat) where
  below : Vector (List (Fin n)) n
  above : Vector (List (Fin n)) n
  letter : Fin n → String → Bool
  rank : Fin n → Formula → Nat

namespace Countermodel

variable {n : Nat} (m : Countermodel n)

/-- Where `□A` holds, given where `A` does. -/
def box (a : Vector Bool n) : Vector Bool n := .ofFn fun i => m.below[i].all (a[·])

/-- Where `◇A` holds, given where `A` does. -/
def dia (a : Vector Bool n) : Vector Bool n := .ofFn fun i => m.below[i].any (a[·])

/-- Where the first of two boxed formulas came to hold before the second, given where each
holds, `p` and `q`, and their ranks: at a world such that, there or at a world that sees it,
the first holds and the second doesn't, or neither held at any world above and their ranks are
as `lt` has it. -/
def compare (lt : Nat → Nat → Bool) (p q : Vector Bool n) (rp rq : Fin n → Nat) : Vector Bool n :=
  let first : Vector Bool n := .ofFn fun v => m.above[v].all fun u => !p[u] && !q[u]
  .ofFn fun w => (w :: m.above[w]).any fun v => p[v] && (!q[v] || (first[v] && lt (rp v) (rq v)))

/-- Where `A` holds: for each world, whether it does. What holds of a formula is worked out
once, from what holds of the formulas in it. -/
def truth : Formula → Vector Bool n
  | .atom a => .ofFn fun i => m.letter i a
  | ⊥ => .replicate n false
  | ∼A => (truth A).map (!·)
  | A ⋏ B => .zipWith (· && ·) (truth A) (truth B)
  | A ⋎ B => .zipWith (· || ·) (truth A) (truth B)
  | A 🡒 B => .zipWith (!· || ·) (truth A) (truth B)
  | A 🡘 B => .zipWith (· == ·) (truth A) (truth B)
  | □A => m.box (truth A)
  | ◇A => m.dia (truth A)
  | □A ≺ □B => m.compare (· < ·) (m.box (truth A)) (m.box (truth B)) (m.rank · A) (m.rank · B)
  | □A ≼ □B => m.compare (· ≤ ·) (m.box (truth A)) (m.box (truth B)) (m.rank · A) (m.rank · B)

end Countermodel

/-- For each of the worlds `ws`, in its place, the way down to it: the places of the worlds
above it, from the first. -/
def ways (ws : Array World) : Array (List Nat) :=
  ws.foldl (init := #[]) fun up w => up.push <| match w.above with
    | some k => up.getD k [] ++ [k]
    | none => []

/-- The model whose worlds are `ws`, as an open branch describes them: a world sees the worlds
that it is on the way down to. Whatever `ws` is, that is a tree. -/
def Countermodel.of (ws : Array World) : Countermodel ws.size :=
  let up := ways ws
  let sees (i j : Fin ws.size) : Bool := (up.getD i [] ++ [i.val]).isPrefixOf (up.getD j [])
  { below := .ofFn fun i => (List.finRange ws.size).filter (sees i ·)
    above := .ofFn fun j => (List.finRange ws.size).filter (sees · j)
    letter := fun i a => ws[i].letters.contains a
    rank := fun i A => ws[i].rank A }

/-- Whether `A` fails at the first world of the model whose worlds are `ws`. -/
def refuted (ws : Array World) (A : Formula) : Bool :=
  if h : 0 < ws.size then !((Countermodel.of ws).truth A)[(⟨0, h⟩ : Fin ws.size)] else false

/-- Whether what the tableau procedure decides of `A` is proved. If the tableau for `A`
closes, by its tree, which must be a closed tableau for `A`; if it doesn't, by the model that
its first open branch describes, where `A` must fail. -/
def verified (A : Formula) : Bool :=
  if closes A then (made Tree A).proves A
  else match made (Option Branch) A with
    | some b => refuted b.worlds.toArray A
    | none => false

end Tableau
