import RVerify.Logic

/-!
# A closed tableau as a derivation

A branch of a tableau is a labelled sequent of `ProvabilityLogic`'s calculus `G3KGL` for GL: a
line `A, i` is `i ∶ A` on the left, `¬A, i` is `i ∶ A` on the right, and `irj` is a relational
atom. Read upwards, each of GL's tableau rules is a rule of the calculus, so the closed
tableau of a sentence of GL is a derivation of it, and the sentence a theorem of GL.

The rules for comparisons are not rules of the calculus. Each rests on a theorem of R⁻:
`□A ≺ □B, i ⟹ □A, i` on `□A ≺ □B → □A`, and with that at `i` on the left it is the calculus's
rule for an implication there. So the tableau of a sentence with comparisons is a derivation
from assumptions: of the sequent that has, besides the sentence on the right, the theorems
that its rules rest on, `Tree.lemmas`, on the left at the root, world 0, each as `B` and as
`□B`. The root sees every other world, so that gives `B` at any world where a rule wants it.
What GL derives from theorems of R⁻ is a theorem of R⁻: `of_root`.

`check` builds the derivation, if each line of the tableau is there by a rule. It doesn't know
the rules for comparisons: a line that a comparison gives, `Y` from `X`, is by `X → Y` where
the two are at one world, by `X → □X` where the second is at a world the first sees, and by
`◇X → Y` where it is the other way round, whatever `X` and `Y` are, and there is a derivation
only if the sequent assumes that. What it may assume is settled by `Tree.lemmas` alone, each of
them a theorem of R⁻, `Tree.lemmas_provable`.
-/

open LogicGL ProofLabelledGentzen

namespace Tableau

/-! ### What the rules for comparisons assume -/

/-- The theorems of R⁻ that the rules for a line with the formula `X` rest on. A comparison
`c`, `□A ≺ □B` or `□A ≼ □B`, holds at every world seen, `c → □c`; gives `□A`, `c → □A`; and
where it holds at a world seen, `◇c`, it holds unless `□B` doesn't. One that fails gives that
`□A` does, or the converse comparison holds. -/
def Formula.lemmas : Tableau.Formula → List (_root_.Formula Atom)
  | .prec A B => [#(.prec A B) 🡒 □#(.prec A B), #(.prec A B) 🡒 □A.pl, ◇#(.prec A B) 🡒 (#(.prec A B) ⋎ ∼□B.pl)]
  | .preceq A B =>
    [#(.preceq A B) 🡒 □#(.preceq A B), #(.preceq A B) 🡒 □A.pl, ◇#(.preceq A B) 🡒 (#(.preceq A B) ⋎ ∼□B.pl)]
  | .neg (.prec A B) => [∼□A.pl ⋎ (#(.prec A B) ⋎ #(.preceq B A))]
  | .neg (.preceq A B) => [∼□A.pl ⋎ (#(.preceq A B) ⋎ #(.prec B A))]
  | _ => []

/-- The theorems of R⁻ that the rules for the line rest on. -/
def Line.lemmas : Line → List (_root_.Formula Atom)
  | .fml _ X => X.lemmas
  | .rel .. => []

/-- The theorem of R⁻ that closing a branch on the comparisons `cs` rests on, if they go round
in a circle from a strict one: that they can't all hold. -/
def circular : List Tableau.Formula → List (_root_.Formula Atom)
  | .prec A B :: cs => if leads cs B A then [assuming (.prec A B :: cs) ⊥] else []
  | _ => []

/-- The theorems of R⁻ that the rules applied in the tree rest on: those for each line a rule
was applied to and each line a rule gave, and for each circle a branch closed on. -/
def Tree.lemmas : Tree → List (_root_.Formula Atom)
  | .step l new t => l.lemmas ++ new.flatMap Line.lemmas ++ t.lemmas
  | .split l n₁ t₁ n₂ t₂ =>
    l.lemmas ++ n₁.flatMap Line.lemmas ++ n₂.flatMap Line.lemmas ++ t₁.lemmas ++ t₂.lemmas
  | .cycle _ cs => circular cs
  | .closed .. | .exhausted => []

open LogicRMinus in
theorem Formula.lemmas_provable (X : Tableau.Formula) : ∀ B ∈ X.lemmas, B ∈ LogicRMinus := by
  unfold Formula.lemmas
  split <;> simp
  · exact ⟨ax (.prec_persists ..), LogicRMinus.witnessed .., started_prec ..⟩
  · exact ⟨ax (.preceq_persists ..), ax (.witnessed ..), started_preceq ..⟩
  · exact fails_prec ..
  · exact fails_preceq ..

theorem Line.lemmas_provable (l : Line) : ∀ B ∈ l.lemmas, B ∈ LogicRMinus := by
  cases l with
  | fml _ X => exact X.lemmas_provable
  | rel => simp [Line.lemmas]

theorem Tree.lemmas_provable (t : Tree) : ∀ B ∈ t.lemmas, B ∈ LogicRMinus := by
  have lines (ls : List Line) : ∀ B ∈ ls.flatMap Line.lemmas, B ∈ LogicRMinus := by
    intro B hB
    obtain ⟨l, -, hB⟩ := List.mem_flatMap.mp hB
    exact l.lemmas_provable B hB
  induction t with
  | step l new t ih =>
    intro B hB
    simp only [Tree.lemmas, List.mem_append] at hB
    rcases hB with (hB | hB) | hB
    exacts [l.lemmas_provable B hB, lines _ B hB, ih B hB]
  | split l n₁ t₁ n₂ t₂ ih₁ ih₂ =>
    intro B hB
    simp only [Tree.lemmas, List.mem_append] at hB
    rcases hB with (((hB | hB) | hB) | hB) | hB
    exacts [l.lemmas_provable B hB, lines _ B hB, lines _ B hB, ih₁ B hB, ih₂ B hB]
  | cycle i cs =>
    intro B hB
    unfold Tree.lemmas circular at hB
    split at hB
    · split at hB
      · obtain rfl := List.mem_singleton.mp hB
        exact circle_provable _ _ _ ‹_›
      · simp at hB
    · simp at hB
  | closed => simp [Tree.lemmas]
  | exhausted => simp [Tree.lemmas]

/-! ### Derivations from assumptions -/

/-- The left of a sequent that assumes `Bs` at the root: each as `0 ∶ B` and `0 ∶ □B`. -/
def root : List (_root_.Formula Atom) → Finset (LabelledFormula Atom)
  | [] => ∅
  | B :: Bs => insert (0 ∶ B) (insert (0 ∶ □B) (root Bs))

open LogicRMinus in
/-- What is derived from theorems of R⁻ assumed at the root is a theorem of R⁻: the derivation
is one of `B → □B → ... → A`, which is then a theorem of GL, and each `B` and `□B` is one of
R⁻. -/
theorem of_root (Bs : List (_root_.Formula Atom)) (h : ∀ B ∈ Bs, B ∈ LogicRMinus)
    {A : _root_.Formula Atom} (d : ⊢ˡᵍ[GL] (∅ ⸴ root Bs ⟹ˡ {(0 : Label) ∶ A})) : A ∈ LogicRMinus := by
  induction Bs generalizing A with
  | nil => exact gl (iff_provableLabelledGentzen.mpr d)
  | cons B Bs ih =>
    have hB := h B (List.mem_cons_self ..)
    refine mdp (mdp (ih (fun C hC => h C (List.mem_cons_of_mem _ hC)) ?_) (nec hB)) hB
    rw [← insert_empty_eq] at d ⊢
    exact .impR (.impR d)

variable {R : Finset LabelRel} {Γ Δ : Finset (LabelledFormula Atom)}

/-! ### The rules the calculus lacks, in its own terms -/

/-- A derivation of `R ⸴ insert ℓA Γ ⟹ˡ Δ` is one of `R ⸴ Γ ⟹ˡ Δ` when `ℓA ∈ Γ`: they are
the same sequent. -/
def ofMemAnt {ℓA} (h : ℓA ∈ Γ) (p : ⊢ˡᵍ[GL]! (R ⸴ insert ℓA Γ ⟹ˡ Δ)) : ⊢ˡᵍ[GL]! (R ⸴ Γ ⟹ˡ Δ) :=
  Finset.insert_eq_of_mem h ▸ p

/-- The same on the right. -/
def ofMemSuc {ℓA} (h : ℓA ∈ Δ) (p : ⊢ˡᵍ[GL]! (R ⸴ Γ ⟹ˡ insert ℓA Δ)) : ⊢ˡᵍ[GL]! (R ⸴ Γ ⟹ˡ Δ) :=
  Finset.insert_eq_of_mem h ▸ p

/-- `A ↔ B, x ⟹ A, x; B, x | ¬A, x; ¬B, x` -/
def iffL {x A B} (p : ⊢ˡᵍ[GL]! (R ⸴ insert (x ∶ A) (insert (x ∶ B) Γ) ⟹ˡ Δ))
    (q : ⊢ˡᵍ[GL]! (R ⸴ Γ ⟹ˡ insert (x ∶ A) (insert (x ∶ B) Δ))) :
    ⊢ˡᵍ[GL]! (R ⸴ insert (x ∶ A 🡘 B) Γ ⟹ˡ Δ) := by
  apply andL
  apply impL
  · apply impL
    · exact Finset.insert_comm (x ∶ A) (x ∶ B) Δ ▸ q
    · exact union x A
  · apply ofMemAnt (ℓA := x ∶ B 🡒 A) (by grind)
    apply impL
    · exact union x B
    · exact wkAnt p

/-- `¬(A ↔ B), x ⟹ A, x; ¬B, x | ¬A, x; B, x` -/
def iffR {x A B} (p : ⊢ˡᵍ[GL]! (R ⸴ insert (x ∶ A) Γ ⟹ˡ insert (x ∶ B) Δ))
    (q : ⊢ˡᵍ[GL]! (R ⸴ insert (x ∶ B) Γ ⟹ˡ insert (x ∶ A) Δ)) :
    ⊢ˡᵍ[GL]! (R ⸴ Γ ⟹ˡ insert (x ∶ A 🡘 B) Δ) :=
  andR (impR p) (impR q)

/-- GL's rule for `◇`: `◇A, x ⟹ xry; A, y; □¬A, y`, `y` new. -/
def diaL (x y A) (hy : y ∉ (R ⸴ Γ ⟹ˡ insert (x ∶ □(∼A)) Δ).labels)
    (p : ⊢ˡᵍ[GL]! (insert (x, y) R ⸴ insert (y ∶ A) (insert (y ∶ □(∼A)) Γ) ⟹ˡ Δ)) :
    ⊢ˡᵍ[GL]! (R ⸴ insert (x ∶ ◇A) Γ ⟹ˡ Δ) :=
  negL (boxRLob x y (∼A) hy (negR p))

/-! ### Finding what a sequent has

A derivation is built by Lean's kernel, which is slow to compare formulas, and a sequent has
many. So a sequent comes with a `Shadow`: what it is known to have, each under a number worked
out from it, its `key`, in a search tree by those numbers. A formula is looked for by its
number, and compared only with what has the same. The shadow may have less than the sequent,
and what it has, the sequent has: that is proved, so what is found there is in the sequent. -/

/-- A number from three, as good as random. It is squared so that it is not linear in them:
the numbers of `(A ∧ B) ∧ (C ∧ D)` and `(A ∧ C) ∧ (B ∧ D)` would be the same if it were. -/
def mix (k a b : ℕ) : ℕ :=
  let x := (k + 1000003 * a + 998244353 * b) % 2305843009213693951
  (x * x + k) % 2305843009213693951

/-- A number for the sentence letter `a`. -/
def letterCode (a : String) : ℕ := a.toList.foldl (fun n c => mix 0 n c.toNat) 1

/-- A number for the formula, different for different formulas, or as good as. -/
def Formula.code : Tableau.Formula → ℕ
  | .atom a => mix 1 (letterCode a) 0
  | .bot => 2
  | .neg A => mix 3 A.code 0
  | .and A B => mix 4 A.code B.code
  | .or A B => mix 5 A.code B.code
  | .imp A B => mix 6 A.code B.code
  | .iff A B => mix 7 A.code B.code
  | .box A => mix 8 A.code 0
  | .dia A => mix 9 A.code 0
  | .prec A B => mix 10 A.code B.code
  | .preceq A B => mix 11 A.code B.code

def Atom.code : Atom → ℕ
  | .letter a => mix 12 (letterCode a) 0
  | .prec A B => mix 13 A.code B.code
  | .preceq A B => mix 14 A.code B.code

def code : _root_.Formula Atom → ℕ
  | .atom a => a.code
  | .bot => 15
  | .imp A B => mix 16 (code A) (code B)
  | .box A => mix 17 (code A) 0

/-- The number that a labelled formula is kept under. -/
def key (ℓ : LabelledFormula Atom) : ℕ := mix 18 ℓ.label (code ℓ.formula)

/-- The number that a relational atom is kept under. -/
def relKey (p : LabelRel) : ℕ := mix 19 p.1 p.2

/-- A search tree: values, each under a number, those under a smaller number to the left. -/
inductive Store (β : Type)
  | leaf
  | node (l : Store β) (k : ℕ) (v : β) (r : Store β)

namespace Store

variable {β : Type}

def insert (k : ℕ) (v : β) : Store β → Store β
  | leaf => node leaf k v leaf
  | node l k' v' r => if k < k' then node (l.insert k v) k' v' r else node l k' v' (r.insert k v)

/-- Whether the tree has `v` under `k`. -/
def has [DecidableEq β] (k : ℕ) (v : β) : Store β → Bool
  | leaf => false
  | node l k' v' r => if k < k' then l.has k v else (k == k' && Decidable.decide (v' = v)) || r.has k v

/-- `P` holds of every value in the tree. -/
def All (P : β → Prop) : Store β → Prop
  | leaf => True
  | node l _ v r => l.All P ∧ P v ∧ r.All P

theorem All.mono {P Q : β → Prop} (h : ∀ v, P v → Q v) : ∀ {s : Store β}, s.All P → s.All Q
  | leaf, _ => trivial
  | node .., ⟨hl, hv, hr⟩ => ⟨hl.mono h, h _ hv, hr.mono h⟩

theorem All.insert {P : β → Prop} {k : ℕ} {v : β} (hv : P v) :
    ∀ {s : Store β}, s.All P → (s.insert k v).All P
  | leaf, _ => ⟨trivial, hv, trivial⟩
  | node l k' v' r, ⟨hl, hv', hr⟩ => by
    unfold Store.insert
    split
    exacts [⟨hl.insert hv, hv', hr⟩, ⟨hl, hv', hr.insert hv⟩]

theorem All.has [DecidableEq β] {P : β → Prop} {k : ℕ} {v : β} :
    ∀ {s : Store β}, s.All P → s.has k v → P v
  | leaf, _, h => by simp [Store.has] at h
  | node l k' v' r, ⟨hl, hv', hr⟩, h => by
    unfold Store.has at h
    split at h
    · exact hl.has h
    · rcases Bool.or_eq_true .. |>.mp h with h | h
      · obtain rfl : v' = v := by simpa using (Bool.and_eq_true .. |>.mp h).2
        exact hv'
      · exact hr.has h

end Store

/-- What the sequent `R ⸴ Γ ⟹ˡ Δ` is known to have, to be found fast, and a bound on its labels,
which a label at or past it is new to. -/
structure Shadow (R : Finset LabelRel) (Γ Δ : Finset (LabelledFormula Atom)) where
  rel : Store LabelRel
  ant : Store (LabelledFormula Atom)
  suc : Store (LabelledFormula Atom)
  bound : ℕ
  hrel : rel.All (· ∈ R)
  hant : ant.All (· ∈ Γ)
  hsuc : suc.All (· ∈ Δ)
  bR : ∀ p ∈ R, p.1 < bound ∧ p.2 < bound
  bΓ : ∀ ℓ ∈ Γ, ℓ.label < bound
  bΔ : ∀ ℓ ∈ Δ, ℓ.label < bound

namespace Shadow

/-- Of the sequent with nothing but `ℓ`, on the right. -/
def init (ℓ : LabelledFormula Atom) : Shadow ∅ ∅ {ℓ} where
  rel := .leaf
  ant := .leaf
  suc := Store.leaf.insert (key ℓ) ℓ
  bound := ℓ.label + 1
  hrel := trivial
  hant := trivial
  hsuc := Store.All.insert (Finset.mem_singleton_self ℓ) (s := .leaf) trivial
  bR := by simp
  bΓ := by simp
  bΔ := by simp

variable (sh : Shadow R Γ Δ)

/-- Of the sequent with `ℓ` on the left as well. -/
def left (ℓ : LabelledFormula Atom) : Shadow R (insert ℓ Γ) Δ where
  rel := sh.rel
  ant := sh.ant.insert (key ℓ) ℓ
  suc := sh.suc
  bound := max sh.bound (ℓ.label + 1)
  hrel := sh.hrel
  hant := (sh.hant.mono fun _ h => Finset.mem_insert_of_mem h).insert (Finset.mem_insert_self _ _)
  hsuc := sh.hsuc
  bR := fun p hp => ⟨lt_max_of_lt_left (sh.bR p hp).1, lt_max_of_lt_left (sh.bR p hp).2⟩
  bΓ := fun ℓ' h => by
    rcases Finset.mem_insert.mp h with rfl | h
    exacts [lt_max_of_lt_right (Nat.lt_succ_self _), lt_max_of_lt_left (sh.bΓ _ h)]
  bΔ := fun ℓ' h => lt_max_of_lt_left (sh.bΔ _ h)

/-- Of the sequent with `ℓ` on the right as well. -/
def right (ℓ : LabelledFormula Atom) : Shadow R Γ (insert ℓ Δ) where
  rel := sh.rel
  ant := sh.ant
  suc := sh.suc.insert (key ℓ) ℓ
  bound := max sh.bound (ℓ.label + 1)
  hrel := sh.hrel
  hant := sh.hant
  hsuc := (sh.hsuc.mono fun _ h => Finset.mem_insert_of_mem h).insert (Finset.mem_insert_self _ _)
  bR := fun p hp => ⟨lt_max_of_lt_left (sh.bR p hp).1, lt_max_of_lt_left (sh.bR p hp).2⟩
  bΓ := fun ℓ' h => lt_max_of_lt_left (sh.bΓ _ h)
  bΔ := fun ℓ' h => by
    rcases Finset.mem_insert.mp h with rfl | h
    exacts [lt_max_of_lt_right (Nat.lt_succ_self _), lt_max_of_lt_left (sh.bΔ _ h)]

/-- Of the sequent with the relational atom `p` as well. -/
def sees (p : LabelRel) : Shadow (insert p R) Γ Δ where
  rel := sh.rel.insert (relKey p) p
  ant := sh.ant
  suc := sh.suc
  bound := max sh.bound (max p.1 p.2 + 1)
  hrel := (sh.hrel.mono fun _ h => Finset.mem_insert_of_mem h).insert (Finset.mem_insert_self _ _)
  hant := sh.hant
  hsuc := sh.hsuc
  bR := fun q hq => by
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact ⟨lt_max_of_lt_right (Nat.lt_succ_of_le (le_max_left ..)),
        lt_max_of_lt_right (Nat.lt_succ_of_le (le_max_right ..))⟩
    · exact ⟨lt_max_of_lt_left (sh.bR q hq).1, lt_max_of_lt_left (sh.bR q hq).2⟩
  bΓ := fun ℓ' h => lt_max_of_lt_left (sh.bΓ _ h)
  bΔ := fun ℓ' h => lt_max_of_lt_left (sh.bΔ _ h)

def hasLeft (ℓ : LabelledFormula Atom) : Bool := sh.ant.has (key ℓ) ℓ

def hasRight (ℓ : LabelledFormula Atom) : Bool := sh.suc.has (key ℓ) ℓ

def hasRel (p : LabelRel) : Bool := sh.rel.has (relKey p) p

variable {sh}

theorem left_mem {ℓ} (h : sh.hasLeft ℓ) : ℓ ∈ Γ := sh.hant.has h

theorem right_mem {ℓ} (h : sh.hasRight ℓ) : ℓ ∈ Δ := sh.hsuc.has h

theorem rel_mem {p} (h : sh.hasRel p) : p ∈ R := sh.hrel.has h

/-- A label at or past the bound is new to the sequent, and to it with a formula on the right
at a label it has. -/
theorem fresh {x j : Label} (A : _root_.Formula Atom) (hx : x < sh.bound) (hj : sh.bound ≤ j) :
    j ∉ (R ⸴ Γ ⟹ˡ insert (x ∶ A) Δ).labels := by
  intro h
  simp only [LabelledSequent.labels, Finset.mem_union, Finset.mem_image, Finset.mem_insert] at h
  rcases h with ((⟨ℓ, hℓ, rfl⟩ | ⟨ℓ, rfl | hℓ, rfl⟩) | ⟨p, hp, rfl⟩) | ⟨p, hp, rfl⟩
  · exact absurd (sh.bΓ ℓ hℓ) (Nat.not_lt.mpr hj)
  · exact absurd hx (Nat.not_lt.mpr hj)
  · exact absurd (sh.bΔ ℓ hℓ) (Nat.not_lt.mpr hj)
  · exact absurd (sh.bR p hp).1 (Nat.not_lt.mpr hj)
  · exact absurd (sh.bR p hp).2 (Nat.not_lt.mpr hj)

end Shadow

/-- The shadow of the sequent that assumes `Bs` at the root, with `ℓ` on the right. -/
def Shadow.root (ℓ : LabelledFormula Atom) : (Bs : List (_root_.Formula Atom)) → Shadow ∅ (root Bs) {ℓ}
  | [] => .init ℓ
  | B :: Bs => ((Shadow.root ℓ Bs).left (0 ∶ □B)).left (0 ∶ B)

/-- The formulas `Bs` with different numbers that are not among those `seen`, before `found`:
each of `Bs` once, the last first. -/
def distinct : List (_root_.Formula Atom) → Store Unit → List (_root_.Formula Atom) →
    List (_root_.Formula Atom)
  | [], _, found => found
  | B :: Bs, seen, found =>
    if seen.has (code B) () then distinct Bs seen found
    else distinct Bs (seen.insert (code B) ()) (B :: found)

theorem mem_of_mem_distinct {Bs seen found} {B : _root_.Formula Atom}
    (h : B ∈ distinct Bs seen found) : B ∈ Bs ∨ B ∈ found := by
  induction Bs generalizing seen found with
  | nil => exact .inr h
  | cons C Bs ih =>
    unfold distinct at h
    split at h
    · exact (ih h).imp_left (List.mem_cons_of_mem _)
    · rcases ih h with h | h
      · exact .inl (List.mem_cons_of_mem _ h)
      · rcases List.mem_cons.mp h with rfl | h
        exacts [.inl (List.mem_cons_self ..), .inr h]

/-! ### A tableau as a derivation -/

/-- `f` of a proof of `p`, if `p` holds. -/
def given (p : Prop) [Decidable p] (f : p → Option α) : Option α := if h : p then f h else none

/-- The derivation `k` of the sequent with `ℓA` on the left, as one of the sequent itself,
where `ℓA` must already be. -/
def ant (sh : Shadow R Γ Δ) (ℓA) (k : Option (⊢ˡᵍ[GL]! (R ⸴ insert ℓA Γ ⟹ˡ Δ))) :
    Option (⊢ˡᵍ[GL]! (R ⸴ Γ ⟹ˡ Δ)) :=
  given (sh.hasLeft ℓA) fun h => ofMemAnt (sh.left_mem h) <$> k

/-- The same on the right. -/
def suc (sh : Shadow R Γ Δ) (ℓA) (k : Option (⊢ˡᵍ[GL]! (R ⸴ Γ ⟹ˡ insert ℓA Δ))) :
    Option (⊢ˡᵍ[GL]! (R ⸴ Γ ⟹ˡ Δ)) :=
  given (sh.hasRight ℓA) fun h => ofMemSuc (sh.right_mem h) <$> k

/-- The derivation `k` of the sequent with `B` at `x` on the left, as one of the sequent itself,
where `B` is assumed: the sequent has `B` and `□B` at the root, world 0, and `x` is the root or
a world it sees. -/
def assume (sh : Shadow R Γ Δ) (x : Label) (B : _root_.Formula Atom)
    (k : Option (⊢ˡᵍ[GL]! (R ⸴ insert (x ∶ B) Γ ⟹ˡ Δ))) : Option (⊢ˡᵍ[GL]! (R ⸴ Γ ⟹ˡ Δ)) :=
  if h : sh.hasLeft (x ∶ B) then ofMemAnt (sh.left_mem h) <$> k else
  given (sh.hasRel (0, x)) fun hx => given (sh.hasLeft (0 ∶ □B)) fun hB =>
    boxL 0 x B (sh.rel_mem hx) (sh.left_mem hB) <$> k

/-- `Γ` with the lines `As` at `x` on the left, in order. -/
abbrev left (x : Label) (As : List Tableau.Formula) (Γ : Finset (LabelledFormula Atom)) :=
  As.foldl (fun Γ A => insert (x ∶ A.pl) Γ) Γ

theorem subset_left (x As) : Γ ⊆ left x As Γ := by
  induction As generalizing Γ with
  | nil => exact Finset.Subset.refl _
  | cons _ _ ih => exact (Finset.subset_insert _ _).trans (ih ..)

/-- A derivation of each sequent, when there is one to give, the sequent given with its shadow. -/
abbrev Deriver :=
  ∀ (R : Finset LabelRel) (Γ Δ : Finset (LabelledFormula Atom)), Shadow R Γ Δ →
    Option (⊢ˡᵍ[GL]! (R ⸴ Γ ⟹ˡ Δ))

/-- The derivation, by `k`, of the sequent after the lines `As` at `x` are put on the left,
with each negation `¬C` also put on the right as `C`, where the reading of the branch has it. -/
def adds (x : Label) : (As : List Tableau.Formula) → Deriver →
    ∀ R Γ Δ, Shadow R Γ Δ → Option (⊢ˡᵍ[GL]! (R ⸴ left x As Γ ⟹ˡ Δ))
  | [], k, R, Γ, Δ, sh => k R Γ Δ sh
  | .neg C :: As, k, R, Γ, Δ, sh =>
    (ofMemAnt (subset_left x As (Finset.mem_insert_self _ _)) ∘ negL) <$>
      adds x As k R (insert (x ∶ C.pl.neg) Γ) (insert (x ∶ C.pl) Δ) ((sh.left _).right _)
  | A :: As, k, R, Γ, Δ, sh => adds x As k R (insert (x ∶ A.pl) Γ) Δ (sh.left _)

/-- The derivation by `k` of the sequent with `0rj` as well, where it has `0ri` and `irj`: the
root then sees `j`, so what is assumed at the root can be had there. -/
def rooted (i j : Label) (k : Deriver) : Deriver := fun R Γ Δ sh =>
  if h : sh.hasRel (0, i) ∧ sh.hasRel (i, j) then
    trans 0 i j (sh.rel_mem h.1) (sh.rel_mem h.2) <$> k (insert (0, j) R) Γ Δ (sh.sees _)
  else k R Γ Δ sh

/-- The derivation `k` of the sequent with `Y` at `x`, a world that `i` sees, as one of the
sequent itself: by `boxL` if it has `□Y` at `i`, and if it has `Y` there, by `Y → □Y`, which
must be assumed. -/
def down (sh : Shadow R Γ Δ) (i x : Label) (Y : _root_.Formula Atom) (hix : (i, x) ∈ R)
    (k : ∀ Γ, Shadow R Γ Δ → Option (⊢ˡᵍ[GL]! (R ⸴ insert (x ∶ Y) Γ ⟹ˡ Δ))) :
    Option (⊢ˡᵍ[GL]! (R ⸴ Γ ⟹ˡ Δ)) :=
  if hB : sh.hasLeft (i ∶ □Y) then boxL i x Y hix (sh.left_mem hB) <$> k Γ sh else
  given (sh.hasLeft (i ∶ Y)) fun hY => assume sh i (Y 🡒 □Y) <|
    (fun p => impL (union i Y (sh.left_mem hY) (Finset.mem_insert_self _ _))
      (boxL i x Y hix (Finset.mem_insert_self _ _) p)) <$> k (insert (i ∶ □Y) Γ) (sh.left _)

/-- The derivation, by `k`, after the lines `new` that the line `l` adds, each by its rule. A
line `Y, x` that `□Y, i` or `irx` adds is by `boxL`, and `irk` is by `trans`. A comparison
`X, i` adds itself at a world `x` that `i` sees, by `X → □X`; `Y, i`, by `X → Y`; and `Y, x`
at a world `x` that sees `i`, by `◇X → Y`: each must be assumed. -/
def after (l : Line) : List Line → Deriver → Deriver
  | [], k => k
  | .fml x Y :: ls, k => fun R Γ Δ sh =>
    let rest Γ (sh : Shadow R Γ Δ) := adds x [Y] (after l ls k) R Γ Δ sh
    match l with
    | .rel i _ => given (sh.hasRel (i, x)) fun hix => down sh i x Y.pl (sh.rel_mem hix) rest
    | .fml i X =>
      if hix : sh.hasRel (i, x) then down sh i x Y.pl (sh.rel_mem hix) rest else
      if x = i then given (sh.hasLeft (x ∶ X.pl)) fun hX =>
        assume sh x (X.pl 🡒 Y.pl)
          (impL (union x X.pl (sh.left_mem hX) (Finset.mem_insert_self _ _)) <$> rest Γ sh)
      else given (sh.hasRel (x, i)) fun hxi => given (sh.hasLeft (i ∶ X.pl)) fun hX =>
        assume sh x (◇X.pl 🡒 Y.pl) <|
          (impL <| negR <| boxL x i (∼X.pl) (sh.rel_mem hxi) (Finset.mem_insert_self _ _) <|
            negL <| union i X.pl (Finset.mem_insert_of_mem (sh.left_mem hX))
              (Finset.mem_insert_self _ _)) <$> rest Γ sh
  | .rel a b :: ls, k => fun R Γ Δ sh =>
    match l with
    | .rel i j =>
      let y := if b = j then i else j
      given (sh.hasRel (a, y)) fun h₁ => given (sh.hasRel (y, b)) fun h₂ =>
        trans a y b (sh.rel_mem h₁) (sh.rel_mem h₂) <$>
          after l ls k (insert (a, b) R) Γ Δ (sh.sees _)
    | _ => none

/-- The derivation of a sequent that has the lines `cs` at `i` on the left, and with them that
they can't all be: `c₁ → c₂ → ... → ⊥`. -/
def contradict (i : Label) : (cs : List Tableau.Formula) →
    ∀ (R : Finset LabelRel) (Γ Δ : Finset (LabelledFormula Atom)), Shadow R Γ Δ →
      Option (⊢ˡᵍ[GL]! (R ⸴ insert (i ∶ assuming cs ⊥) Γ ⟹ˡ Δ))
  | [], _, _, _, _ => some (botL_mem i (Finset.mem_insert_self _ _))
  | c :: cs, R, Γ, Δ, sh => given (sh.hasLeft (i ∶ c.pl)) fun h =>
    impL (union i c.pl (sh.left_mem h) (Finset.mem_insert_self _ _)) <$> contradict i cs R Γ Δ sh

/-- The derivation, by `k₁` and `k₂`, after the line `¬c, i` branches to `¬□B, i` and to
`c', i`: by `¬□B ∨ c ∨ c'`, which must be assumed. -/
def denied (i : Label) (c B c' : Tableau.Formula) (k₁ k₂ : Deriver) : Deriver := fun R Γ Δ sh =>
  given (sh.hasRight (i ∶ c.pl)) fun h => assume sh i (∼□B.pl ⋎ (c.pl ⋎ c'.pl)) <|
    (fun p q => orL p (orL (union i c.pl (Finset.mem_insert_self _ _) (sh.right_mem h)) q)) <$>
      adds i [.neg (.box B)] k₁ R Γ Δ sh <*> adds i [c'] k₂ R Γ Δ sh

/-- The derivation of `R ⸴ Γ ⟹ˡ Δ` that the tree `t` below it describes, if it is closed, and
the sequent assumes what its rules for comparisons rest on. -/
def check : Tree → Deriver
  | .closed i .bot, _, _, _, sh =>
    given (sh.hasLeft (i ∶ _root_.Formula.bot)) fun h => some (botL_mem i (sh.left_mem h))
  | .closed i (.neg B), _, _, _, sh => suc sh (i ∶ B.pl.neg) <| given (sh.hasRight (i ∶ B.pl)) fun h =>
      some (negR (union i B.pl (Finset.mem_insert_self _ _) (sh.right_mem h)))
  | .closed i B, _, _, _, sh =>
    given (sh.hasLeft (i ∶ B.pl)) fun hΓ => given (sh.hasRight (i ∶ B.pl)) fun hΔ =>
      some (union i B.pl (sh.left_mem hΓ) (sh.right_mem hΔ))
  | .cycle i cs, R, Γ, Δ, sh => assume sh i (assuming cs ⊥) (contradict i cs R Γ Δ sh)
  | .exhausted, _, _, _, _ => none
  | .step (.fml i A) new t, R, Γ, Δ, sh =>
    match A, new with
    | .neg (.neg B), _ => suc sh (i ∶ B.pl.neg) (negR <$> adds i [B] (check t) R Γ Δ sh)
    | .and B C, _ => ant sh (i ∶ (B.and C).pl) (andL <$> adds i [C, B] (check t) R Γ Δ sh)
    | .neg (.or B C), _ => suc sh (i ∶ (B.or C).pl)
        (orR <$> check t R Γ (insert (i ∶ B.pl) (insert (i ∶ C.pl) Δ)) ((sh.right _).right _))
    | .neg (.imp B C), _ => suc sh (i ∶ (B.imp C).pl)
        (impR <$> adds i [B] (check t) R Γ (insert (i ∶ C.pl) Δ) (sh.right _))
    | .neg (.box B), .rel _ j :: _ =>
      given (sh.hasRight (i ∶ B.pl.box)) fun h => given (sh.bound ≤ j) fun hj =>
        (ofMemSuc (sh.right_mem h) ∘
          boxRLob i j B.pl (Shadow.fresh _ (sh.bΔ _ (sh.right_mem h)) hj)) <$>
            rooted i j (check t) (insert (i, j) R) (insert (j ∶ B.pl.box) Γ) (insert (j ∶ B.pl) Δ)
              (((sh.sees _).left _).right _)
    | .dia B, .rel _ j :: _ =>
      given (sh.hasLeft (i ∶ B.dia.pl)) fun h => given (sh.bound ≤ j) fun hj =>
        (ofMemAnt (sh.left_mem h) ∘
          diaL i j B.pl (Shadow.fresh _ (sh.bΓ _ (sh.left_mem h)) hj)) <$>
            adds j [B] (rooted i j (check t)) (insert (i, j) R) (insert (j ∶ B.pl.neg.box) Γ) Δ
              ((sh.sees _).left _)
    | .neg (.dia B), _ => suc sh (i ∶ B.dia.pl)
        (negR <$> check t R (insert (i ∶ B.pl.neg.box) Γ) Δ (sh.left _))
    | _, _ => after (.fml i A) new (check t) R Γ Δ sh
  | .step (.rel i j) new t, R, Γ, Δ, sh => after (.rel i j) new (check t) R Γ Δ sh
  | .split (.fml i A) _ t₁ _ t₂, R, Γ, Δ, sh =>
    match A with
    | .neg (.and B C) => suc sh (i ∶ (B.and C).pl)
        (andR <$> check t₁ R Γ (insert (i ∶ B.pl) Δ) (sh.right _) <*>
          check t₂ R Γ (insert (i ∶ C.pl) Δ) (sh.right _))
    | .or B C => ant sh (i ∶ (B.or C).pl)
        (orL <$> adds i [B] (check t₁) R Γ Δ sh <*> adds i [C] (check t₂) R Γ Δ sh)
    | .imp B C => ant sh (i ∶ (B.imp C).pl)
        (impL <$> check t₁ R Γ (insert (i ∶ B.pl) Δ) (sh.right _) <*> adds i [C] (check t₂) R Γ Δ sh)
    | .iff B C => ant sh (i ∶ (B.iff C).pl)
        (iffL <$> adds i [C, B] (check t₁) R Γ Δ sh <*>
          check t₂ R Γ (insert (i ∶ B.pl) (insert (i ∶ C.pl) Δ)) ((sh.right _).right _))
    | .neg (.iff B C) => suc sh (i ∶ (B.iff C).pl)
        (iffR <$> adds i [B] (check t₁) R Γ (insert (i ∶ C.pl) Δ) (sh.right _) <*>
          adds i [C] (check t₂) R Γ (insert (i ∶ B.pl) Δ) (sh.right _))
    | .neg (.prec B C) => denied i (B.prec C) B (C.preceq B) (check t₁) (check t₂) R Γ Δ sh
    | .neg (.preceq B C) => denied i (B.preceq C) B (C.prec B) (check t₁) (check t₂) R Γ Δ sh
    | _ => none
  | .split .., _, _, _, _ => none

end Tableau
