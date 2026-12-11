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

/-! ### A tableau as a derivation -/

/-- `f` of a proof of `p`, if `p` holds. -/
def given (p : Prop) [Decidable p] (f : p → Option α) : Option α := if h : p then f h else none

/-- The derivation `k` of the sequent with `ℓA` on the left, as one of the sequent itself,
where `ℓA` must already be. -/
def ant (ℓA) (k : Option (⊢ˡᵍ[GL]! (R ⸴ insert ℓA Γ ⟹ˡ Δ))) : Option (⊢ˡᵍ[GL]! (R ⸴ Γ ⟹ˡ Δ)) :=
  given (ℓA ∈ Γ) fun h => ofMemAnt h <$> k

/-- The same on the right. -/
def suc (ℓA) (k : Option (⊢ˡᵍ[GL]! (R ⸴ Γ ⟹ˡ insert ℓA Δ))) : Option (⊢ˡᵍ[GL]! (R ⸴ Γ ⟹ˡ Δ)) :=
  given (ℓA ∈ Δ) fun h => ofMemSuc h <$> k

/-- The derivation `k` of the sequent with `B` at `x` on the left, as one of the sequent itself,
where `B` is assumed: the sequent has `B` and `□B` at the root, world 0, and `x` is the root or
a world it sees. -/
def assume (x : Label) (B : _root_.Formula Atom)
    (k : Option (⊢ˡᵍ[GL]! (R ⸴ insert (x ∶ B) Γ ⟹ˡ Δ))) : Option (⊢ˡᵍ[GL]! (R ⸴ Γ ⟹ˡ Δ)) :=
  if h : (x ∶ B) ∈ Γ then ofMemAnt h <$> k else
  given ((0, x) ∈ R) fun hx => given ((0 ∶ □B) ∈ Γ) fun hB => boxL 0 x B hx hB <$> k

/-- `Γ` with the lines `As` at `x` on the left, in order. -/
abbrev left (x : Label) (As : List Tableau.Formula) (Γ : Finset (LabelledFormula Atom)) :=
  As.foldl (fun Γ A => insert (x ∶ A.pl) Γ) Γ

theorem subset_left (x As) : Γ ⊆ left x As Γ := by
  induction As generalizing Γ with
  | nil => exact Finset.Subset.refl _
  | cons _ _ ih => exact (Finset.subset_insert _ _).trans (ih ..)

/-- A derivation of each sequent, when there is one to give. -/
abbrev Deriver :=
  ∀ (R : Finset LabelRel) (Γ Δ : Finset (LabelledFormula Atom)), Option (⊢ˡᵍ[GL]! (R ⸴ Γ ⟹ˡ Δ))

/-- The derivation, by `k`, of the sequent after the lines `As` at `x` are put on the left,
with each negation `¬C` also put on the right as `C`, where the reading of the branch has it. -/
def adds (x : Label) : (As : List Tableau.Formula) → Deriver →
    ∀ R Γ Δ, Option (⊢ˡᵍ[GL]! (R ⸴ left x As Γ ⟹ˡ Δ))
  | [], k, R, Γ, Δ => k R Γ Δ
  | .neg C :: As, k, R, Γ, Δ =>
    (ofMemAnt (subset_left x As (Finset.mem_insert_self _ _)) ∘ negL) <$>
      adds x As k R (insert (x ∶ C.pl.neg) Γ) (insert (x ∶ C.pl) Δ)
  | A :: As, k, R, Γ, Δ => adds x As k R (insert (x ∶ A.pl) Γ) Δ

/-- The derivation by `k` of the sequent with `0rj` as well, where it has `0ri` and `irj`: the
root then sees `j`, so what is assumed at the root can be had there. -/
def rooted (i j : Label) (k : Deriver) : Deriver := fun R Γ Δ =>
  if h : (0, i) ∈ R ∧ (i, j) ∈ R then trans 0 i j h.1 h.2 <$> k (insert (0, j) R) Γ Δ else k R Γ Δ

/-- The derivation `k` of the sequent with `Y` at `x`, a world that `i` sees, as one of the
sequent itself: by `boxL` if it has `□Y` at `i`, and if it has `Y` there, by `Y → □Y`, which
must be assumed. -/
def down (i x : Label) (Y : _root_.Formula Atom) (hix : (i, x) ∈ R)
    (k : ∀ Γ, Option (⊢ˡᵍ[GL]! (R ⸴ insert (x ∶ Y) Γ ⟹ˡ Δ))) : Option (⊢ˡᵍ[GL]! (R ⸴ Γ ⟹ˡ Δ)) :=
  if hB : (i ∶ □Y) ∈ Γ then boxL i x Y hix hB <$> k Γ else
  given ((i ∶ Y) ∈ Γ) fun hY => assume i (Y 🡒 □Y) <|
    (fun p => impL (union i Y hY (Finset.mem_insert_self _ _))
      (boxL i x Y hix (Finset.mem_insert_self _ _) p)) <$> k (insert (i ∶ □Y) Γ)

/-- The derivation, by `k`, after the lines `new` that the line `l` adds, each by its rule. A
line `Y, x` that `□Y, i` or `irx` adds is by `boxL`, and `irk` is by `trans`. A comparison
`X, i` adds itself at a world `x` that `i` sees, by `X → □X`; `Y, i`, by `X → Y`; and `Y, x`
at a world `x` that sees `i`, by `◇X → Y`: each must be assumed. -/
def after (l : Line) : List Line → Deriver → Deriver
  | [], k => k
  | .fml x Y :: ls, k => fun R Γ Δ =>
    let rest Γ := adds x [Y] (after l ls k) R Γ Δ
    match l with
    | .rel i _ => given ((i, x) ∈ R) fun hix => down i x Y.pl hix rest
    | .fml i X =>
      if hix : (i, x) ∈ R then down i x Y.pl hix rest else
      if x = i then given ((x ∶ X.pl) ∈ Γ) fun hX =>
        assume x (X.pl 🡒 Y.pl) (impL (union x X.pl hX (Finset.mem_insert_self _ _)) <$> rest Γ)
      else given ((x, i) ∈ R) fun hxi => given ((i ∶ X.pl) ∈ Γ) fun hX =>
        assume x (◇X.pl 🡒 Y.pl) <| (impL <| negR <| boxL x i (∼X.pl) hxi (Finset.mem_insert_self _ _) <|
          negL <| union i X.pl (Finset.mem_insert_of_mem hX) (Finset.mem_insert_self _ _)) <$> rest Γ
  | .rel a b :: ls, k => fun R Γ Δ =>
    match l with
    | .rel i j =>
      let y := if b = j then i else j
      given ((a, y) ∈ R) fun h₁ => given ((y, b) ∈ R) fun h₂ =>
        trans a y b h₁ h₂ <$> after l ls k (insert (a, b) R) Γ Δ
    | _ => none

/-- The derivation of a sequent that has the lines `cs` at `i` on the left, and with them that
they can't all be: `c₁ → c₂ → ... → ⊥`. -/
def contradict (i : Label) : (cs : List Tableau.Formula) →
    ∀ (R : Finset LabelRel) (Γ Δ : Finset (LabelledFormula Atom)),
      Option (⊢ˡᵍ[GL]! (R ⸴ insert (i ∶ assuming cs ⊥) Γ ⟹ˡ Δ))
  | [], _, _, _ => some (botL_mem i (Finset.mem_insert_self _ _))
  | c :: cs, R, Γ, Δ => given ((i ∶ c.pl) ∈ Γ) fun h =>
    impL (union i c.pl h (Finset.mem_insert_self _ _)) <$> contradict i cs R Γ Δ

/-- The derivation, by `k₁` and `k₂`, after the line `¬c, i` branches to `¬□B, i` and to
`c', i`: by `¬□B ∨ c ∨ c'`, which must be assumed. -/
def denied (i : Label) (c B c' : Tableau.Formula) (k₁ k₂ : Deriver) : Deriver := fun R Γ Δ =>
  given ((i ∶ c.pl) ∈ Δ) fun h => assume i (∼□B.pl ⋎ (c.pl ⋎ c'.pl)) <|
    (fun p q => orL p (orL (union i c.pl (Finset.mem_insert_self _ _) h) q)) <$>
      adds i [.neg (.box B)] k₁ R Γ Δ <*> adds i [c'] k₂ R Γ Δ

/-- The derivation of `R ⸴ Γ ⟹ˡ Δ` that the tree `t` below it describes, if it is closed, and
the sequent assumes what its rules for comparisons rest on. -/
def check : Tree → Deriver
  | .closed i .bot, _, Γ, _ => given ((i ∶ _root_.Formula.bot) ∈ Γ) fun h => some (botL_mem i h)
  | .closed i (.neg B), _, _, Δ => suc (i ∶ B.pl.neg) <| given ((i ∶ B.pl) ∈ Δ) fun h =>
      some (negR (union i B.pl (Finset.mem_insert_self _ _) h))
  | .closed i B, _, Γ, Δ => given ((i ∶ B.pl) ∈ Γ) fun hΓ => given ((i ∶ B.pl) ∈ Δ) fun hΔ =>
      some (union i B.pl hΓ hΔ)
  | .cycle i cs, R, Γ, Δ => assume i (assuming cs ⊥) (contradict i cs R Γ Δ)
  | .exhausted, _, _, _ => none
  | .step (.fml i A) new t, R, Γ, Δ =>
    match A, new with
    | .neg (.neg B), _ => suc (i ∶ B.pl.neg) (negR <$> adds i [B] (check t) R Γ Δ)
    | .and B C, _ => ant (i ∶ (B.and C).pl) (andL <$> adds i [C, B] (check t) R Γ Δ)
    | .neg (.or B C), _ => suc (i ∶ (B.or C).pl)
        (orR <$> check t R Γ (insert (i ∶ B.pl) (insert (i ∶ C.pl) Δ)))
    | .neg (.imp B C), _ => suc (i ∶ (B.imp C).pl) (impR <$> adds i [B] (check t) R Γ (insert (i ∶ C.pl) Δ))
    | .neg (.box B), .rel _ j :: _ => suc (i ∶ B.pl.box) <|
        given (j ∉ (R ⸴ Γ ⟹ˡ insert (i ∶ B.pl.box) Δ).labels) fun hj =>
          boxRLob i j B.pl hj <$>
            rooted i j (check t) (insert (i, j) R) (insert (j ∶ B.pl.box) Γ) (insert (j ∶ B.pl) Δ)
    | .dia B, .rel _ j :: _ => ant (i ∶ B.dia.pl) <|
        given (j ∉ (R ⸴ Γ ⟹ˡ insert (i ∶ B.pl.neg.box) Δ).labels) fun hj =>
          diaL i j B.pl hj <$>
            adds j [B] (rooted i j (check t)) (insert (i, j) R) (insert (j ∶ B.pl.neg.box) Γ) Δ
    | .neg (.dia B), _ => suc (i ∶ B.dia.pl) (negR <$> check t R (insert (i ∶ B.pl.neg.box) Γ) Δ)
    | _, _ => after (.fml i A) new (check t) R Γ Δ
  | .step (.rel i j) new t, R, Γ, Δ => after (.rel i j) new (check t) R Γ Δ
  | .split (.fml i A) _ t₁ _ t₂, R, Γ, Δ =>
    match A with
    | .neg (.and B C) => suc (i ∶ (B.and C).pl)
        (andR <$> check t₁ R Γ (insert (i ∶ B.pl) Δ) <*> check t₂ R Γ (insert (i ∶ C.pl) Δ))
    | .or B C => ant (i ∶ (B.or C).pl)
        (orL <$> adds i [B] (check t₁) R Γ Δ <*> adds i [C] (check t₂) R Γ Δ)
    | .imp B C => ant (i ∶ (B.imp C).pl)
        (impL <$> check t₁ R Γ (insert (i ∶ B.pl) Δ) <*> adds i [C] (check t₂) R Γ Δ)
    | .iff B C => ant (i ∶ (B.iff C).pl)
        (iffL <$> adds i [C, B] (check t₁) R Γ Δ <*> check t₂ R Γ (insert (i ∶ B.pl) (insert (i ∶ C.pl) Δ)))
    | .neg (.iff B C) => suc (i ∶ (B.iff C).pl)
        (iffR <$> adds i [B] (check t₁) R Γ (insert (i ∶ C.pl) Δ) <*> adds i [C] (check t₂) R Γ (insert (i ∶ B.pl) Δ))
    | .neg (.prec B C) => denied i (B.prec C) B (C.preceq B) (check t₁) (check t₂) R Γ Δ
    | .neg (.preceq B C) => denied i (B.preceq C) B (C.prec B) (check t₁) (check t₂) R Γ Δ
    | _ => none
  | .split .., _, _, _ => none

end Tableau
