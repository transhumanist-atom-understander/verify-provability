import RVerify.Logic

/-!
# An open tableau is a refutation

A model here is a finite tree of worlds, with the sentence letters that hold at each and, at
each, a rank for every boxed formula: when it is witnessed, among those that first hold there.
A comparison holds at a world as its two boxed formulas came to hold on the way down to it.
The theorems of R⁻ hold at every world of every such model (`sound`), so a sentence that fails
at a world of one is not a theorem (`not_mem`).

An open branch of a tableau describes such a model, and `refuted` works out whether the
tableau's sentence fails at its first world. What it works out is what holds in the model
(`Countermodel.truth_iff`), and the model is a tree whatever the branch is
(`Countermodel.of_isTree`): so a sentence that `refuted` says fails is not a theorem of R⁻
(`refuted_sound`).
-/

namespace Tableau

/-- Worlds `κ` with the relation between them, the sentence letters that hold at each, and for
each the rank of every boxed formula, `A` for `□A`: when it is witnessed if it first holds
there, a smaller rank before a larger. -/
structure KripkeModel (κ : Type) where
  sees : κ → κ → Prop
  letter : κ → String → Prop
  rank : κ → Tableau.Formula → ℕ

namespace KripkeModel

variable {κ : Type} (M : KripkeModel κ)

/-- What a model must be for R⁻ to be sound in it: a transitive, irreflexive order in which the
worlds that see a world are in line, as in a tree. -/
structure IsTree : Prop where
  trans : ∀ x y, M.sees x y → ∀ z, M.sees y z → M.sees x z
  irrefl : ∀ x, ¬M.sees x x
  linear : ∀ x z, M.sees x z → ∀ y, M.sees y z → M.sees x y ∨ x = y ∨ M.sees y x

/-- `P` came to hold before `Q` on the way down to `w`, where each holds from some world down:
at `w` or a world that sees it, `P` holds and `Q` doesn't, or both first hold there, and their
ranks there, `p` and `q`, are as `lt` has it. -/
def before (lt : ℕ → ℕ → Prop) (P Q : κ → Prop) (p q : κ → ℕ) (w : κ) : Prop :=
  ∃ v, (v = w ∨ M.sees v w) ∧ P v ∧ (Q v → (∀ u, M.sees u v → ¬P u ∧ ¬Q u) ∧ lt (p v) (q v))

/-- `A` holds at `w`. A boxed formula holds where its formula holds at every world seen, and
`□A ≺ □B` where `□A` came to hold before `□B`, by rank if at one world: strictly before, and
for `□A ≼ □B` no later. -/
def Sat : Tableau.Formula → κ → Prop
  | .atom a, w => M.letter w a
  | .bot, _ => False
  | .neg A, w => ¬Sat A w
  | .and A B, w => Sat A w ∧ Sat B w
  | .or A B, w => Sat A w ∨ Sat B w
  | .imp A B, w => Sat A w → Sat B w
  | .iff A B, w => (Sat A w ↔ Sat B w)
  | .box A, w => ∀ v, M.sees w v → Sat A v
  | .dia A, w => ∃ v, M.sees w v ∧ Sat A v
  | .prec A B, w => M.before (· < ·) (fun v => ∀ u, M.sees v u → Sat A u)
      (fun v => ∀ u, M.sees v u → Sat B u) (M.rank · A) (M.rank · B) w
  | .preceq A B, w => M.before (· ≤ ·) (fun v => ∀ u, M.sees v u → Sat A u)
      (fun v => ∀ u, M.sees v u → Sat B u) (M.rank · A) (M.rank · B) w

/-! ### The order of what comes to hold -/

section before

variable {M} {lt : ℕ → ℕ → Prop} {P Q R : κ → Prop} {p q r : κ → ℕ} {w : κ}

theorem before_persists (hM : M.IsTree) (h : M.before lt P Q p q w) {w'} (hw : M.sees w w') :
    M.before lt P Q p q w' := by
  obtain ⟨v, hv, h⟩ := h
  exact ⟨v, .inr (hv.elim (· ▸ hw) (hM.trans v w · w' hw)), h⟩

theorem before_left (hP : ∀ v w, M.sees v w → P v → P w) (h : M.before lt P Q p q w) : P w := by
  obtain ⟨v, rfl | hv, h, _⟩ := h
  exacts [h, hP v w hv h]

/-- The worlds on the way down to a world are in line. -/
theorem comparable (hM : M.IsTree) {v₁ v₂} (h₁ : v₁ = w ∨ M.sees v₁ w) (h₂ : v₂ = w ∨ M.sees v₂ w) :
    M.sees v₁ v₂ ∨ v₁ = v₂ ∨ M.sees v₂ v₁ := by
  rcases h₁ with rfl | h₁ <;> rcases h₂ with rfl | h₂
  · exact .inr (.inl rfl)
  · exact .inr (.inr h₂)
  · exact .inl h₁
  · exact hM.linear _ _ h₁ _ h₂

/-- What holds at a world first held at some world on the way down to it. -/
theorem first [Finite κ] (hM : M.IsTree) (h : P w) :
    ∃ v, (v = w ∨ M.sees v w) ∧ P v ∧ ∀ u, M.sees u v → ¬P u := by
  have : IsTrans κ M.sees := ⟨fun x y z hxy hyz => hM.trans x y hxy z hyz⟩
  have : Std.Irrefl M.sees := ⟨hM.irrefl⟩
  obtain ⟨v, ⟨hv, hPv⟩, hmin⟩ := (Finite.wellFounded_of_trans_of_irrefl M.sees).has_min
    {v | (v = w ∨ M.sees v w) ∧ P v} ⟨w, .inl rfl, h⟩
  refine ⟨v, hv, hPv, fun u hu hPu => hmin u ⟨.inr ?_, hPu⟩ hu⟩
  exact hv.elim (· ▸ hu) (hM.trans u v hu w)

theorem before_trans (hM : M.IsTree) (hQ : ∀ v w, M.sees v w → Q v → Q w)
    (hR : ∀ v w, M.sees v w → R v → R w)
    (h₁ : M.before (· ≤ ·) P Q p q w) (h₂ : M.before (· ≤ ·) Q R q r w) :
    M.before (· ≤ ·) P R p r w := by
  obtain ⟨v₁, hv₁, hP₁, h₁⟩ := h₁
  obtain ⟨v₂, hv₂, hQ₂, h₂⟩ := h₂
  refine ⟨v₁, hv₁, hP₁, fun hR₁ => ?_⟩
  rcases comparable hM hv₁ hv₂ with h | rfl | h
  · exact absurd hR₁ ((h₂ (hR v₁ v₂ h hR₁)).1 v₁ h).2
  · exact ⟨fun u hu => ⟨((h₁ hQ₂).1 u hu).1, ((h₂ hR₁).1 u hu).2⟩, (h₁ hQ₂).2.trans (h₂ hR₁).2⟩
  · exact absurd hQ₂ ((h₁ (hQ v₂ v₁ h hQ₂)).1 v₂ h).2

theorem before_strict (hM : M.IsTree) (hP : ∀ v w, M.sees v w → P v → P w)
    (hQ : ∀ v w, M.sees v w → Q v → Q w) :
    M.before (· < ·) P Q p q w ↔ M.before (· ≤ ·) P Q p q w ∧ ¬M.before (· ≤ ·) Q P q p w := by
  constructor
  · rintro ⟨v, hv, hPv, h⟩
    refine ⟨⟨v, hv, hPv, fun hQv => ⟨(h hQv).1, (h hQv).2.le⟩⟩, ?_⟩
    rintro ⟨v', hv', hQv', h'⟩
    rcases comparable hM hv hv' with hs | rfl | hs
    · exact ((h' (hP v v' hs hPv)).1 v hs).2 hPv
    · exact absurd (h hQv').2 (h' hPv).2.not_gt
    · exact ((h (hQ v' v hs hQv')).1 v' hs).2 hQv'
  · rintro ⟨⟨v, hv, hPv, h⟩, hn⟩
    refine ⟨v, hv, hPv, fun hQv => ⟨(h hQv).1, ?_⟩⟩
    by_contra hlt
    exact hn ⟨v, hv, hQv, fun _ => ⟨fun u hu => ⟨((h hQv).1 u hu).2, ((h hQv).1 u hu).1⟩,
      Nat.le_of_not_lt hlt⟩⟩

theorem before_total [Finite κ] (hM : M.IsTree) (h : P w ∨ Q w) :
    M.before (· ≤ ·) P Q p q w ∨ M.before (· < ·) Q P q p w := by
  by_cases hPw : P w
  · by_cases hQw : Q w
    · obtain ⟨a, ha, hPa, fa⟩ := first hM hPw
      obtain ⟨b, hb, hQb, fb⟩ := first hM hQw
      rcases comparable hM ha hb with hs | rfl | hs
      · exact .inl ⟨a, ha, hPa, fun hQa => absurd hQa (fb a hs)⟩
      · by_cases hle : p a ≤ q a
        · exact .inl ⟨a, ha, hPa, fun _ => ⟨fun u hu => ⟨fa u hu, fb u hu⟩, hle⟩⟩
        · exact .inr ⟨a, ha, hQb, fun _ => ⟨fun u hu => ⟨fb u hu, fa u hu⟩, Nat.lt_of_not_le hle⟩⟩
      · exact .inr ⟨b, hb, hQb, fun hPb => absurd hPb (fa b hs)⟩
    · exact .inl ⟨w, .inl rfl, hPw, fun hQ => absurd hQ hQw⟩
  · exact .inr ⟨w, .inl rfl, h.resolve_left hPw, fun hP => absurd hP hPw⟩

end before

/-- A boxed formula that holds at a world holds at every world it sees. -/
theorem box_persists {M : KripkeModel κ} (hM : M.IsTree) (A : Tableau.Formula) :
    ∀ v w, M.sees v w → (∀ u, M.sees v u → M.Sat A u) → ∀ u, M.sees w u → M.Sat A u :=
  fun v w hvw h u hwu => h u (hM.trans v w hvw u hwu)

/-! ### Soundness -/

section sound

open _root_.Model.World

variable [Nonempty κ]

/-- The model as a Kripke model of GL's language with the comparisons as letters, each holding
where the comparison does. -/
def kripke : _root_.Model κ Atom where
  Rel' := M.sees
  Val' w
    | .letter a => M.letter w a
    | .prec A B => M.Sat (.prec A B) w
    | .preceq A B => M.Sat (.preceq A B) w

theorem forces_pl (A : Tableau.Formula) (w : κ) : w ⊩[M.kripke] A.pl ↔ M.Sat A w := by
  induction A generalizing w with
  | atom a => rfl
  | bot => rfl
  | neg A ih => simp only [Formula.pl, forces_neg, NotForces, ih, Sat]
  | and A B ihA ihB => simp only [Formula.pl, forces_and, ihA, ihB, Sat]
  | or A B ihA ihB => simp only [Formula.pl, forces_or, ihA, ihB, Sat]
  | imp A B ihA ihB => simp only [Formula.pl, Forces, ihA, ihB, Sat]
  | iff A B ihA ihB => simp only [Formula.pl, forces_iff, ihA, ihB, Sat]
  | box A ih => simp only [Formula.pl, forces_box, ih, Sat]; rfl
  | dia A ih => simp only [Formula.pl, forces_dia, ih, Sat]; rfl
  | prec A B => rfl
  | preceq A B => rfl

variable {M}

theorem sound_axiom [Finite κ] (hM : M.IsTree) {A} (h : Axiom A) (w : κ) : w ⊩[M.kripke] A := by
  cases h with
  | prec_persists A B => exact fun h v hv => before_persists hM h hv
  | preceq_persists A B => exact fun h v hv => before_persists hM h hv
  | witnessed A B =>
    exact fun h => (M.forces_pl (.box A) w).mpr (before_left (box_persists hM A) h)
  | trans A B C =>
    rw [Forces, forces_and]
    exact fun h => before_trans hM (box_persists hM B) (box_persists hM C) h.1 h.2
  | strict A B =>
    rw [forces_iff, forces_and, forces_neg]
    exact before_strict hM (box_persists hM A) (box_persists hM B)
  | total A B =>
    rw [Forces, forces_or, forces_or]
    exact fun h => before_total hM
      (h.imp (M.forces_pl (.box A) w).mp (M.forces_pl (.box B) w).mp)

/-- R⁻ is sound in a finite tree: its theorems hold at every world. -/
theorem sound [Finite κ] (hM : M.IsTree) {A} (h : A ∈ LogicRMinus) : ∀ w : κ, w ⊩[M.kripke] A := by
  have : M.kripke.IsFiniteGL :=
    { trans := fun x y z hxy hyz => hM.trans x y hxy z hyz, irrefl := hM.irrefl }
  induction h with
  | gl h => exact LogicGL.iff_forces.mp h M.kripke
  | ax h => exact sound_axiom hM h
  | mdp _ _ ih₁ ih₂ => exact fun w => ih₁ w (ih₂ w)
  | nec _ ih => exact fun w v _ => ih v

/-- A sentence that fails at a world of a finite tree is not a theorem of R⁻. -/
theorem not_mem [Finite κ] (hM : M.IsTree) {A : Tableau.Formula} (w : κ) (h : ¬M.Sat A w) :
    A.pl ∉ LogicRMinus :=
  fun hA => h ((M.forces_pl A w).mp (sound hM hA w))

end sound

end KripkeModel

/-! ### What the check works out is what holds -/

namespace Countermodel

open KripkeModel

variable {n : ℕ} (m : Countermodel n)

/-- The model that the check asks about: a world sees the worlds that it has below it. -/
def model : KripkeModel (Fin n) where
  sees i j := j ∈ m.below[i]
  letter i a := m.letter i a = true
  rank := m.rank

theorem box_iff (a : Vector Bool n) (i : Fin n) :
    (m.box a)[i] = true ↔ ∀ j, m.model.sees i j → a[j] = true := by
  simp [box, model]

theorem dia_iff (a : Vector Bool n) (i : Fin n) :
    (m.dia a)[i] = true ↔ ∃ j, m.model.sees i j ∧ a[j] = true := by
  simp [dia, model]

/-- The worlds a world has above it are those that have it below. -/
def Converse : Prop := ∀ i j : Fin n, i ∈ m.above[j] ↔ j ∈ m.below[i]

variable {m}

theorem compare_iff (hm : m.Converse) (lt : ℕ → ℕ → Bool) (p q : Vector Bool n) (rp rq : Fin n → ℕ)
    (w : Fin n) :
    (m.compare lt p q rp rq)[w] = true ↔
      m.model.before (fun x y => lt x y = true) (fun v => p[v] = true) (fun v => q[v] = true) rp rq w := by
  simp only [compare, before, model, Fin.getElem_fin, Vector.getElem_ofFn, List.any_eq_true,
    List.mem_cons, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true, Fin.eta]
  refine exists_congr fun v => ?_
  have hv (u : Fin n) : u ∈ m.above[v.val] ↔ v ∈ m.below[u.val] := hm u v
  have hw : v ∈ m.above[w.val] ↔ w ∈ m.below[v.val] := hm v w
  grind

theorem truth_iff (hm : m.Converse) (A : Tableau.Formula) :
    ∀ i : Fin n, (m.truth A)[i] = true ↔ m.model.Sat A i := by
  induction A with
  | atom a => intro i; simp [truth, Sat, model]
  | bot => intro i; simp [truth, Sat]
  | neg A ih => intro i; simp [truth, Sat, ← ih]
  | and A B ihA ihB => intro i; simp [truth, Sat, ← ihA, ← ihB]
  | or A B ihA ihB => intro i; simp [truth, Sat, ← ihA, ← ihB]
  | imp A B ihA ihB => intro i; simp [truth, Sat, ← ihA, ← ihB]; grind
  | iff A B ihA ihB => intro i; simp [truth, Sat, ← ihA, ← ihB]
  | box A ih => intro i; simp only [truth, Sat, box_iff, ih]
  | dia A ih => intro i; simp only [truth, Sat, dia_iff, ih]
  | prec A B ihA ihB =>
    intro i
    simp only [truth, Sat, compare_iff hm, box_iff, ihA, ihB, decide_eq_true_eq]
    rfl
  | preceq A B ihA ihB =>
    intro i
    simp only [truth, Sat, compare_iff hm, box_iff, ihA, ihB, decide_eq_true_eq]
    rfl

/-- A world sees the worlds that it is on the way down to. -/
theorem sees_of (ws : Array World) (i j : Fin ws.size) :
    (Countermodel.of ws).model.sees i j ↔ ((ways ws).getD i [] ++ [i.val]) <+: (ways ws).getD j [] := by
  simp [Countermodel.of, model]

theorem of_converse (ws : Array World) : (Countermodel.of ws).Converse := by
  intro i j
  simp [Countermodel.of]

/-- The model of an open branch is a tree: the ways down to its worlds are what make it one,
whatever they are. -/
theorem of_isTree (ws : Array World) : (Countermodel.of ws).model.IsTree where
  trans x y hxy z hyz := by
    rw [sees_of] at *
    exact hxy.trans ((List.prefix_append _ _).trans hyz)
  irrefl x h := by
    rw [sees_of] at h
    have := h.length_le
    simp at this
  linear x z hxz y hyz := by
    simp only [sees_of] at *
    rcases List.prefix_or_prefix_of_prefix hxz hyz with h | h <;>
      rcases List.prefix_concat_iff.mp h with h | h
    · exact .inr (.inl (Fin.ext (by simpa using (List.append_inj' h rfl).2)))
    · exact .inl h
    · exact .inr (.inl (Fin.ext (by simpa using (List.append_inj' h rfl).2.symm)))
    · exact .inr (.inr h)

end Countermodel

/-- A sentence that fails at the first world of the model of an open branch is not a theorem
of R⁻. -/
theorem refuted_sound {ws : Array World} {A : Tableau.Formula} (h : refuted ws A = true) :
    A.pl ∉ LogicRMinus := by
  unfold refuted at h
  split at h
  · rename_i hpos
    have : Nonempty (Fin ws.size) := ⟨⟨0, hpos⟩⟩
    have : Finite (Fin ws.size) := Finite.of_fintype _
    refine KripkeModel.not_mem (Countermodel.of_isTree ws) ⟨0, hpos⟩ fun hA => ?_
    rw [← Countermodel.truth_iff (Countermodel.of_converse ws)] at hA
    simp [hA] at h
  · simp at h

end Tableau
