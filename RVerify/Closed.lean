import RVerify.Logic

/-!
# A closed tableau is a proof

A branch of a tableau says something of a model: `A, i` that `A` holds at the world named `i`,
and `irj` that `i` sees `j`. In a finite model of GL each rule, applied to a branch that is
true of the model, gives a branch that is, or two of which one is: the rule for `¬□B, i` with
the last world seen from `i` where `B` fails, where `□B` holds, as GL's models have one. A
closed branch is true of no model. So a tree that passes `Tree.proves` for `A` shows that `¬A`
holds in no finite model of GL, and `A` is a theorem of GL, which is complete for them.

That is so of a sentence of GL. The rules for comparisons are not true of every model of GL,
where a comparison is a sentence letter: each rests on a theorem of R⁻, `□A ≺ □B, i ⟹ □A, i`
on `□A ≺ □B → □A`. So a tree with such rules shows that `A` holds at a world of a finite model
of GL if those theorems, `Tree.lemmas`, hold there and at every world it sees, and what
follows in GL from theorems of R⁻ is a theorem of R⁻.
-/

namespace Tableau

open _root_.Model.World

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
in a circle: that they can't all hold. -/
def circular (cs : List Tableau.Formula) : List (_root_.Formula Atom) :=
  if circle cs then [assuming cs ⊥] else []

/-- The theorems of R⁻ that the rules applied in the tree rest on: those for each line a rule
was applied to and each line a rule that doesn't branch gave, and for each circle a branch
closed on. -/
def Tree.lemmas : Tree → List (_root_.Formula Atom)
  | .step l new t => l.lemmas ++ new.flatMap Line.lemmas ++ t.lemmas
  | .split l _ t₁ _ t₂ => l.lemmas ++ t₁.lemmas ++ t₂.lemmas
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

theorem circular_provable (cs : List Tableau.Formula) : ∀ B ∈ circular cs, B ∈ LogicRMinus := by
  intro B hB
  unfold circular at hB
  split at hB
  · obtain rfl := List.mem_singleton.mp hB
    rename_i h
    unfold circle at h
    split at h
    · exact circle_provable _ _ _ h
    · simp at h
  · simp at hB

theorem Tree.lemmas_provable (t : Tree) : ∀ B ∈ t.lemmas, B ∈ LogicRMinus := by
  induction t with
  | step l new t ih =>
    intro B hB
    simp only [Tree.lemmas, List.mem_append, List.mem_flatMap] at hB
    rcases hB with (hB | ⟨m, -, hB⟩) | hB
    exacts [l.lemmas_provable B hB, m.lemmas_provable B hB, ih B hB]
  | split l n₁ t₁ n₂ t₂ ih₁ ih₂ =>
    intro B hB
    simp only [Tree.lemmas, List.mem_append] at hB
    rcases hB with (hB | hB) | hB
    exacts [l.lemmas_provable B hB, ih₁ B hB, ih₂ B hB]
  | cycle i cs => exact circular_provable cs
  | closed => simp [Tree.lemmas]
  | exhausted => simp [Tree.lemmas]

/-! A tree with no rule for comparisons assumes nothing. -/

theorem Formula.lemmas_eq_nil {X : Tableau.Formula} (h : X.compares = false) : X.lemmas = [] := by
  unfold Formula.compares at h
  unfold Formula.lemmas
  split <;> simp_all

theorem Line.lemmas_eq_nil {l : Line} (h : l.compares = false) : l.lemmas = [] := by
  cases l with
  | fml _ X => exact Formula.lemmas_eq_nil h
  | rel => rfl

theorem Tree.lemmas_eq_nil {t : Tree} (h : t.compares = false) : t.lemmas = [] := by
  induction t with
  | step l new t ih =>
    simp only [Tree.compares, Bool.or_eq_false_iff, List.any_eq_false] at h
    simp only [Tree.lemmas, List.append_eq_nil_iff, List.flatMap_eq_nil_iff]
    exact ⟨⟨Line.lemmas_eq_nil h.1.1, fun m hm => Line.lemmas_eq_nil (by simpa using h.1.2 m hm)⟩, ih h.2⟩
  | split l n₁ t₁ n₂ t₂ ih₁ ih₂ =>
    simp only [Tree.compares, Bool.or_eq_false_iff] at h
    simp only [Tree.lemmas, List.append_eq_nil_iff]
    exact ⟨⟨Line.lemmas_eq_nil h.1.1, ih₁ h.1.2⟩, ih₂ h.2⟩
  | cycle => simp [Tree.compares] at h
  | closed => rfl
  | exhausted => rfl

/-! ### What a rule gives is true where what it is applied to is -/

section rules

variable {κ : Type} [Nonempty κ] {M : _root_.Model κ Atom}

theorem Formula.here_sound (A : Tableau.Formula) (w : M.World) (hK : ∀ X ∈ A.lemmas, w ⊩[M] X)
    (h : w ⊩[M] A.pl) : ∀ X ∈ A.here, w ⊩[M] X.pl := by
  unfold Formula.here
  split <;> simp_all [Formula.lemmas, Formula.pl] <;> grind

theorem Formula.down_sound (A : Tableau.Formula) (w v : M.World) (hwv : w ≺ v)
    (hK : ∀ X ∈ A.lemmas, w ⊩[M] X) (h : w ⊩[M] A.pl) : ∀ X ∈ A.down, v ⊩[M] X.pl := by
  unfold Formula.down
  split
  · simp_all [Formula.pl]; grind
  · unfold Formula.persists
    split <;> simp_all [Formula.lemmas, Formula.pl] <;> grind

theorem Formula.up_sound (A : Tableau.Formula) (k w : M.World) (hkw : k ≺ w)
    (hK : ∀ X ∈ A.lemmas, k ⊩[M] X) (h : w ⊩[M] A.pl) : ∀ X ∈ A.up, k ⊩[M] X.pl := by
  unfold Formula.up
  split <;> simp_all [Formula.lemmas, Formula.pl] <;> grind

theorem Formula.alternatives_sound (A : Tableau.Formula) (w : M.World) (hK : ∀ X ∈ A.lemmas, w ⊩[M] X)
    (h : w ⊩[M] A.pl) {X₁ X₂ : List Tableau.Formula} (hA : A.alternatives = some (X₁, X₂)) :
    (∀ X ∈ X₁, w ⊩[M] X.pl) ∨ (∀ X ∈ X₂, w ⊩[M] X.pl) := by
  unfold Formula.alternatives at hA
  split at hA <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hA
  all_goals obtain ⟨rfl, rfl⟩ := hA
  all_goals simp_all [Formula.lemmas, Formula.pl]
  all_goals grind

/-- What the line says of the model, with its worlds named by `f`. -/
def Line.holds (M : _root_.Model κ Atom) (f : ℕ → M.World) : Line → Prop
  | .fml i A => f i ⊩[M] A.pl
  | .rel i j => f i ≺ f j

theorem follows_sound [IsTrans _ M.Rel] {b : Std.HashSet Line} {f : ℕ → M.World}
    (hb : ∀ l, b.contains l = true → l.holds M f) {l m : Line} (hl : b.contains l = true)
    (hK : ∀ i, ∀ X ∈ l.lemmas ++ m.lemmas, f i ⊩[M] X) (h : follows b l m = true) : m.holds M f := by
  have hl := hb l hl
  cases l with
  | fml i A =>
    cases m with
    | fml j X =>
      simp only [follows, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at h
      have hKi (k : ℕ) : ∀ Y ∈ A.lemmas, f k ⊩[M] Y := fun Y hY => hK k Y (by simp [Line.lemmas, hY])
      rcases h with (⟨rfl, hX⟩ | ⟨hr, hX⟩) | ⟨hr, hX⟩
      · exact A.here_sound (f i) (hKi i) hl X hX
      · exact A.down_sound (f i) (f j) (hb _ hr) (hKi i) hl X hX
      · exact A.up_sound (f j) (f i) (hb _ hr) (hKi j) hl X hX
    | rel => simp [follows] at h
  | rel i j =>
    cases m with
    | fml k X =>
      simp only [follows, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
      obtain ⟨rfl, hX | ⟨hp, hX⟩⟩ := h
      · exact (hb _ hX) _ hl
      · refine X.down_sound (f i) (f k) hl (fun Y hY => hK i Y (by simp [Line.lemmas, hY])) (hb _ hX) X ?_
        simp [Formula.down]
        cases X <;> simp_all [Formula.persists]
    | rel k k' =>
      simp only [follows, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨rfl, hr⟩ | ⟨rfl, hr⟩
      · exact _root_.trans (hb _ hr) hl
      · exact _root_.trans hl (hb _ hr)

/-- A world seen where something holds: there is a last. -/
theorem last [M.IsFiniteGL] (P : M.World → Prop) {x : M.World} (h : ∃ y, x ≺ y ∧ P y) :
    ∃ y, x ≺ y ∧ P y ∧ ∀ z, y ≺ z → ¬P z := by
  obtain ⟨y, ⟨hxy, hy⟩, hmax⟩ := M.terminalOf {y | x ≺ y ∧ P y} h
  exact ⟨y, hxy, hy, fun z hz hPz => hmax z ⟨_root_.trans hxy hz, hPz⟩ hz⟩

theorem Line.within_mono {l : Line} {n : ℕ} (h : l.within n = true) : l.within (n + 1) = true := by
  cases l <;> simp_all [Line.within] <;> omega

/-- A line of worlds before `n` says the same whatever `n` names. -/
theorem Line.holds_update {l : Line} {n : ℕ} (h : l.within n = true) (f : ℕ → M.World) (y : M.World) :
    l.holds M (Function.update f n y) ↔ l.holds M f := by
  cases l with
  | fml i A =>
    have : i ≠ n := by simp [Line.within] at h; omega
    simp [Line.holds, Function.update_of_ne this]
  | rel i j =>
    have : i ≠ n ∧ j ≠ n := by simp [Line.within] at h; omega
    simp [Line.holds, Function.update_of_ne this.1, Function.update_of_ne this.2]

/-- The rule for `¬□B, i` and the rule for `◇B, i`: the world they start can be named `n`. -/
theorem Line.starts_sound [M.IsFiniteGL] {l : Line} {n : ℕ} {new : List Line} (hs : l.starts n = some new)
    {f : ℕ → M.World} (hn : l.within n = true) (hl : l.holds M f) :
    ∃ y, (∃ i, f i ≺ y) ∧ ∀ m ∈ new, m.within (n + 1) = true ∧ m.holds M (Function.update f n y) := by
  unfold Line.starts at hs
  split at hs
  · rename_i i B
    obtain rfl := Option.some.inj hs
    have hi : i ≠ n := by simp [Line.within] at hn; omega
    obtain ⟨y, hiy, hy, hlast⟩ := last (fun y => y ⊮[M] B.pl) (x := f i) (not_forces_box.mp (forces_neg.mp hl))
    refine ⟨y, ⟨i, hiy⟩, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Line.within,
      Line.holds, Function.update_self, Function.update_of_ne hi, Formula.pl]
    simp [Line.within] at hn
    refine ⟨⟨by simp; omega, hiy⟩, ⟨by simp, by grind⟩, by simp, fun z hz => ?_⟩
    exact not_not.mp (hlast z hz)
  · rename_i i B
    obtain rfl := Option.some.inj hs
    have hi : i ≠ n := by simp [Line.within] at hn; omega
    obtain ⟨y, hiy, hy, hlast⟩ := last (fun y => y ⊩[M] B.pl) (x := f i) (forces_dia.mp hl)
    refine ⟨y, ⟨i, hiy⟩, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Line.within,
      Line.holds, Function.update_self, Function.update_of_ne hi, Formula.pl]
    simp [Line.within] at hn
    refine ⟨⟨by simp; omega, hiy⟩, ⟨by simp, hy⟩, by simp, fun z hz => ?_⟩
    have := hlast z hz
    grind
  · simp at hs

theorem assuming_forces {w : M.World} {D : _root_.Formula Atom} :
    ∀ cs : List Tableau.Formula, w ⊩[M] assuming cs D → (∀ c ∈ cs, w ⊩[M] c.pl) → w ⊩[M] D
  | [], h, _ => h
  | c :: cs, h, hcs => assuming_forces cs (h (hcs c (by simp))) fun c' hc' => hcs c' (by simp [hc'])

end rules

/-! ### Soundness -/

/-- A branch that is true of a finite model of GL, at whose worlds the theorems that the tree
assumes hold, and at every world they see, is not closed by the tree. -/
theorem Tree.refutes_sound {κ : Type} [Nonempty κ] {M : _root_.Model κ Atom} [M.IsFiniteGL] (t : Tree) :
    ∀ (b : Std.HashSet Line) (n : ℕ) (f : ℕ → M.World),
      (∀ i, ∀ X ∈ t.lemmas, f i ⊩[M] X ∧ f i ⊩[M] □X) →
      (∀ l, b.contains l = true → l.within n = true ∧ l.holds M f) →
      t.refutes b n = true → False := by
  induction t with
  | step l new t ih =>
    intro b n f hK hb h
    simp only [Tree.refutes, Bool.and_eq_true] at h
    obtain ⟨hl, h⟩ := h
    have hKt (i : ℕ) : ∀ X ∈ t.lemmas, f i ⊩[M] X ∧ f i ⊩[M] □X :=
      fun X hX => hK i X (by simp [Tree.lemmas, hX])
    split at h
    · rename_i hs
      obtain ⟨y, ⟨i, hiy⟩, hnew⟩ := Line.starts_sound hs (hb l hl).1 (hb l hl).2
      refine ih (b.insertMany new) (n + 1) (Function.update f n y) (fun j X hX => ?_) (fun m hm => ?_) h
      · by_cases hj : j = n
        · subst hj
          rw [Function.update_self]
          exact ⟨(hKt i X hX).2 y hiy, fun z hz => (hKt i X hX).2 z (_root_.trans hiy hz)⟩
        · rw [Function.update_of_ne hj]
          exact hKt j X hX
      · rw [Std.HashSet.contains_insertMany_list, Bool.or_eq_true] at hm
        rcases hm with hm | hm
        · exact ⟨Line.within_mono (hb m hm).1, (Line.holds_update (hb m hm).1 f y).mpr (hb m hm).2⟩
        · exact hnew m (List.contains_iff_mem.mp hm)
    · simp only [Bool.and_eq_true, List.all_eq_true] at h
      refine ih (b.insertMany new) n f hKt (fun m hm => ?_) h.2
      rw [Std.HashSet.contains_insertMany_list, Bool.or_eq_true] at hm
      rcases hm with hm | hm
      · exact hb m hm
      · have hm := List.contains_iff_mem.mp hm
        refine ⟨(h.1 m hm).1, follows_sound (fun l hl => (hb l hl).2) hl (fun i X hX => ?_) (h.1 m hm).2⟩
        refine (hK i X ?_).1
        simp only [Tree.lemmas, List.mem_append, List.mem_flatMap] at hX ⊢
        exact hX.elim (fun h => .inl (.inl h)) fun h => .inl (.inr ⟨m, hm, h⟩)
  | split l n₁ t₁ n₂ t₂ ih₁ ih₂ =>
    intro b n f hK hb h
    cases l with
    | rel => simp [Tree.refutes] at h
    | fml i A =>
      simp only [Tree.refutes, Bool.and_eq_true] at h
      obtain ⟨hl, h⟩ := h
      split at h
      · rename_i X₁ X₂ hA
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨⟨rfl, rfl⟩, h₁⟩, h₂⟩ := h
        have hi := hb _ hl
        have added (Xs : List Tableau.Formula) (hXs : ∀ X ∈ Xs, f i ⊩[M] X.pl) :
            ∀ m, (b.insertMany (Xs.map (Line.fml i))).contains m = true → m.within n = true ∧ m.holds M f := by
          intro m hm
          rw [Std.HashSet.contains_insertMany_list, Bool.or_eq_true] at hm
          rcases hm with hm | hm
          · exact hb m hm
          · obtain ⟨X, hX, rfl⟩ := List.mem_map.mp (List.contains_iff_mem.mp hm)
            exact ⟨hi.1, hXs X hX⟩
        rcases A.alternatives_sound (f i) (fun X hX => (hK i X (by simp [Tree.lemmas, Line.lemmas, hX])).1)
          hi.2 hA with hX | hX
        · exact ih₁ _ n f (fun j X hX => hK j X (by simp [Tree.lemmas, hX])) (added X₁ hX) h₁
        · exact ih₂ _ n f (fun j X hX => hK j X (by simp [Tree.lemmas, hX])) (added X₂ hX) h₂
      · simp at h
  | closed i A =>
    intro b n f hK hb h
    simp only [Tree.refutes, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    have hA := (hb _ h.1).2
    rcases h.2 with rfl | hn
    · exact hA
    · have := (hb _ hn).2
      simp only [Line.holds, Formula.pl] at hA this
      grind
  | cycle i cs =>
    intro b n f hK hb h
    simp only [Tree.refutes, Bool.and_eq_true, List.all_eq_true] at h
    have := (hK i (assuming cs ⊥) (by simp [Tree.lemmas, circular, h.2])).1
    exact assuming_forces cs this fun c hc => (hb _ (h.1 c hc)).2
  | exhausted => simp [Tree.refutes]

/-- The sentence of a closed tableau holds at a world of a finite model of GL where the
theorems that the tableau assumes hold, and at every world it sees. -/
theorem Tree.proves_forces {t : Tree} {A : Tableau.Formula} (h : t.proves A = true) (κ : Type) [Nonempty κ]
    (M : _root_.Model κ Atom) [M.IsFiniteGL] (w : M.World) (hK : ∀ X ∈ t.lemmas, w ⊩[M] X ∧ w ⊩[M] □X) :
    w ⊩[M] A.pl := by
  by_contra hA
  simp only [Tree.proves, Bool.and_eq_true] at h
  refine t.refutes_sound _ 1 (fun _ => w) (fun _ => hK) (fun l hl => ?_) h.1
  obtain rfl : Line.fml 0 (.neg A) = l := by simpa using hl
  exact ⟨by simp [Line.within], forces_neg.mpr hA⟩

/-- The sentence of a closed tableau is a theorem of R⁻. -/
theorem Tree.proves_rminus {t : Tree} {A : Tableau.Formula} (h : t.proves A = true) : A.pl ∈ LogicRMinus :=
  LogicRMinus.of_gl_boxed t.lemmas t.lemmas_provable (Tree.proves_forces h)

/-- The sentence of a closed tableau is a theorem of GL, if it is a sentence of GL. -/
theorem Tree.proves_gl {t : Tree} {A : Tableau.Formula} (h : t.proves A = true) (hA : A.isGL = true) :
    A.pl ∈ LogicGL := by
  have hc : t.compares = false := by
    simp only [Tree.proves, hA, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact h.2
  have ht : t.lemmas = [] := Tree.lemmas_eq_nil hc
  refine LogicGL.iff_forces.mpr ?_
  intro κ _ M _ w
  exact Tree.proves_forces h κ M w (by simp [ht])

end Tableau
