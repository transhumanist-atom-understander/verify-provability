import RVerify.Check
import ProvabilityLogic.Logic.GL.Basic

/-!
# R⁻, as GL with assumptions

Guaspari and Solovay's R⁻ is GL in a language with the witness comparisons `□A ≺ □B` and
`□A ≼ □B`, with axioms for them. `ProvabilityLogic` has GL, and its language has no
comparisons. So here a comparison is a sentence letter of that language, one for each pair of
formulas, the axioms for comparisons are sentences of it, and a theorem of R⁻ is what GL's
theorems and those axioms give by modus ponens and necessitation: `LogicRMinus`. That is R⁻ as
Guaspari and Solovay define it (*Rosser sentences*, 1979), and as de Jongh does (*A
simplification of a completeness proof of Guaspari and Solovay*, 1987), since GL's own axioms
and rules take a comparison as they take any sentence.

What follows in GL from theorems of R⁻ is a theorem of R⁻, `of_gl`, and what holds in every
finite model of GL follows in GL: so the theorems that the tableau rules for comparisons rest
on are each had from the axioms by a look at GL's models, which `grind` takes.
-/

namespace Tableau

/-- A sentence letter of R⁻ as a sentence of GL: a letter of the tableau's sentences, or a
comparison, `□A ≺ □B` or `□A ≼ □B`. -/
inductive Atom
  | letter (a : String)
  | prec (A B : Tableau.Formula)
  | preceq (A B : Tableau.Formula)
  deriving DecidableEq

/-- `A` as a formula of `ProvabilityLogic`, whose `¬ ∧ ∨ ↔ ◇` are abbreviations, with each
comparison a sentence letter. -/
def Formula.pl : Tableau.Formula → _root_.Formula Atom
  | .atom a => .atom (.letter a)
  | .bot => .bot
  | .neg A => .neg A.pl
  | .and A B => .and A.pl B.pl
  | .or A B => .or A.pl B.pl
  | .imp A B => .imp A.pl B.pl
  | .iff A B => .iff A.pl B.pl
  | .box A => .box A.pl
  | .dia A => .dia A.pl
  | .prec A B => .atom (.prec A B)
  | .preceq A B => .atom (.preceq A B)

/-- The axioms of R⁻ for comparisons. A comparison that holds is provable, as a boxed formula
is in GL; `□A ≼ □B` holds only if `□A` does; `≼` is transitive, `≺` is its strict part, and of
two boxed formulas, one of which holds, one is before the other. -/
inductive Axiom : _root_.Formula Atom → Prop
  | prec_persists (A B) : Axiom (#(.prec A B) 🡒 □#(.prec A B))
  | preceq_persists (A B) : Axiom (#(.preceq A B) 🡒 □#(.preceq A B))
  | witnessed (A B) : Axiom (#(.preceq A B) 🡒 □A.pl)
  | trans (A B C) : Axiom ((#(.preceq A B) ⋏ #(.preceq B C)) 🡒 #(.preceq A C))
  | strict (A B) : Axiom (#(.prec A B) 🡘 (#(.preceq A B) ⋏ ∼#(.preceq B A)))
  | total (A B) : Axiom ((□A.pl ⋎ □B.pl) 🡒 (#(.preceq A B) ⋎ #(.prec B A)))

/-- R⁻: the theorems of GL, with comparisons for letters, and the axioms for comparisons,
closed under modus ponens and necessitation. -/
inductive LogicRMinus : Logic Atom
  | gl {A} : A ∈ LogicGL → LogicRMinus A
  | ax {A} : Axiom A → LogicRMinus A
  | mdp {A B} : LogicRMinus (A 🡒 B) → LogicRMinus A → LogicRMinus B
  | nec {A} : LogicRMinus A → LogicRMinus (□A)

namespace LogicRMinus

open _root_.Model.World

/-- What holds at a world of a finite model of GL whenever the theorems `Xs` of R⁻ do is a
theorem of R⁻: it follows from them in GL. -/
theorem of_gl {C : _root_.Formula Atom} (Xs : List {X : _root_.Formula Atom // X ∈ LogicRMinus})
    (hC : ∀ (κ : Type) [Nonempty κ] (M : _root_.Model κ Atom) [M.IsFiniteGL] (w : M.World),
      (∀ X ∈ Xs, w ⊩[M] X.1) → w ⊩[M] C) : C ∈ LogicRMinus := by
  induction Xs generalizing C with
  | nil =>
    refine gl (LogicGL.iff_forces.mpr ?_)
    intro κ _ M _ w
    exact hC κ M w (by simp)
  | cons X Xs ih =>
    refine mdp (ih ?_) X.2
    intro κ _ M _ w h hX
    exact hC κ M w fun Y hY => by
      rcases List.mem_cons.mp hY with rfl | hY
      exacts [hX, h Y hY]

/-- What holds at a world of a finite model of GL whenever the theorems `Xs` of R⁻ hold there
and at every world it sees is a theorem of R⁻: `□X` is a theorem for each `X` of them. -/
theorem of_gl_boxed {C : _root_.Formula Atom} (Xs : List (_root_.Formula Atom))
    (hXs : ∀ X ∈ Xs, X ∈ LogicRMinus)
    (hC : ∀ (κ : Type) [Nonempty κ] (M : _root_.Model κ Atom) [M.IsFiniteGL] (w : M.World),
      (∀ X ∈ Xs, w ⊩[M] X ∧ w ⊩[M] □X) → w ⊩[M] C) : C ∈ LogicRMinus := by
  induction Xs generalizing C with
  | nil =>
    refine gl (LogicGL.iff_forces.mpr ?_)
    intro κ _ M _ w
    exact hC κ M w (by simp)
  | cons X Xs ih =>
    have hX := hXs X (by simp)
    refine mdp (mdp (ih (fun Y hY => hXs Y (by simp [hY])) ?_) hX) (nec hX)
    intro κ _ M _ w h hX hbX
    exact hC κ M w fun Y hY => by
      rcases List.mem_cons.mp hY with rfl | hY
      exacts [⟨hX, hbX⟩, h Y hY]

/-- `□A ≺ □B → □A` -/
theorem witnessed (A B : Tableau.Formula) : (#(.prec A B) 🡒 □A.pl) ∈ LogicRMinus := by
  refine of_gl [⟨_, ax (.strict A B)⟩, ⟨_, ax (.witnessed A B)⟩] ?_
  intro κ _ M _ w h
  simp [Forces] at h ⊢
  grind

/-- `¬□A ∨ □A ≺ □B ∨ □B ≼ □A`: where `□A ≺ □B` fails, `□A` does, or `□B ≼ □A` holds. -/
theorem fails_prec (A B : Tableau.Formula) : (∼□A.pl ⋎ (#(.prec A B) ⋎ #(.preceq B A))) ∈ LogicRMinus := by
  refine of_gl [⟨_, ax (.total B A)⟩] ?_
  intro κ _ M _ w h
  simp [Forces] at h ⊢
  grind

/-- `◇(□A ≺ □B) → □A ≺ □B ∨ ¬□B`: a comparison that holds at a world seen holds here, unless
its second formula doesn't. -/
theorem started_prec (A B : Tableau.Formula) :
    (◇#(.prec A B) 🡒 (#(.prec A B) ⋎ ∼□B.pl)) ∈ LogicRMinus := by
  refine of_gl [⟨_, ax (.total B A)⟩, ⟨_, ax (.preceq_persists B A)⟩, ⟨_, nec (ax (.strict A B))⟩] ?_
  intro κ _ M _ w h
  simp [Forces] at h ⊢
  grind

/-- `¬□A ∨ □A ≼ □B ∨ □B ≺ □A` -/
theorem fails_preceq (A B : Tableau.Formula) : (∼□A.pl ⋎ (#(.preceq A B) ⋎ #(.prec B A))) ∈ LogicRMinus := by
  refine of_gl [⟨_, ax (.total A B)⟩] ?_
  intro κ _ M _ w h
  simp [Forces] at h ⊢
  grind

/-- `◇(□A ≼ □B) → □A ≼ □B ∨ ¬□B` -/
theorem started_preceq (A B : Tableau.Formula) :
    (◇#(.preceq A B) 🡒 (#(.preceq A B) ⋎ ∼□B.pl)) ∈ LogicRMinus := by
  refine of_gl [⟨_, ax (.total A B)⟩, ⟨_, ax (.prec_persists B A)⟩, ⟨_, nec (ax (.strict B A))⟩] ?_
  intro κ _ M _ w h
  simp [Forces] at h ⊢
  grind

/-- `□Z ≺ □X` and a comparison of `□X` with `□Y`, strict or not, give `□Z ≺ □Y`. -/
theorem prec_trans (Z X Y : Tableau.Formula) (c : Atom) (hc : c = .prec X Y ∨ c = .preceq X Y) :
    (#(.prec Z X) 🡒 #c 🡒 #(.prec Z Y)) ∈ LogicRMinus := by
  refine of_gl [⟨_, ax (.strict Z X)⟩, ⟨_, ax (.trans Z X Y)⟩, ⟨_, ax (.trans X Y Z)⟩,
    ⟨_, ax (.strict Z Y)⟩, ⟨_, ax (.strict X Y)⟩] ?_
  intro κ _ M _ w h
  rcases hc with rfl | rfl <;> simp [Forces] at h ⊢ <;> grind

end LogicRMinus

/-! ### Circles of comparisons -/

/-- `c₁ → c₂ → ... → D`, for the formulas `cs`. -/
def assuming : List Tableau.Formula → _root_.Formula Atom → _root_.Formula Atom
  | [], D => D
  | c :: cs, D => c.pl 🡒 assuming cs D

open LogicRMinus _root_.Model.World in
/-- Comparisons that lead from `□X` to `□Y` take `□Z ≺ □X` to `□Z ≺ □Y`: what follows from
that follows from them and `□Z ≺ □X`. -/
theorem leads_provable (cs : List Tableau.Formula) (X Y : Tableau.Formula) (h : leads cs X Y) (Z D) :
    (#(.prec Z X) 🡒 (#(.prec Z Y) 🡒 D) 🡒 assuming cs D) ∈ LogicRMinus := by
  induction cs generalizing X with
  | nil =>
    obtain rfl : X = Y := by simpa [leads] using h
    refine of_gl [] ?_
    intro κ _ M _ w h
    simp only [assuming, Forces]
    grind
  | cons c cs ih =>
    have step (A B : Tableau.Formula) (a : Atom) (ha : a = .prec A B ∨ a = .preceq A B)
        (hA : A = X) (hB : leads cs B Y) :
        (#(.prec Z X) 🡒 (#(.prec Z Y) 🡒 D) 🡒 #a 🡒 assuming cs D) ∈ LogicRMinus := by
      refine of_gl [⟨_, ih _ hB⟩, ⟨_, prec_trans Z X B a (hA ▸ ha)⟩] ?_
      intro κ _ M _ w h
      simp [Forces] at h ⊢
      grind
    cases c with
    | prec A B => simp only [leads, Bool.and_eq_true, decide_eq_true_eq] at h; exact step A B _ (.inl rfl) h.1 h.2
    | preceq A B => simp only [leads, Bool.and_eq_true, decide_eq_true_eq] at h; exact step A B _ (.inr rfl) h.1 h.2
    | _ => simp [leads] at h

open LogicRMinus _root_.Model.World in
/-- No comparisons go round in a circle from a strict one: `□A ≺ □B` and comparisons that lead
from `□B` back to `□A` are refutable together. -/
theorem circle_provable (A B : Tableau.Formula) (cs : List Tableau.Formula) (h : leads cs B A) :
    assuming (.prec A B :: cs) ⊥ ∈ LogicRMinus := by
  refine of_gl [⟨_, leads_provable cs B A h A ⊥⟩, ⟨_, ax (.strict A A)⟩] ?_
  intro κ _ M _ w h
  simp [assuming, Formula.pl, Forces] at h ⊢
  grind

end Tableau
