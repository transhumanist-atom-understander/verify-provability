# verify-provability

Lean checks what a tableau of
[decide-provability](https://github.com/transhumanist-atom-understander/decide-provability)
shows, with [`ProvabilityLogic`](https://github.com/FormalizedFormalLogic/ProvabilityLogic):
that its sentence is a theorem of Guaspari and Solovay's R⁻ if the tableau closed, and that it
is not if a branch stayed open; and of GL, `ProvabilityLogic`'s `LogicGL`, if the sentence has
no witness comparison. It is a Lean library, `RVerify`, that the Python package `rtableau` of
[wrap-provability](https://github.com/transhumanist-atom-understander/wrap-provability) uses;
use it from there. It depends on `decide-provability` and on `ProvabilityLogic`, hence on
Mathlib, which is why it is a project of its own: the decider builds in seconds without it.

## What is proved

`ProvabilityLogic` has GL and not R⁻, so R⁻ is defined here, as GL with assumptions. A
comparison, `□A ≺ □B` or `□A ≼ □B`, is a sentence letter of GL's language, and a theorem of R⁻
is what the theorems of GL and the axioms for comparisons give by modus ponens and
necessitation, `Tableau.LogicRMinus`. The axioms are Guaspari and Solovay's:

    □A ≺ □B → □(□A ≺ □B)        □A ≼ □B → □(□A ≼ □B)
    □A ≼ □B → □A
    □A ≼ □B ∧ □B ≼ □C → □A ≼ □C
    □A ≺ □B ↔ □A ≼ □B ∧ ¬(□B ≼ □A)
    □A ∨ □B → □A ≼ □B ∨ □B ≺ □A

A closed tableau is checked as a derivation. A branch is a sequent of `ProvabilityLogic`'s
labelled calculus `G3KGL` for GL, and each of GL's tableau rules a rule of the calculus, read
upwards. Each rule for comparisons rests on a theorem of R⁻, such as `□A ≺ □B → □A`, and with
that on the left of the sequent it is the calculus's rule for an implication. So the tableau is
a derivation in GL from assumptions: of its sentence at the root, from the theorems of R⁻ that
its rules rest on, each assumed at the root as `B` and as `□B`, which gives it at every world.
The calculus is complete for GL, by `ProvabilityLogic`, so GL proves that the assumptions imply
the sentence, and since each is proved here to be a theorem of R⁻, so is the sentence.

An open tableau is checked by the model that its first open branch describes: a finite tree,
with the letters the branch has at each world, and at each world an order for the boxed
formulas that first hold there, the one the decider finds. R⁻ is proved sound for such models,
whatever their orders, and Lean evaluates the sentence in this one: it fails at the root, so it
is not a theorem.

Nothing here is trusted but the definition of R⁻. The derivation and the model are built from
the tableau by functions that Lean's kernel evaluates, and a tableau whose rules were not
applied as they should be has neither.

## Building

    $ lake exe cache get   # Mathlib's prebuilt artifacts
    $ lake build           # then Foundation and ProvabilityLogic, from source: slow, once

`decide-provability` is required at `main`, and `lake-manifest.json` is not committed, so a
fresh checkout builds against the decider's latest commit; an older checkout moves to it with
`lake update decide-provability`. As `lake update` raises this project's toolchain to the newest
of its dependencies', the decider's must be no newer than Mathlib's. Everything else is pinned
in the lakefile: `ProvabilityLogic` to a commit, and with it Mathlib, and the
[Lean REPL](https://github.com/augustepoiroux/repl)
to the tag for this project's toolchain, so the two move together.

The wrapper runs the REPL in this project, with `RVerify` imported once, which takes some
seconds, most of it Mathlib, and has it evaluate Lean: the tableau that a Lean file `t.lean` of
the decider defines is checked by sending the file with
`theorem proof : t.verdict := t.verified` added. Lean's kernel evaluates the tableau's
certificate, and the theorem is rejected if the rules were misapplied. The same file checks
on its own in this project, after `lake env lean t.lean`, with its header changed to
`import RVerify`. A small tableau is checked in a tenth of a second and one of some hundreds
of lines in some seconds; the kernel's stack is the limit, which a tableau with a very long
branch can pass, and Lean then rejects it for its size.

## Files

- `RVerify/Logic.lean`: R⁻, as GL with the axioms for comparisons, and the theorems of R⁻ that
  the tableau rules for comparisons rest on.
- `RVerify/Derivation.lean`: a closed tableau as a derivation in `G3KGL` from those theorems,
  and what is so derived as a theorem of R⁻.
- `RVerify/Countermodel.lean`: the finite trees that are models of R⁻, the soundness of R⁻ in
  them, and an open branch as one.
- `RVerify.lean`: what a tableau shows, `Tableau.verdict`, and the theorem `Tableau.verified`,
  that it is so, which Lean's kernel proves by evaluating the derivation or the model.
