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

What a tableau `t` shows is `t.verdict`, and `t.verified` is that it is so:

    t.tree.isClosed = true ↔ t.sentence.pl ∈ t.sentence.logic

`t.sentence.pl` is the sentence as a formula of `ProvabilityLogic`, and its logic is `LogicGL`
if it has no comparison and `Tableau.LogicRMinus` if it has. And `tableau% "A"` is the tableau
that the decision procedure builds for the sentence `A`: the decider's library is part of this
one, and Lean runs it as it elaborates the term. So this proves what the tableau of
`□p ≺ □q → □p` shows, with no file of the tableau, and as the tableau is closed, that the
sentence is a theorem of R⁻:

    import RVerify

    noncomputable def t : Tableau := tableau% "□p ≺ □q → □p"

    theorem proof : t.verdict := t.verified

    example : t.sentence.pl ∈ Tableau.LogicRMinus := proof.mp (by decide)

Nothing here is trusted but the definition of R⁻. The derivation and the model are built from
the tableau by functions that Lean's kernel evaluates, and a tableau whose rules were not
applied as they should be has neither; the decider is not trusted to build the tableau that it
should, since whatever it builds is checked.

## What the kernel evaluates

The kernel has to find out that there is a derivation or a model, and not what it is: the
certificate of a tableau is an `Option`, and `verified` asks only whether it is `some`. So the
proofs in it are never evaluated, and neither are the sequents, which are finite sets of
`ProvabilityLogic`'s. What is evaluated is the bookkeeping that says a rule applies: that a
formula is in a sequent, and that a world is new to it.

The kernel is slow to compare formulas, up to a millisecond for two of them, and a sequent has
many. So `check` takes each sequent with a `Shadow`: search trees of what the sequent is known
to have, each formula under a number worked out from it, and a bound on its worlds, with
proofs that what is in the trees is in the sequent and that its worlds are below the bound. A
formula is looked for by its number, and compared only with what has that number, and a world
at or past the bound is new. The theorems of R⁻ that a tableau assumes are told apart by their
numbers alone: were two to have the same number, one would not be assumed, and a tableau that
needed it would be rejected, which is the worst that a number can do.

A long branch is a deep calculation, so `verified` raises the limit that the kernel has on
those, `maxRecDepth`, for its own proof.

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
seconds, most of it Mathlib, and has it check the two lines above, of a sentence: the
definition of `t`, by `tableau%`, and the theorem `proof`. Lean's kernel evaluates the
tableau's certificate, and the theorem is rejected if there is none. The same lines check on
their own in this project, in a file that imports `RVerify`, with `lake env lean`.

A tableau can be given as a term instead, as the decider prints it: its Lean file, with the
header changed to `import RVerify` and `theorem proof : t.verdict := t.verified` added, checks
in the same way, and that is how a tableau written or changed by hand is checked. But Lean is
far slower to read a large term than to build it: a tableau of three thousand lines is built and
checked in a third of a second, and read from its file in a minute.

A small tableau is built and checked in some hundredths of a second, and that of the Parikh
sentence, `⊡(Π ↔ □□Π ≺ □Π) → □Π`, of 46 lines, in a fifth of a second. An open tableau is
checked by one branch, so its size costs little: one of a hundred thousand lines takes ten
seconds, most of them to make a term of it. A closed tableau is checked line by line, and what
costs there is long formulas, many worlds and long branches. The tableau of 133 lines of
`□p → □…□p`, with 32 boxes, takes six seconds, and with 64, a minute; one with a branch of a
thousand lines takes thirteen seconds; and one of 17,000 lines, for three sentences that
comparisons define, takes over a minute.

## Files

- `RVerify/Logic.lean`: R⁻, as GL with the axioms for comparisons, and the theorems of R⁻ that
  the tableau rules for comparisons rest on.
- `RVerify/Derivation.lean`: a closed tableau as a derivation in `G3KGL` from those theorems,
  what is so derived as a theorem of R⁻, and the search trees that a sequent is checked with.
- `RVerify/Countermodel.lean`: the finite trees that are models of R⁻, the soundness of R⁻ in
  them, and an open branch as one.
- `RVerify.lean`: what a tableau shows, `Tableau.verdict`, the theorem `Tableau.verified`, that
  it is so, which Lean's kernel proves by evaluating the derivation or the model, and
  `tableau%`, the tableau of a sentence.
