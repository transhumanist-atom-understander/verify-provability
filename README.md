# verify-provability

Says of a sentence whether what its tableau decides is proved: the tableau of
[decide-provability](https://github.com/transhumanist-atom-understander/decide-provability),
for sentences of Guaspari and Solovay's R⁻, which is GL with the witness comparisons `□A ≺ □B`
and `□A ≼ □B`. If the tableau closes, that the sentence is a theorem of R⁻, and of GL,
[`ProvabilityLogic`](https://github.com/FormalizedFormalLogic/ProvabilityLogic)'s `LogicGL`, if
it has no comparison; if a branch stays open, that it is not.

It is a program, `verifier`, that is asked about sentences, as the decider is, and the proof
that what it says is so. The Python package `rtableau` of
[wrap-provability](https://github.com/transhumanist-atom-understander/wrap-provability) runs
it; use it from there:

```python
from rtableau import Verifier

with Verifier("/path/to/verify-provability") as v:
    v.verified("⊡(Π ↔ □□Π ≺ □Π) → □Π")   # True: that it is a theorem of R⁻ is proved
    v.verified("□p → p")                  # True: that it is not a theorem of GL is proved
```

It depends on `decide-provability`, whose procedure it runs, and on `ProvabilityLogic`, hence
on Mathlib, which is why it is a project of its own: the decider builds in seconds without it.

## What is verified

The program computes one function of a sentence, `Tableau.verified`, and one thing is proved
of that function, `Tableau.verified_sound`:

    verified A = true → (closes A = true ↔ A.pl ∈ A.logic)

`closes A` is what the decider answers when asked whether the tableau for `A` closes. `A.pl`
is the sentence as a formula of `ProvabilityLogic`, and `A.logic` is `LogicGL` if `A` has no
comparison and `Tableau.LogicRMinus` if it has. So where `verified` is true, the decider is
right about the sentence, whichever it says.

Nothing is proved of the tableau procedure, which may be anything: `verified` runs it, and
checks what it made.

If the tableau closes, its tree is gone through from the root, with the lines of the branch so
far. Each line must be there by a rule applied to a line above it, with what else the rule
wants on the branch; a rule that starts a world must start a new one; and each branch must end
in a contradiction, or a circle of comparisons, that is on it. A tree that passes is a proof.
A branch says something of a model, that `A` holds at the world it names `i`, or that `i` sees
`j`, and in a finite model of GL each of GL's rules, applied to a branch that is true of the
model, gives a branch that is, or two of which one is: the rule for `¬□B` with the last world
seen where `B` fails, where `□B` holds. A closed branch is true of no model. So the negation
of the sentence holds in no finite model of GL, and GL is complete for those, by
`ProvabilityLogic`: the sentence is a theorem of GL.

`ProvabilityLogic` has GL and not R⁻, so R⁻ is defined here, as GL with assumptions. A
comparison is a sentence letter of GL's language, and a theorem of R⁻ is what the theorems of
GL and the axioms for comparisons give by modus ponens and necessitation, `Tableau.LogicRMinus`.
The axioms are Guaspari and Solovay's:

    □A ≺ □B → □(□A ≺ □B)        □A ≼ □B → □(□A ≼ □B)
    □A ≼ □B → □A
    □A ≼ □B ∧ □B ≼ □C → □A ≼ □C
    □A ≺ □B ↔ □A ≼ □B ∧ ¬(□B ≼ □A)
    □A ∨ □B → □A ≼ □B ∨ □B ≺ □A

The rules for comparisons are not true of every model of GL. Each rests on a theorem of R⁻, as
`□A ≺ □B, i ⟹ □A, i` does on `□A ≺ □B → □A`, and is true of a model where that theorem holds.
So a tree with such rules shows that its sentence holds at a world of a finite model of GL if
the theorems its rules rest on hold there and at every world it sees: GL proves the sentence
from those theorems and their necessitations, and it is a theorem of R⁻. A sentence of GL must
have a tree with no such rule, as its tableau has.

If the tableau doesn't close, its first open branch describes a model: a finite tree, with the
letters the branch has at each world, and at each world an order for the boxed formulas that
first hold there, the one the decider finds. R⁻ is proved sound for such models, whatever
their orders, and what a branch describes is such a model, whatever the branch is. The program
works out where each formula in the sentence holds, and the sentence must fail at the first
world: it is then not a theorem of R⁻, and so not of GL.

## What is trusted

The definition of R⁻ above, and `ProvabilityLogic`'s of GL. Lean's kernel checks the proof of
`verified_sound` when the project is built, and the proof rests on Lean's three axioms and
nothing else. The decider is not trusted to build the tableau that it should, since whatever it
builds is checked.

The program is `verified` as Lean compiles it, and the proof is of `verified` as Lean defines
it. That the two agree is trusted, as it is of anything Lean proves by running a compiled
program: Lean's kernel proves the check right, once, and does not go through the tableau of
each sentence itself.

`verified` is false where the check fails, which says only that the decision was not shown: by
a fault in the decider, or in the check, which is not proved to pass every tableau that the
decider builds. It passes all that it has been given.

## Building

    $ lake exe cache get   # Mathlib's prebuilt artifacts
    $ lake build           # then Foundation and ProvabilityLogic, from source: slow, once

That checks the proof and builds the program, `.lake/build/bin/verifier`, which has none of the
proof in it, and nothing of Mathlib: it is the decider's library and one module of this one.
It reads requests on its input, a line of JSON each, and answers each on a line:

    $ echo '{"ask": "verified", "sentence": "□(□p → p) → □p"}' | .lake/build/bin/verifier
    {"ok":true}

A sentence that doesn't parse is answered with `{"error": ...}`. The program takes two or
three times as long as the decider takes to say whether the tableau closes, since it builds
the tableau twice, once as the decider does and once to check it: a tenth of a millisecond for
a small sentence, and less than a tenth of a second for a tableau of thirty thousand lines.

`decide-provability` is required at `main`, and `lake-manifest.json` is not committed, so a
fresh checkout builds against the decider's latest commit; an older checkout moves to it with
`lake update decide-provability`. As `lake update` raises this project's toolchain to the newest
of its dependencies', the decider's must be no newer than Mathlib's. `ProvabilityLogic` is
pinned to a commit in the lakefile, and with it Mathlib.

## Files

- `RVerify/Check.lean`: the check, `Tableau.verified`, and nothing else: all of the program
  but the reading of requests.
- `Main.lean`: the program.
- `RVerify/Logic.lean`: R⁻, as GL with the axioms for comparisons, and the theorems of R⁻ that
  the tableau rules for comparisons rest on.
- `RVerify/Closed.lean`: a tree that passes the check is a proof of its sentence.
- `RVerify/Countermodel.lean`: the finite trees that are models of R⁻, the soundness of R⁻ in
  them, and the model of an open branch as one, where a sentence that the check says fails
  does.
- `RVerify.lean`: the theorem, `Tableau.verified_sound`.
