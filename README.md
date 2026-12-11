# verify-provability

Lean checks what a tableau of
[decide-provability](https://github.com/transhumanist-atom-understander/decide-provability)
shows, with [`ProvabilityLogic`](https://github.com/FormalizedFormalLogic/ProvabilityLogic):
that its sentence is in `LogicGL` if it closed, by the derivation it is in the labelled
sequent calculus `G3KGL`, and that it is not if a branch stayed open, by the finite Kripke
countermodel the branch describes. It is a Lean library, `GLVerify`, that the Python package
`rtableau` of
[wrap-provability](https://github.com/transhumanist-atom-understander/wrap-provability) uses;
use it from there. It depends on `decide-provability` and on `ProvabilityLogic`, hence on
Mathlib, which is why it is a project of its own: the decider builds in seconds without it.

    $ lake exe cache get   # Mathlib's prebuilt artifacts
    $ lake build           # then Foundation and ProvabilityLogic, from source: slow, once

It is for sentences of GL as `ProvabilityLogic` has it. The decider's tableaux are also of
sentences with witness comparisons, `□A ≺ □B`, and with boxes of several systems, `□₁A`, and
of those nothing is verified here: the check fails for a sentence that has either.

`decide-provability` is required at `main`, and `lake-manifest.json` is not committed, so a
fresh checkout builds against the decider's latest commit; an older checkout moves to it with
`lake update decide-provability`. As `lake update` raises this project's toolchain to the newest
of its dependencies', the decider's must be no newer than Mathlib's. `ProvabilityLogic` is
pinned to a commit in the lakefile, and with it Mathlib.

The wrapper has Lean read a file in this project: the Lean file `t.lean` that the decider
gives for a tableau, with its header changed to `import GLVerify` and
`theorem proof : t.verdict := t.verified` added. Lean's kernel evaluates the tableau's
certificate, and the theorem is rejected if the rules were misapplied. That is

    $ lake env lean t.lean

which takes a couple of seconds, most of it importing Mathlib. The proof rests on Lean's three
axioms and nothing else, as `#print axioms proof` says.

## Files

- `GLVerify.lean`: a tableau as a derivation in `G3KGL`, an open branch as a countermodel, and
  the theorem `Tableau.verified` that Lean's kernel proves by evaluating them.
