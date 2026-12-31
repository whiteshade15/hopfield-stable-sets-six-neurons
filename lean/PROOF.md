# Lean check of the note "Exact sets of stable states of small Hopfield networks"

Cyrus White (whiteshade15), 30 December 2026. Written by an AI assistant (Claude, by Anthropic) at the author's request. No human has checked it.

Lean 4.33.1, Mathlib v4.33.1. Run `lake exe cache get`, `lake build` (about one minute after Mathlib), then `lake env lean Axioms.lean`.
Expected output: `axioms.txt` (only `propext`, `Classical.choice`, `Quot.sound`; no `sorry`, no `native_decide`).

## Proved in Lean

| Note | Lean theorem |
|---|---|
| Theorem 3, seven neurons: S7 is exact, no symmetric network stores it | `seven_neurons`, `S7_exact`, `S7_weights` (Seven.lean) |
| Theorems 1, 2 and 3 for n = 2, 3, 4 (2, 4, 13 classes) | `two_neurons`, `three_neurons`, `four_neurons` (Lists.lean) |
| Theorems 1 and 3 for n = 5, storable sets (82 classes) | `five_neurons_storable` |
| Theorems 1 and 2 for n = 5, exact sets (81 classes) | `five_neurons_exact` |
| The storable class that is not exact, {6, 9, 15, 19, 20, 24} | `extra5_not_exact`, `extra5_eq` |
| The answers do not depend on ties (2 ≤ n ≤ 5, symmetric weights) | `SymExactNoTie` in the same theorems |

`IsClassList P L` says: every set of `L` is nonempty and has `P`; every nonempty set with `P` is the image of a set of `L` under a symmetry of the cube; two different entries of `L` are never related by a symmetry.

## Not in Lean

- n = 6: the 6,540 storable, 6,513 and 6,511 exact classes, the two classes that need asymmetric weights, and the statements of Theorems 2 and 3 and on ties for n = 6.
- The remark from Spink (at most C(n, floor(n/2)) stable states), the remark on the empty set, the case n = 1.
- The numbers of labelled sets (556, and 185,294,712 for n = 6) and everything about earlier work.
- The link with strict local maxima of a quadratic function (section 1 of the note).
- The equality between the Lean lists and `classes.txt` (checked outside Lean).

## Idea of the proof

`Data2.lean` to `Data5.lean` are written by `gen.py` from `classes.txt` (it needs z3 and the path of `classes.txt` in the variable `CLASSES`) and are not trusted. The kernel checks:
1. integer networks with symmetric weights for each class (`lineB`, `storeB`);
2. for each listed set S and each other state y: either S ∪ {y} is the image of a listed set by a given symmetry (`moveB`), or a neuron i and two lists of states of the same length, with i at +1 in the first and at -1 in the second and with equal sums on every other neuron, show that S ∪ {y} is not storable (`certB`, `cert_false`). Induction on the number of states gives completeness (`complete`);
3. the classes are different: the number Σ_x (Σ_{y in S} 100^d(x,y))^4, over all states x, does not change under symmetries and takes different values (`invN`, `distinctB_spec`);
4. for {6, 9, 15, 19, 20, 24}: in every network that makes these six states stable, state 12 is stable too (`forcedB`, `not_exact`).

Most fragile point: the definitions, which a reader must compare with the note: `Defs.lean`, `ofLists` (Check.lean), `IsClassList` and `Line` (Classify.lean), `setsOf` (Lists.lean), `S7` (Seven.lean), and the lists `lines2` to `lines5` and `extra5` (Data files).
