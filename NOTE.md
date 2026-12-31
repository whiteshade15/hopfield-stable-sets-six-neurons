# Exact sets of stable states of small Hopfield networks

**Cyrus White (whiteshade15)**. 30 December 2026. Not refereed.

*AI disclosure.* The proof, the programs and this text were produced by an AI assistant (Claude, by Anthropic) at the author's request, and re-checked by separate instances of the same assistant acting as reviewers. No human has checked the proof or refereed this note.

## 1. The question

A network has n neurons with values s_i = ±1, real biases h_i and real weights w_ij with w_ii = 0. The field of neuron i is f_i(s) = h_i + Σ_j w_ij s_j. A state s is **stable** if s_i f_i(s) > 0 for every i. The network is **symmetric** (a Hopfield network) if w_ij = w_ji. The stable states are then the strict local maxima of the quadratic function Σ_{i<j} w_ij s_i s_j + Σ_i h_i s_i on the cube, and every quadratic function on the cube has this form up to a constant. In the study of fitness landscapes these are the peaks of a landscape with pairwise interactions only.

Let S be a set of states.

- S is **storable** if some network makes every state of S stable; other stable states are allowed.
- S is **exactly realizable** if some network has S as its set of stable states.

Which sets are storable or exactly realizable, with symmetric weights and with general weights? We count classes under the 2^n n! symmetries of the cube (permuting neurons, changing the sign of neurons). They preserve stability and the symmetry of the weights.

*Ties.* A state outside S must have a neuron with s_i f_i ≤ 0. One can also ask for s_i f_i < 0. For n ≤ 6 the answer is the same for non-empty S: the realizations given here satisfy the stronger condition, and the impossibility proofs use only the weaker one.

*The empty set.* For n ≥ 2 general weights can have no stable state: take h = 0, w_01 = 1, w_10 = −1, other weights 0. A symmetric network always has a global maximum, so it has no stable state only when ties occur, for example with all weights zero. We consider non-empty S from now on.

## 2. Results

**Theorem 1** (computer-assisted)**.** The numbers of classes of non-empty sets are:

| n | storable, general | storable, symmetric | exact, general | exact, symmetric |
|---|---|---|---|---|
| 2 | 2 | 2 | 2 | 2 |
| 3 | 4 | 4 | 4 | 4 |
| 4 | 13 | 13 | 13 | 13 |
| 5 | 82 | 82 | 81 | 81 |
| 6 | 6,540 | 6,540 | 6,513 | 6,511 |

The file `classes.txt` lists them with integer weights. (For n = 1 the only class is a single state, realized by h_0 = ±1.)

**Theorem 2** (computer-assisted)**.** For n ≤ 5, a non-empty set is exactly realizable with general weights if and only if it is with symmetric weights. For n = 6 this fails for exactly two classes, those of {4, 11, 14, 19, 21, 24, 32} and {7, 10, 12, 17, 18, 29, 33, 34}.

Here a state is written as the integer whose bit i is 1 when s_i = +1.

**Theorem 3.** For n ≤ 6 every storable set is storable with symmetric weights (computer-assisted). For n = 7 this fails: S₇ = {2, 20, 23, 36, 41, 70, 97, 106} is exactly the set of stable states of an asymmetric network, and no symmetric network stores it.

**Remark** (from Spink)**.** A network has at most C(n, ⌊n/2⌋) stable states, even with general weights. For symmetric weights this is Theorem 1 of [S]. Its proof goes through a combinatorial statement, Theorem 3 of [S], which allows a different set S_i for each coordinate and so covers general weights as well. Take S_i = {j ≠ i : w_ij > 0}. If B and C are stable, s_i(B) = 1, s_i(C) = −1 and B∆S_i ⊇ C∆S_i, then f_i(B) ≤ f_i(C), which contradicts f_i(B) > 0 > f_i(C).

## 3. Proofs

**The seven-neuron example.** Suppose all states of S₇ are stable. Add the inequality s_0 f_0(s) > 0 over the states 20, 23, 41, 106. The bias and all weights cancel except w_06, and the sum reads −2 w_06 > 0. Add s_6 f_6(s) > 0 over the states 2, 36, 70, 97. Everything cancels except w_60, and the sum reads 2 w_60 > 0. So w_06 < 0 < w_60, which is impossible with symmetric weights. The file `example7.json` gives an integer asymmetric network whose stable states are exactly S₇. `verify7.py` checks both facts. ∎

**Completeness of the list.** A non-empty subset of a storable set is storable. Two stable states are never neighbours: they would give neuron i the same field and opposite signs. So every storable set with k+1 states is S ∪ {y}, where S is storable with k states and y is not a neighbour of a state of S. The list is therefore complete if it contains the class of a single state and if, for each S in it and each such y, the set S ∪ {y} is in the list or is not storable. `verify.py` checks this in all cases (62,981 of them are extensions in the list and 91,736 are not, for n = 6).

With general weights the neurons are independent. S is storable if and only if, for each i, the states of S with s_i = 1 and those with s_i = −1 can be strictly separated by a hyperplane in the other coordinates. To show that S ∪ {y} is not storable, the program finds a neuron i and a point that is a convex combination of both sides, with rational coefficients.

**Realizations.** The integer weights are checked in integer arithmetic, on all states.

**Impossibility of exact realization.** For each state x outside S, some neuron must satisfy −x_i f_i(x) ≥ 0. This is automatic for the neighbours of S. For the other states the program branches on i. Each branch ends with a nonnegative combination of the inequalities that is identically zero and has a positive weight on a strict inequality of S. The 27 classes marked `none` for n = 6, and the one for n = 5, are excluded with general weights, hence also with symmetric ones. The two classes marked `asym` are excluded with symmetric weights. ∎

A floating-point linear programming solver suggests the certificates. Each of them is then recomputed and checked in rational arithmetic; if this fails, the program stops with an error.

## 4. Verification

- `brute4.cpp` goes through all 104⁴ quadruples of threshold functions of three variables, that is, all networks with four neurons, general weights and no ties. It finds 556 non-empty sets, the total size of the 13 classes.
- `independent/` was written by a reviewing agent. It counts the storable sets by Burnside's formula, without the canonical form and the linear programs of `verify.py`, and finds the same numbers of classes for n = 2, …, 6, and 185,294,712 storable sets for n = 6. This count uses lists of threshold functions generated with bounded integer weights; their sizes, 4, 14, 104, 1,882 and 94,572 for one to five variables, agree with the known numbers (OEIS A000609). A second program in the same directory checks again all weights and, with its own exact simplex method, the 30 classes that are not exactly realizable with symmetric weights. The 91,736 excluded extensions are confirmed only through the equality of the counts.
- For n = 4, [C] reports a single fitness graph with six peaks that is compatible with pairwise interactions. We also find one class with six states.

## 5. Weakest points

- The programs and the independent check were written by instances of the same AI assistant. The seven-neuron example and the complete lists for n = 2 to 5 are formalized in Lean 4 with Mathlib (directory `lean/`). The case n = 6 is not.
- *Earlier work.* We searched arXiv, OpenAlex, OEIS, GitHub and the web on 30 December 2026, also under the names of quadratic pseudo-Boolean functions, fitness landscapes and Boolean threshold networks, and found no earlier list. The closest work we found is [CKS]. It calls the class of a set of peaks under the same symmetries a *peak pattern*. Without any restriction on the interactions, there are 2, 5, 20, 287 and 519,194 peak patterns for n = 2, …, 6 ([CKS, Table 1], from [O]); our lists say which of them occur with pairwise interactions only: 2, 4, 13, 81 and 6,511. For n = 3 the list is close to known results: [CKS] lists the five patterns, and by [C] the one with four peaks needs a higher-order interaction. We could not open the thesis [O]. It may contain part of the case n = 4, so we make no claim of novelty for n ≤ 4. On Zenodo the search was incomplete: three direct queries were answered (Hopfield networks with stable states; threshold networks with fixed points; epistasis and peaks on hypercubes) and gave nothing relevant, the site refused the others (local maxima of quadratic functions; symmetric and asymmetric Hopfield networks), and for these we only used web and OpenAlex searches. This does not prove that there is none. The literature on fitness landscapes is large, and we have not read the published version of [S], nor more than the abstract of [GGY]. According to its abstract, [GGY] computes, for large and strongly diluted networks, the typical fraction of couplings with a given degree of symmetry that store a given set of patterns.
- We do not know whether eight is the smallest number of states for which symmetry prevents storage with seven neurons.

## References

- [C] K. Crona, M. Luo, *Higher order epistasis and fitness peaks*, arXiv:1708.02063.
- [CKS] K. Crona, J. Krug, M. Srivastava, *Geometry of fitness landscapes: peaks, shapes and universal positive epistasis*, arXiv:2105.08469.
- [GGY] E. Gardner, H. Gutfreund, I. Yekutieli, *The phase space of interactions in neural networks with definite symmetry*, J. Phys. A 22 (1989), doi:10.1088/0305-4470/22/12/005. Abstract only.
- [O] D. Oros, *Hypercubes, peak patterns and universal positive epistasis*, Master's thesis, Universität zu Köln (2022), http://kups.ub.uni-koeln.de/id/eprint/63386. Not read.
- [S] H. Spink, *Local maxima of quadratic Boolean functions*, arXiv:1310.1570; published version doi:10.1017/S0963548315000322.
