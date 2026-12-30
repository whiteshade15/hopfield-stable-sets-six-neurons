# Exact sets of stable states of small Hopfield networks

Which sets of states can be *exactly* the set of stable states of a Hopfield network with n binary neurons (symmetric weights, zero diagonal, free thresholds)? Equivalently: which sets of vertices of the n-cube are exactly the strict local maxima of a quadratic function? This repository gives the complete answer for **n ≤ 6**, up to the symmetries of the cube, and compares it with networks whose weights need not be symmetric.

**Author:** Cyrus White (whiteshade15). **Read first:** [NOTE.md](NOTE.md).

> **AI disclosure.** The proof, the programs and the texts were produced by an AI assistant (Claude, by Anthropic) at the author's request, and re-checked by separate instances of the same assistant acting as reviewers. No human has checked the proof or refereed this work.

## Result

Number of classes of non-empty sets:

| neurons | exact, symmetric weights | exact, general weights | storable (either kind) |
|---|---|---|---|
| 2 | 2 | 2 | 2 |
| 3 | 4 | 4 | 4 |
| 4 | 13 | 13 | 13 |
| 5 | 81 | 81 | 82 |
| **6** | **6,511** | **6,513** | **6,540** |

*Storable* means that all states of the set can be stable together, other stable states being allowed.

- Up to five neurons, symmetric weights realize every non-empty set that general weights realize. With six neurons they miss exactly two classes.
- For storage, symmetry costs nothing up to six neurons. With seven neurons we give eight states that are exactly the stable states of an asymmetric network and that no symmetric network can store. The proof is a few lines.

The maximum number of stable states, C(n, ⌊n/2⌋), was already known (H. Spink, arXiv:1310.1570). The same proof covers general weights. To our knowledge the lists for n = 5 and 6 and the comparison are new; the closest earlier work and the limits of our search are in NOTE.md, section 5.

## The list: `classes.txt`

One line per storable class: `n mask status biases | i:j:weight ...`

- A state is an integer x: bit i is 1 if neuron i is +1. `mask` is the integer whose bit x is 1 if the state x is in the set.
- `sym`: the given symmetric network (w_ij = w_ji, only i < j written) has exactly this set of stable states.
- `asym`: the given network does, with w_ij the effect of j on i; no symmetric network does.
- `none`: no network has exactly this set. The given symmetric weights make all its states stable, together with others.

`storable_not_exact.txt` gives symmetric weights that store the two `asym` classes. `example7.json` is the example with seven neurons.

## Reproduce

Linux, g++, Python 3 with `numpy` and `scipy` (tried with g++ 13.3, Python 3.13, numpy 2.5, scipy 1.18).

```
bash run_all.sh > out.txt && diff out.txt expected_output.txt
bash independent/run.sh > out2.txt && diff out2.txt independent/expected_output.txt
```

The first command verifies everything in the tables in about four minutes on four cores. The second is an independent check and takes about two minutes. Random numbers, with fixed seeds, are used for sanity checks and to help the solver find certificates; every certificate is then checked exactly.

## Files

- `verify.py`: verification of the list for a given n. `verify7.py`: the example with seven neurons. `brute4.cpp`: exhaustive check for n = 4.
- `enumerate.cpp`: the program that first produced the storable sets. The verification does not use it. Usage: `g++ -O2 -pthread enumerate.cpp -o enumerate && ./enumerate 6 > masks6.txt`. The weights were then found with the solver z3; those scripts are not included, and the weights are only checked here.
- `independent/`: a second check, of a different design, written by a reviewing agent. Its comments and output are in French.

## Licence

Apache License 2.0, see [LICENSE](LICENSE) and [NOTICE](NOTICE).

Corrections and pointers to earlier work are welcome: please open an issue.
