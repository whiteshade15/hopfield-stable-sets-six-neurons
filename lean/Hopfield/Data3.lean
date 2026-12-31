import Hopfield.Classify

/-! Data for 3 neurons, written by gen.py. Nothing here is trusted: the kernel checks it. -/

namespace Hopfield

def line3_0 : Line := (1, [-1, -1, -1], [[0, 0, 0], [0, 0, 0], [0, 0, 0]])
def line3_1 : Line := (6, [0, 0, -1], [[0, -1, 0], [-1, 0, 0], [0, 0, 0]])
def line3_2 : Line := (24, [0, -1, 0], [[0, 1, 0], [1, 0, -1], [0, -1, 0]])
def line3_3 : Line := (22, [-1, -1, -1], [[0, -1, -1], [-1, 0, -1], [-1, -1, 0]])

/-- One set per class, as a mask, with integer biases and symmetric weights that realize it exactly. -/
def lines3 : List Line := [
  line3_0, line3_1, line3_2, line3_3]

open Row in
def row3_0 : ℕ × List Row :=
  (1, [
    bad (0, [], []),
    bad (0, [1], [0]),
    bad (1, [2], [0]),
    move 6 [0, 1, 2] 1,
    bad (2, [4], [0]),
    move 6 [0, 2, 1] 1,
    move 6 [2, 0, 1] 2,
    move 24 [0, 1, 2] 3])

open Row in
def row3_1 : ℕ × List Row :=
  (6, [
    bad (0, [1], [0]),
    bad (0, [], []),
    bad (0, [], []),
    bad (0, [3], [2]),
    move 22 [0, 1, 2] 0,
    bad (2, [5], [1]),
    bad (2, [6], [2]),
    move 22 [0, 1, 2] 3])

open Row in
def row3_2 : ℕ × List Row :=
  (24, [
    bad (2, [4], [0]),
    bad (1, [3], [1]),
    bad (0, [3], [2]),
    bad (0, [], []),
    bad (0, [], []),
    bad (0, [5], [4]),
    bad (1, [6], [4]),
    bad (2, [7], [3])])

open Row in
def row3_3 : ℕ × List Row :=
  (22, [
    bad (0, [1], [0]),
    bad (0, [], []),
    bad (0, [], []),
    bad (0, [3], [2]),
    bad (0, [], []),
    bad (0, [5], [4]),
    bad (1, [6], [4]),
    bad (0, [1, 7], [2, 4])])

/-- For each listed set and each state: what happens when the state is added. -/
def table3 : List (ℕ × List Row) := [
  row3_0, row3_1, row3_2, row3_3]

end Hopfield
