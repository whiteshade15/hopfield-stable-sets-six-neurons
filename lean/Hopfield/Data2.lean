import Hopfield.Classify

/-! Data for 2 neurons, written by gen.py. Nothing here is trusted: the kernel checks it. -/

namespace Hopfield

def line2_0 : Line := (1, [-1, -1], [[0, 0], [0, 0]])
def line2_1 : Line := (6, [0, 0], [[0, -1], [-1, 0]])

/-- One set per class, as a mask, with integer biases and symmetric weights that realize it exactly. -/
def lines2 : List Line := [
  line2_0, line2_1]

open Row in
def row2_0 : ℕ × List Row :=
  (1, [
    bad (0, [], []),
    bad (0, [1], [0]),
    bad (1, [2], [0]),
    move 6 [0, 1] 1])

open Row in
def row2_1 : ℕ × List Row :=
  (6, [
    bad (0, [1], [0]),
    bad (0, [], []),
    bad (0, [], []),
    bad (0, [3], [2])])

/-- For each listed set and each state: what happens when the state is added. -/
def table2 : List (ℕ × List Row) := [
  row2_0, row2_1]

end Hopfield
