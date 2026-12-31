import Hopfield.Check

/-! # Seven neurons: a set that needs asymmetric weights -/

open Finset
namespace Hopfield

/-- The eight states of the example. -/
def S7 : Finset (State 7) := {2, 20, 23, 36, 41, 70, 97, 106}

def H7 : List ℤ := [-1, 1, 3, -2, -2, 0, -3]

def W7 : List (List ℤ) :=
  [[0, 1, -3, -2, 4, 4, -2], [1, 0, -2, 2, 1, -4, 2], [-2, -3, 0, 1, 3, -2, 1],
   [1, 2, 0, 0, 0, 3, -1], [0, 0, 1, 0, 0, -1, -1], [0, -1, 0, 1, -1, 0, 0],
   [2, 3, 1, -1, -3, 2, 0]]

/-- The eight states are exactly the stable states of the network `H7`, `W7`. There are no ties. -/
theorem S7_exact : (ofLists 7 H7 W7).NoTie ∧ ∀ x, (ofLists 7 H7 W7).Stable x ↔ x ∈ S7 := by
  have e : ofMask 7 (S7.sum fun x => 2 ^ x.val) = S7 := by decide +kernel
  rw [← e]
  exact exactB_spec (by decide +kernel)

/-- In every network that stores the eight states, `w 0 6 < 0 < w 6 0`. -/
theorem S7_weights (N : Network 7) (hN : ∀ x ∈ S7, N.Stable x) : N.w 0 6 < 0 ∧ 0 < N.w 6 0 := by
  have a := hN 20 (by decide) 0
  have b := hN 23 (by decide) 0
  have c := hN 41 (by decide) 0
  have d := hN 106 (by decide) 0
  have e := hN 2 (by decide) 6
  have f := hN 36 (by decide) 6
  have g := hN 70 (by decide) 6
  have h := hN 97 (by decide) 6
  have d0 := N.diag 0
  have d6 := N.diag 6
  simp [Network.field, spin, Fin.sum_univ_succ, Nat.testBit, Nat.shiftRight_eq_div_pow] at a b c d e f g h
  constructor <;> linarith

/-- The set is the exact set of stable states of a network, but no network with symmetric weights
stores it, even with other stable states. -/
theorem seven_neurons : Exact S7 ∧ ¬ SymStorable S7 := by
  refine ⟨⟨_, S7_exact.2⟩, ?_⟩
  rintro ⟨N, hs, hN⟩
  have h := S7_weights N hN
  rw [hs 0 6] at h
  exact lt_asymm h.1 h.2

end Hopfield
