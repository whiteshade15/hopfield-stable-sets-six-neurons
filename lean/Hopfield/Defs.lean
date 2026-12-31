import Mathlib

/-!
# Exact sets of stable states of small Hopfield networks: definitions

A state of `n` neurons is an integer `x < 2^n`; neuron `i` is `+1` if bit `i` of `x` is 1, else `-1`.
-/

open Finset

namespace Hopfield

/-- States of `n` neurons with values `±1`, coded by integers. -/
abbrev State (n : ℕ) := Fin (2 ^ n)

/-- The value `±1` of neuron `i` in the state `x`. -/
def spin {n : ℕ} (x : State n) (i : Fin n) : ℝ := if x.val.testBit i then 1 else -1

/-- A network: real biases, real weights, no self-connection. -/
structure Network (n : ℕ) where
  h : Fin n → ℝ
  w : Fin n → Fin n → ℝ
  diag : ∀ i, w i i = 0

variable {n : ℕ}

/-- The field of neuron `i` in the state `x`. -/
def Network.field (N : Network n) (x : State n) (i : Fin n) : ℝ :=
  N.h i + ∑ j, N.w i j * spin x j

/-- `x` is (strictly) stable. -/
def Network.Stable (N : Network n) (x : State n) : Prop :=
  ∀ i, 0 < spin x i * N.field x i

/-- Hopfield networks: symmetric weights. -/
def Network.Symmetric (N : Network n) : Prop := ∀ i j, N.w i j = N.w j i

/-- Every state that is not stable has a strictly unstable neuron. -/
def Network.NoTie (N : Network n) : Prop :=
  ∀ x, ¬ N.Stable x → ∃ i, spin x i * N.field x i < 0

/-- All states of `S` are stable in some network; other stable states are allowed. -/
def Storable (S : Finset (State n)) : Prop := ∃ N : Network n, ∀ x ∈ S, N.Stable x

/-- The same with symmetric weights. -/
def SymStorable (S : Finset (State n)) : Prop :=
  ∃ N : Network n, N.Symmetric ∧ ∀ x ∈ S, N.Stable x

/-- `S` is exactly the set of stable states of some network. -/
def Exact (S : Finset (State n)) : Prop := ∃ N : Network n, ∀ x, N.Stable x ↔ x ∈ S

/-- The same with symmetric weights. -/
def SymExact (S : Finset (State n)) : Prop :=
  ∃ N : Network n, N.Symmetric ∧ ∀ x, N.Stable x ↔ x ∈ S

/-- The same with symmetric weights and no ties. -/
def SymExactNoTie (S : Finset (State n)) : Prop :=
  ∃ N : Network n, N.Symmetric ∧ N.NoTie ∧ ∀ x, N.Stable x ↔ x ∈ S

theorem ofBits_lt (g : Fin n → Bool) : Nat.ofBits g < 2 ^ n := Nat.ofBits_lt_two_pow g

/-- The symmetry of the cube that permutes the neurons by `p` and changes the signs given by `f`:
bit `i` of the image is bit `p i` of `x`, reversed if `f i`. -/
def act (p : Fin n → Fin n) (f : Fin n → Bool) (x : State n) : State n :=
  ⟨Nat.ofBits fun i => (x.val.testBit (p i) ^^ f i), ofBits_lt _⟩

/-- `S` and `T` differ by a permutation of the neurons and sign changes. -/
def Equivalent (S T : Finset (State n)) : Prop :=
  ∃ (p : Fin n → Fin n) (f : Fin n → Bool), Function.Bijective p ∧ T = S.image (act p f)

/-- The set of states coded by a bit mask: `x` belongs to it if bit `x` of `m` is 1. -/
def ofMask (n m : ℕ) : Finset (State n) := univ.filter fun x => m.testBit x.val

end Hopfield
