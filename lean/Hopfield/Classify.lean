import Hopfield.Check

/-! Completeness of a list of classes, from a table checked by the kernel. -/

open Finset
namespace Hopfield
variable {n : ℕ}

/-- What happens when one state is added to a listed set: either the result is not storable,
or it is the image of the listed mask `m` under the symmetry given by `p` and `f`. -/
inductive Row
  | bad (c : Cert)
  | move (m : ℕ) (p : List ℕ) (f : ℕ)

def bitsN : ℕ → (ℕ → Bool) → ℕ
  | 0, _ => 0
  | k + 1, g => bitsN k g ||| (bif g k then 2 ^ k else 0)

theorem testBit_bitsN (k : ℕ) (g : ℕ → Bool) (i : ℕ) :
    (bitsN k g).testBit i = (decide (i < k) && g i) := by
  induction k with
  | zero => simp [bitsN]
  | succ k ih =>
    rw [bitsN, Nat.testBit_or, ih]
    rcases lt_trichotomy i k with h | rfl | h
    · have : k ≠ i := by omega
      cases g k <;> simp [h, this, Nat.lt_succ_of_lt h]
    · cases g i <;> simp
    · have h1 : ¬ i < k := by omega
      have h2 : ¬ i < k + 1 := by omega
      have : k ≠ i := by omega
      cases g k <;> simp [h1, h2, this]

def actN (n : ℕ) (p : List ℕ) (f x : ℕ) : ℕ :=
  bitsN n fun i => x.testBit (p.getD i 0) ^^ f.testBit i

/-- The symmetry given by `p` and `f` carries the mask `m` to the mask `t`. -/
def moveB (n m t : ℕ) (p : List ℕ) (f : ℕ) : Bool :=
  allN n (fun i => decide (p.getD i 0 < n)) &&
  allN n (fun k => anyN n fun i => p.getD i 0 == k) &&
  allN (2 ^ n) fun x => m.testBit x == t.testBit (actN n p f x)

theorem moveB_spec {m t : ℕ} {p : List ℕ} {f : ℕ} (h : moveB n m t p f = true) :
    Equivalent (ofMask n m) (ofMask n t) := by
  simp only [moveB, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have h1' : ∀ i : Fin n, p.getD i 0 < n := fun i => of_decide_eq_true (allN_iff.1 h1 i i.isLt)
  let q : Fin n → Fin n := fun i => ⟨p.getD i 0, h1' i⟩
  let e : Fin n → Bool := fun i => f.testBit i
  have hq : Function.Bijective q := by
    rw [← Finite.surjective_iff_bijective]
    intro k
    obtain ⟨i, hi, hk⟩ := anyN_iff.1 (allN_iff.1 h2 k k.isLt)
    exact ⟨⟨i, hi⟩, Fin.ext (beq_iff_eq.1 hk)⟩
  have ha : ∀ x : State n, actN n p f x = (act q e x).val := by
    intro x
    apply Nat.eq_of_testBit_eq
    intro i
    rw [actN, testBit_bitsN]
    by_cases hi : i < n
    · have := bit_act q e x ⟨i, hi⟩
      simp only at this
      rw [this]; simp [hi, q, e]
    · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (act q e x).isLt
        (Nat.pow_le_pow_right (by norm_num) (not_lt.mp hi)))]
      simp [hi]
  have key : ∀ x : State n, x ∈ ofMask n m ↔ act q e x ∈ ofMask n t := fun x => by
    have := beq_iff_eq.1 (allN_iff.1 h3 x.val x.isLt)
    rw [mem_ofMask, mem_ofMask, this, ha]
  refine ⟨q, e, hq, ?_⟩
  obtain ⟨r, d, -, -, h4⟩ := exists_inverse hq e
  ext y
  rw [mem_image]
  constructor
  · intro hy
    exact ⟨act r d y, (key _).2 (by rwa [h4]), h4 y⟩
  · rintro ⟨x, hx, rfl⟩
    exact (key x).1 hx

def rowB (n : ℕ) (masks : List ℕ) (t : ℕ) : Row → Bool
  | .bad c => certB n t c && !c.2.1.isEmpty
  | .move m p f => masks.contains m && moveB n m t p f

/-- The table contains `{0}`, and adding any state to a listed set leads to a listed class
or to a set that is not storable. -/
def tableB (n : ℕ) (table : List (ℕ × List Row)) : Bool :=
  (table.map Prod.fst).contains 1 &&
  table.all fun e => allN (2 ^ n) fun y =>
    e.1.testBit y || rowB n (table.map Prod.fst) (e.1 ||| 2 ^ y) (e.2.getD y (.bad (0, [], [])))

theorem ofMask_insert (m : ℕ) (y : State n) : ofMask n (m ||| 2 ^ y.val) = insert y (ofMask n m) := by
  ext x
  rw [mem_insert, mem_ofMask, mem_ofMask, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow,
    decide_eq_true_eq, Fin.ext_iff, or_comm, eq_comm]

theorem complete {table : List (ℕ × List Row)} (h : tableB n table = true) (S : Finset (State n))
    (hS : S.Nonempty) (hst : Storable S) :
    ∃ m ∈ table.map Prod.fst, Equivalent (ofMask n m) S := by
  simp only [tableB, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  induction S using Finset.induction_on with
  | empty => exact absurd hS (by simp)
  | insert y S hy ih =>
    rcases S.eq_empty_or_nonempty with rfl | hne
    · refine ⟨1, by simpa using h1, id, fun i => y.val.testBit i, Function.bijective_id, ?_⟩
      have h0 : ofMask n 1 = {⟨0, by positivity⟩} := by
        ext x
        rw [mem_ofMask, mem_singleton, Fin.ext_iff, Nat.testBit_one_eq_true_iff_self_eq_zero]
      rw [h0, image_singleton, insert_empty_eq]
      congr 1
      apply state_ext; intro i
      simp [bit_act]
    · obtain ⟨m, hm, p, f, hp, e⟩ := ih hne (by
        obtain ⟨N, hN⟩ := hst
        exact ⟨N, fun x hx => hN x (mem_insert_of_mem hx)⟩)
      obtain ⟨q, d, hq, h3, h4⟩ := exists_inverse hp f
      let z := act q d y
      have hz : act p f z = y := h4 y
      have e2 : Equivalent (ofMask n (m ||| 2 ^ z.val)) (insert y S) :=
        ⟨p, f, hp, by rw [ofMask_insert, image_insert, hz, ← e]⟩
      have hzm : ¬ m.testBit z.val = true := fun c => hy (by
        rw [e, ← hz]; exact mem_image_of_mem _ (mem_ofMask.2 c))
      obtain ⟨⟨m', rs⟩, hr, hr'⟩ := List.mem_map.1 hm
      obtain rfl : m' = m := hr'
      have h5 := allN_iff.1 (h2 _ hr) z.val z.isLt
      rw [Bool.or_eq_true] at h5
      replace h5 := h5.resolve_left hzm
      cases hrow : rs.getD z.val (.bad (0, [], [])) with
      | bad c =>
        simp only [hrow, rowB, Bool.and_eq_true] at h5
        exact absurd (e2.symm.storable hst) (not_storable h5.1 (by simpa using h5.2))
      | move k p' f' =>
        simp only [hrow, rowB, Bool.and_eq_true] at h5
        exact ⟨k, by simpa using h5.1, (moveB_spec h5.2).trans e2⟩

/-! ### Inequivalence -/

/-- Hamming distance. -/
def dist' (x y : State n) : ℕ := ∑ i : Fin n, if x.val.testBit i = y.val.testBit i then 0 else 1

/-- A number that does not change under the symmetries (the first sum is over all states). -/
def invariant (S : Finset (State n)) : ℕ := ∑ x : State n, (∑ y ∈ S, 100 ^ dist' x y) ^ 4

theorem Equivalent.invariant_eq {S T : Finset (State n)} (h : Equivalent S T) :
    invariant T = invariant S := by
  obtain ⟨p, f, hp, rfl⟩ := h
  have hi := act_injective hp f
  have hd : ∀ x y, dist' (act p f x) (act p f y) = dist' x y := fun x y => by
    unfold dist'
    rw [← hp.sum_comp fun i => if x.val.testBit i = y.val.testBit i then 0 else 1]
    refine sum_congr rfl fun i _ => ?_
    simp [bit_act]
  unfold invariant
  rw [← (Finite.injective_iff_bijective.1 hi).sum_comp]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_image fun x _ y _ h => hi h]
  simp [hd]

def sumN : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | k + 1, g => sumN k g + g k

theorem sumN_eq (k : ℕ) (g : ℕ → ℕ) : sumN k g = ∑ j : Fin k, g j := by
  induction k with
  | zero => simp [sumN]
  | succ k ih => rw [Fin.sum_univ_castSucc]; simp [sumN, ih]

def invN (n m : ℕ) : ℕ :=
  sumN (2 ^ n) fun x => (sumN (2 ^ n) fun y => bif m.testBit y then
    100 ^ (sumN n fun i => bif x.testBit i == y.testBit i then 0 else 1) else 0) ^ 4

theorem invN_eq (m : ℕ) : invN n m = invariant (ofMask n m) := by
  have b : ∀ (c : Bool) (u : ℕ), (bif c then u else 0) = if c = true then u else 0 := by
    intro c u; cases c <;> rfl
  have b' : ∀ (c d : Bool), (bif c == d then 0 else 1) = if c = d then 0 else 1 := by decide
  simp only [invN, invariant, ofMask, dist', sumN_eq, b, b', sum_filter]

def distinctB : List ℕ → Bool
  | [] => true
  | a :: L => L.all (fun b => !(a == b)) && distinctB L

theorem distinctB_spec {L : List ℕ} (h : distinctB (L.map (invN n)) = true) :
    L.Pairwise fun a b => ¬ Equivalent (ofMask n a) (ofMask n b) := by
  induction L with
  | nil => exact .nil
  | cons a L ih =>
    simp only [List.map_cons, distinctB, Bool.and_eq_true, List.all_eq_true] at h
    refine .cons (fun b hb e => ?_) (ih h.2)
    have := h.1 _ (List.mem_map_of_mem (f := invN n) hb)
    rw [invN_eq, invN_eq, e.invariant_eq] at this
    simp at this

/-! ### Lists of classes -/

/-- `L` contains exactly one set from each class (under the symmetries of the cube) of nonempty
sets with the property `P`. -/
def IsClassList (P : Finset (State n) → Prop) (L : List (Finset (State n))) : Prop :=
  (∀ S ∈ L, S.Nonempty ∧ P S) ∧ (∀ S, S.Nonempty → P S → ∃ T ∈ L, Equivalent T S) ∧
  L.Pairwise fun S T => ¬ Equivalent S T

/-- A line of the list: a mask and an integer network. -/
abbrev Line := ℕ × List ℤ × List (List ℤ)

def lineB (n : ℕ) (l : Line) : Bool := symmB n l.2.2 && exactB n l.1 l.2.1 l.2.2

theorem lineB_spec {l : Line} (h : lineB n l = true) : SymExactNoTie (ofMask n l.1) := by
  simp only [lineB, Bool.and_eq_true] at h
  exact ⟨_, symmB_spec h.1, (exactB_spec h.2).1, (exactB_spec h.2).2⟩

theorem SymExactNoTie.symExact {S : Finset (State n)} (h : SymExactNoTie S) : SymExact S := by
  obtain ⟨N, a, -, b⟩ := h; exact ⟨N, a, b⟩
theorem SymExact.exact {S : Finset (State n)} (h : SymExact S) : Exact S := by
  obtain ⟨N, -, b⟩ := h; exact ⟨N, b⟩
theorem SymExact.symStorable {S : Finset (State n)} (h : SymExact S) : SymStorable S := by
  obtain ⟨N, a, b⟩ := h; exact ⟨N, a, fun x hx => (b x).2 hx⟩
theorem SymStorable.storable {S : Finset (State n)} (h : SymStorable S) : Storable S := by
  obtain ⟨N, -, b⟩ := h; exact ⟨N, b⟩
theorem Exact.storable {S : Finset (State n)} (h : Exact S) : Storable S := by
  obtain ⟨N, b⟩ := h; exact ⟨N, fun x hx => (b x).2 hx⟩

def nonemptyB (n m : ℕ) : Bool := anyN (2 ^ n) m.testBit

theorem nonemptyB_spec {m : ℕ} (h : nonemptyB n m = true) : (ofMask n m).Nonempty := by
  obtain ⟨x, hx, h⟩ := anyN_iff.1 h
  exact ⟨⟨x, hx⟩, mem_ofMask.2 h⟩

end Hopfield
