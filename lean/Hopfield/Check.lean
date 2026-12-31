import Hopfield.Basic

/-! Boolean checks on natural numbers, evaluated by the kernel, and what they prove. -/

open Finset
namespace Hopfield
variable {n : ℕ}

/-- `p 0 && ... && p (k-1)` -/
def allN : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | k + 1, p => p k && allN k p

/-- `p 0 || ... || p (k-1)` -/
def anyN : ℕ → (ℕ → Bool) → Bool
  | 0, _ => false
  | k + 1, p => p k || anyN k p

/-- `g 0 + ... + g (k-1)` -/
def sumZ : ℕ → (ℕ → ℤ) → ℤ
  | 0, _ => 0
  | k + 1, g => sumZ k g + g k

theorem allN_iff {k : ℕ} {p : ℕ → Bool} : allN k p = true ↔ ∀ i < k, p i = true := by
  induction k with
  | zero => simp [allN]
  | succ k ih =>
    simp only [allN, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
      exacts [h2 i h, h1]
    · exact fun h => ⟨h k (by omega), fun i hi => h i (by omega)⟩

theorem anyN_iff {k : ℕ} {p : ℕ → Bool} : anyN k p = true ↔ ∃ i < k, p i = true := by
  induction k with
  | zero => simp [anyN]
  | succ k ih =>
    simp only [anyN, Bool.or_eq_true, ih]
    constructor
    · rintro (h | ⟨i, hi, h⟩)
      exacts [⟨k, by omega, h⟩, ⟨i, by omega, h⟩]
    · rintro ⟨i, hi, h⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h' | rfl
      exacts [Or.inr ⟨i, h', h⟩, Or.inl h]

theorem sumZ_cast (k : ℕ) (g : ℕ → ℤ) : ((sumZ k g : ℤ) : ℝ) = ∑ j : Fin k, (g j : ℝ) := by
  induction k with
  | zero => simp [sumZ]
  | succ k ih => rw [Fin.sum_univ_castSucc]; simp [sumZ, ih]

/-! ### Networks with integer weights -/

def spinZ (x i : ℕ) : ℤ := if x.testBit i then 1 else -1

def weightZ (W : List (List ℤ)) (i j : ℕ) : ℤ := if i = j then 0 else (W.getD i []).getD j 0

/-- The network with integer biases `H` and weights `W` (the diagonal of `W` is ignored). -/
def ofLists (n : ℕ) (H : List ℤ) (W : List (List ℤ)) : Network n where
  h i := (H.getD i 0 : ℤ)
  w i j := (weightZ W i j : ℤ)
  diag i := by simp [weightZ]

def marginZ (n : ℕ) (H : List ℤ) (W : List (List ℤ)) (x i : ℕ) : ℤ :=
  spinZ x i * (H.getD i 0 + sumZ n fun j => weightZ W i j * spinZ x j)

theorem margin_cast (H : List ℤ) (W : List (List ℤ)) (x : State n) (i : Fin n) :
    spin x i * (ofLists n H W).field x i = (marginZ n H W x i : ℤ) := by
  have s : ∀ j : Fin n, spin x j = (spinZ x j : ℤ) := fun j => by
    unfold spin spinZ; split <;> simp
  simp only [Network.field, marginZ, Int.cast_mul, Int.cast_add, sumZ_cast, s, ofLists]

def symmB (n : ℕ) (W : List (List ℤ)) : Bool :=
  allN n fun i => allN n fun j => weightZ W i j == weightZ W j i

theorem symmB_spec {H : List ℤ} {W : List (List ℤ)} (h : symmB n W = true) :
    (ofLists n H W).Symmetric := by
  intro i j
  have := allN_iff.1 (allN_iff.1 h i i.isLt) j j.isLt
  simp only [ofLists]; exact_mod_cast (beq_iff_eq.1 this)

/-- The states of `m` are stable and all others have a strictly unstable neuron. -/
def exactB (n m : ℕ) (H : List ℤ) (W : List (List ℤ)) : Bool :=
  allN (2 ^ n) fun x => bif m.testBit x then allN n fun i => decide (0 < marginZ n H W x i)
    else anyN n fun i => decide (marginZ n H W x i < 0)

theorem mem_ofMask {m : ℕ} {x : State n} : x ∈ ofMask n m ↔ m.testBit x.val = true := by
  simp [ofMask]

theorem exactB_spec {m : ℕ} {H : List ℤ} {W : List (List ℤ)} (h : exactB n m H W = true) :
    (ofLists n H W).NoTie ∧ ∀ x, (ofLists n H W).Stable x ↔ x ∈ ofMask n m := by
  have key : ∀ x : State n, ((ofLists n H W).Stable x ∧ x ∈ ofMask n m) ∨
      ((∃ i, spin x i * (ofLists n H W).field x i < 0) ∧ x ∉ ofMask n m) := by
    intro x
    have hx := allN_iff.1 h x.val x.isLt
    by_cases c : m.testBit x.val = true
    · left
      rw [c, cond_true] at hx
      refine ⟨fun i => ?_, mem_ofMask.2 c⟩
      rw [margin_cast]
      exact_mod_cast of_decide_eq_true (allN_iff.1 hx i i.isLt)
    · right
      rw [Bool.not_eq_true] at c
      rw [c, cond_false] at hx
      obtain ⟨i, hi, hx⟩ := anyN_iff.1 hx
      refine ⟨⟨⟨i, hi⟩, ?_⟩, by simp [mem_ofMask, c]⟩
      rw [margin_cast]
      exact_mod_cast of_decide_eq_true hx
  have no : ∀ x, (∃ i, spin x i * (ofLists n H W).field x i < 0) → ¬ (ofLists n H W).Stable x :=
    fun x ⟨i, hi⟩ hs => absurd (hs i) (not_lt.2 hi.le)
  constructor
  · intro x hx
    rcases key x with h | h
    exacts [absurd h.1 hx, h.1]
  · intro x
    rcases key x with h | h
    · exact ⟨fun _ => h.2, fun _ => h.1⟩
    · exact ⟨fun k => absurd k (no x h.1), fun k => absurd k h.2⟩

/-- The states of `m` are stable. -/
def storeB (n m : ℕ) (H : List ℤ) (W : List (List ℤ)) : Bool :=
  allN (2 ^ n) fun x => !m.testBit x || allN n fun i => decide (0 < marginZ n H W x i)

theorem storeB_spec {m : ℕ} {H : List ℤ} {W : List (List ℤ)} (h : storeB n m H W = true) :
    ∀ x ∈ ofMask n m, (ofLists n H W).Stable x := by
  intro x hx i
  have h1 := allN_iff.1 h x.val x.isLt
  rw [mem_ofMask.1 hx, Bool.not_true, Bool.false_or] at h1
  rw [margin_cast]
  exact_mod_cast of_decide_eq_true (allN_iff.1 h1 i i.isLt)

/-! ### Certificates -/

/-- `(i, A, B)`: see `cert_false`. -/
abbrev Cert := ℕ × List ℕ × List ℕ

def countBit (L : List ℕ) (j : ℕ) : ℕ :=
  match L with
  | [] => 0
  | a :: L => (bif a.testBit j then 1 else 0) + countBit L j

/-- `A` and `B` lie in the mask `m`, have equal length, and satisfy the conditions of `cert_false`. -/
def certB (n m : ℕ) (c : Cert) : Bool :=
  decide (c.1 < n) && (c.2.1.length == c.2.2.length) &&
  c.2.1.all (fun a => decide (a < 2 ^ n) && m.testBit a && a.testBit c.1) &&
  c.2.2.all (fun a => decide (a < 2 ^ n) && m.testBit a && !a.testBit c.1) &&
  allN n fun j => (j == c.1) || (countBit c.2.1 j == countBit c.2.2 j)

theorem countBit_map (L : List (State n)) (j : ℕ) :
    countBit (L.map Fin.val) j = L.countP fun a => a.val.testBit j := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp only [List.map_cons, countBit, ih, List.countP_cons]
    cases a.val.testBit j <;> simp [add_comm]

theorem exists_lift {L : List ℕ} (h : ∀ a ∈ L, a < 2 ^ n) : ∃ K : List (State n), K.map Fin.val = L := by
  induction L with
  | nil => exact ⟨[], rfl⟩
  | cons a L ih =>
    obtain ⟨K, hK⟩ := ih fun b hb => h b (by simp [hb])
    exact ⟨⟨a, h a (by simp)⟩ :: K, by simp [hK]⟩

theorem certB_spec {m : ℕ} {c : Cert} (h : certB n m c = true) (N : Network n) :
    ∃ i : Fin n, i.val = c.1 ∧ ∃ L : List (State n), (∀ a ∈ L, a ∈ ofMask n m) ∧
      L.map Fin.val = c.2.1 ++ c.2.2 ∧
      ((∀ a ∈ L, 0 ≤ spin a i * N.field a i) → (∃ a ∈ L, 0 < spin a i * N.field a i) → False) := by
  obtain ⟨i, A, B⟩ := c
  simp only [certB, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hi, hl⟩, hA⟩, hB⟩, hc⟩ := h
  obtain ⟨A, rfl⟩ := exists_lift (n := n) fun a ha => (hA a ha).1.1
  obtain ⟨B, rfl⟩ := exists_lift (n := n) fun a ha => (hB a ha).1.1
  refine ⟨⟨i, hi⟩, rfl, A ++ B, ?_, by simp, ?_⟩
  · intro a ha
    rw [mem_ofMask]
    rcases List.mem_append.1 ha with ha | ha
    · exact (hA _ (List.mem_map_of_mem ha)).1.2
    · exact (hB _ (List.mem_map_of_mem ha)).1.2
  · refine cert_false N ⟨i, hi⟩ A B (by simpa using hl)
      (fun a ha => (hA _ (List.mem_map_of_mem ha)).2)
      (fun a ha => by simpa using (hB _ (List.mem_map_of_mem ha)).2) fun j hj => ?_
    have := allN_iff.1 hc j j.isLt
    simp only [Bool.or_eq_true, beq_iff_eq, countBit_map] at this
    exact this.resolve_left fun e => hj (Fin.ext e)

/-- A nonempty certificate inside `m`: `m` is not storable. -/
theorem not_storable {m : ℕ} {c : Cert} (h : certB n m c = true) (h0 : c.2.1 ≠ []) :
    ¬ Storable (ofMask n m) := by
  rintro ⟨N, hN⟩
  obtain ⟨i, -, L, hL, e, hf⟩ := certB_spec h N
  refine hf (fun a ha => (hN a (hL a ha) i).le) ?_
  cases L with
  | nil =>
    have := List.append_eq_nil_iff.1 e.symm
    exact absurd this.1 h0
  | cons a L => exact ⟨a, by simp, hN a (hL a (by simp)) i⟩

/-- For every neuron `i`, a certificate inside `m` and the state `x` with neuron `i` flipped, using
at least one state of `m`. Then stability of `m` forces stability of `x`. -/
def forcedB (n m x : ℕ) (cs : List Cert) : Bool :=
  decide (x < 2 ^ n) && !m.testBit x && allN n fun i =>
    let c := cs.getD i (0, [], [])
    c.1 == i && certB n (m ||| 2 ^ (x ^^^ 2 ^ i)) c && (c.2.1 ++ c.2.2).any fun a => m.testBit a

theorem flip_margin (N : Network n) {x y : State n} {i : Fin n} (h : y.val = x.val ^^^ 2 ^ i.val) :
    spin y i * N.field y i = -(spin x i * N.field x i) := by
  have hb : ∀ j : Fin n, y.val.testBit j = (x.val.testBit j ^^ decide (i = j)) := fun j => by
    rw [h, Nat.testBit_xor, Nat.testBit_two_pow]; simp [Fin.ext_iff]
  have hf : N.field y i = N.field x i := by
    unfold Network.field
    congr 1
    refine sum_congr rfl fun j _ => ?_
    by_cases c : i = j
    · subst c; simp [N.diag]
    · simp [spin, hb, c]
  rw [hf]
  have : spin y i = -spin x i := by
    simp only [spin, hb]; cases x.val.testBit i <;> simp
  rw [this]; ring

theorem not_exact {m x : ℕ} {cs : List Cert} (h : forcedB n m x cs = true) :
    ¬ Exact (ofMask n m) := by
  simp only [forcedB, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨hx, hm⟩, hc⟩ := h
  rintro ⟨N, hN⟩
  have hs : N.Stable ⟨x, hx⟩ := by
    intro i
    by_contra hneg
    rw [not_lt] at hneg
    have hi := allN_iff.1 hc i i.isLt
    simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at hi
    obtain ⟨⟨h1, h2⟩, b, hb, hbm⟩ := hi
    obtain ⟨k, hk, L, hL, e, hf⟩ := certB_spec h2 N
    obtain rfl : k = i := Fin.ext (hk.trans h1)
    refine hf (fun a ha => ?_) ?_
    · have := mem_ofMask.1 (hL a ha)
      rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at this
      rcases this with h | h
      · exact ((hN a).2 (mem_ofMask.2 h) k).le
      · rw [flip_margin N (x := ⟨x, hx⟩) (y := a) (i := k) h.symm]; linarith
    · rw [← e] at hb
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb
      exact ⟨a, ha, (hN a).2 (mem_ofMask.2 hbm) k⟩
  have := mem_ofMask.1 ((hN _).1 hs)
  simp [hm] at this

end Hopfield
