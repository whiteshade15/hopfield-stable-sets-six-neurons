import Hopfield.Defs

/-! General lemmas: symmetries, and the certificate that some states cannot all be stable. -/

open Finset
namespace Hopfield
variable {n : ℕ}

theorem bit_act (p : Fin n → Fin n) (f : Fin n → Bool) (x : State n) (i : Fin n) :
    (act p f x).val.testBit i = (x.val.testBit (p i) ^^ f i) := by
  simp [act, Nat.testBit_ofBits_lt _ _ i.isLt]

theorem state_ext {x y : State n} (h : ∀ i : Fin n, x.val.testBit i = y.val.testBit i) : x = y := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < n
  · exact h ⟨i, hi⟩
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by norm_num) (not_lt.mp hi))),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le y.isLt (Nat.pow_le_pow_right (by norm_num) (not_lt.mp hi)))]

/-- Undo a symmetry. -/
theorem exists_inverse {p : Fin n → Fin n} (hp : Function.Bijective p) (f : Fin n → Bool) :
    ∃ q e, Function.Bijective q ∧ (∀ x, act q e (act p f x) = x) ∧ ∀ x, act p f (act q e x) = x := by
  let P := Equiv.ofBijective p hp
  refine ⟨P.symm, fun k => f (P.symm k), P.symm.bijective, fun x => ?_, fun x => ?_⟩
  · apply state_ext; intro i
    have : p (P.symm i) = i := P.apply_symm_apply i
    simp [bit_act, this]
  · apply state_ext; intro i
    have : P.symm (p i) = i := P.symm_apply_apply i
    simp [bit_act, this]

theorem Equivalent.symm {S T : Finset (State n)} (h : Equivalent S T) : Equivalent T S := by
  obtain ⟨p, f, hp, rfl⟩ := h
  obtain ⟨q, e, hq, h1, -⟩ := exists_inverse hp f
  refine ⟨q, e, hq, ?_⟩
  rw [image_image]
  have : act q e ∘ act p f = id := funext h1
  rw [this, image_id]

theorem Equivalent.trans {S T U : Finset (State n)} (h : Equivalent S T) (k : Equivalent T U) :
    Equivalent S U := by
  obtain ⟨p, f, hp, rfl⟩ := h
  obtain ⟨q, e, hq, rfl⟩ := k
  refine ⟨p ∘ q, fun i => f (q i) ^^ e i, hp.comp hq, ?_⟩
  rw [image_image]
  congr 1
  funext x
  apply state_ext; intro i
  simp [bit_act]

/-- A symmetry carries a network to a network with the same margins. -/
theorem transport (N : Network n) {p : Fin n → Fin n} (hp : Function.Bijective p) (f : Fin n → Bool) :
    ∃ M : Network n, (N.Symmetric → M.Symmetric) ∧
      ∀ x i, spin (act p f x) i * M.field (act p f x) i = spin x (p i) * N.field x (p i) := by
  let s : Fin n → ℝ := fun i => if f i then -1 else 1
  have ss : ∀ i, s i * s i = 1 := fun i => by by_cases h : f i <;> simp [s, h]
  have sp : ∀ x i, spin (act p f x) i = s i * spin x (p i) := fun x i => by
    simp only [spin, bit_act, s]
    cases x.val.testBit (p i) <;> cases f i <;> simp
  refine ⟨⟨fun i => s i * N.h (p i), fun i j => s i * s j * N.w (p i) (p j), fun i => by simp [N.diag]⟩,
    fun h i j => by simp only [h (p i) (p j)]; ring, fun x i => ?_⟩
  have e : ∑ j, s i * s j * N.w (p i) (p j) * spin (act p f x) j
      = s i * ∑ j, N.w (p i) j * spin x j := by
    rw [mul_sum, ← hp.sum_comp (fun j => s i * (N.w (p i) j * spin x j))]
    refine sum_congr rfl fun j _ => ?_
    rw [sp]; linear_combination (s i * N.w (p i) (p j) * spin x (p j)) * ss j
  simp only [Network.field]
  rw [e]
  simp only [sp]
  linear_combination (spin x (p i) * (N.h (p i) + ∑ j, N.w (p i) j * spin x j)) * ss i

theorem transport_stable (N : Network n) {p : Fin n → Fin n} (hp : Function.Bijective p)
    (f : Fin n → Bool) : ∃ M : Network n, (N.Symmetric → M.Symmetric) ∧ (N.NoTie → M.NoTie) ∧
      ∀ x, M.Stable (act p f x) ↔ N.Stable x := by
  obtain ⟨M, h1, h2⟩ := transport N hp f
  have h3 : ∀ x, M.Stable (act p f x) ↔ N.Stable x := fun x => by
    constructor
    · intro h i
      obtain ⟨j, rfl⟩ := hp.2 i
      rw [← h2]; exact h j
    · intro h i
      rw [h2]; exact h _
  refine ⟨M, h1, fun h y hy => ?_, h3⟩
  obtain ⟨q, e, -, -, h4⟩ := exists_inverse hp f
  rw [← h4 y] at hy ⊢
  obtain ⟨i, hi⟩ := h _ (fun k => hy ((h3 _).2 k))
  obtain ⟨j, rfl⟩ := hp.2 i
  exact ⟨j, by rw [h2]; exact hi⟩

theorem act_injective {p : Fin n → Fin n} (hp : Function.Bijective p) (f : Fin n → Bool) :
    Function.Injective (act p f) := by
  obtain ⟨q, e, -, h, -⟩ := exists_inverse hp f
  exact Function.LeftInverse.injective h

theorem Equivalent.storable {S T : Finset (State n)} (h : Equivalent S T) (k : Storable S) :
    Storable T := by
  obtain ⟨p, f, hp, rfl⟩ := h
  obtain ⟨N, hN⟩ := k
  obtain ⟨M, -, -, h3⟩ := transport_stable N hp f
  refine ⟨M, fun x hx => ?_⟩
  obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
  exact (h3 y).2 (hN y hy)

theorem Equivalent.symStorable {S T : Finset (State n)} (h : Equivalent S T) (k : SymStorable S) :
    SymStorable T := by
  obtain ⟨p, f, hp, rfl⟩ := h
  obtain ⟨N, hs, hN⟩ := k
  obtain ⟨M, h1, -, h3⟩ := transport_stable N hp f
  refine ⟨M, h1 hs, fun x hx => ?_⟩
  obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
  exact (h3 y).2 (hN y hy)

private theorem exact_aux {p : Fin n → Fin n} (hp : Function.Bijective p) (f : Fin n → Bool)
    {S : Finset (State n)} {N M : Network n} (h3 : ∀ x, M.Stable (act p f x) ↔ N.Stable x)
    (hN : ∀ x, N.Stable x ↔ x ∈ S) (y : State n) : M.Stable y ↔ y ∈ S.image (act p f) := by
  obtain ⟨q, e, -, -, h4⟩ := exists_inverse hp f
  rw [← h4 y, h3, hN, (act_injective hp f).mem_finset_image]

theorem Equivalent.exact {S T : Finset (State n)} (h : Equivalent S T) (k : Exact S) : Exact T := by
  obtain ⟨p, f, hp, rfl⟩ := h
  obtain ⟨N, hN⟩ := k
  obtain ⟨M, -, -, h3⟩ := transport_stable N hp f
  exact ⟨M, exact_aux hp f h3 hN⟩

theorem Equivalent.symExactNoTie {S T : Finset (State n)} (h : Equivalent S T)
    (k : SymExactNoTie S) : SymExactNoTie T := by
  obtain ⟨p, f, hp, rfl⟩ := h
  obtain ⟨N, hs, ht, hN⟩ := k
  obtain ⟨M, h1, h2, h3⟩ := transport_stable N hp f
  exact ⟨M, h1 hs, h2 ht, exact_aux hp f h3 hN⟩

/-! ### Certificates -/

/-- Two lists of states of equal length, with neuron `i` at `+1` in the first and `-1` in the second,
and the same number of `+1` at every other neuron: the two sums of fields of neuron `i` agree. -/
theorem field_sum_eq (N : Network n) (i : Fin n) (A B : List (State n)) (hl : A.length = B.length)
    (hc : ∀ j, j ≠ i → A.countP (fun a => a.val.testBit j) = B.countP (fun a => a.val.testBit j)) :
    (A.map fun a => N.field a i).sum = (B.map fun a => N.field a i).sum := by
  have key : ∀ L : List (State n), (L.map fun a => N.field a i).sum
      = L.length * N.h i + ∑ j, N.w i j * (2 * (L.countP fun a => a.val.testBit j) - L.length) := by
    intro L
    induction L with
    | nil => simp
    | cons a L ih =>
      rw [List.map_cons, List.sum_cons, ih]
      simp only [List.length_cons, List.countP_cons, Network.field]
      have : ∑ j, N.w i j * (2 * (((L.countP fun a => a.val.testBit j)
            + if a.val.testBit j then 1 else 0 : ℕ) : ℝ) - ((L.length + 1 : ℕ) : ℝ))
          = ∑ j, N.w i j * spin a j
            + ∑ j, N.w i j * (2 * ((L.countP fun a => a.val.testBit j) : ℝ) - L.length) := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun j _ => ?_
        by_cases h : a.val.testBit j <;> simp [spin, h] <;> ring
      rw [this]; push_cast; ring
  rw [key, key, hl]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  by_cases h : j = i
  · subst h; simp [N.diag]
  · rw [hc j h]

theorem sum_nonneg_strict {α : Type*} (g : α → ℝ) (L : List α) (h : ∀ a ∈ L, 0 ≤ g a) :
    0 ≤ (L.map g).sum ∧ ((∃ a ∈ L, 0 < g a) → 0 < (L.map g).sum) := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have h0 := h a (by simp)
    obtain ⟨h1, h2⟩ := ih fun b hb => h b (by simp [hb])
    refine ⟨by simpa using add_nonneg h0 h1, ?_⟩
    rintro ⟨b, hb, hb'⟩
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 hb with rfl | hb
    · linarith
    · linarith [h2 ⟨b, hb, hb'⟩]

/-- The certificate excludes nonnegative margins that are positive somewhere. -/
theorem cert_false (N : Network n) (i : Fin n) (A B : List (State n)) (hl : A.length = B.length)
    (hA : ∀ a ∈ A, a.val.testBit i = true) (hB : ∀ a ∈ B, a.val.testBit i = false)
    (hc : ∀ j, j ≠ i → A.countP (fun a => a.val.testBit j) = B.countP (fun a => a.val.testBit j))
    (h0 : ∀ a ∈ A ++ B, 0 ≤ spin a i * N.field a i)
    (h1 : ∃ a ∈ A ++ B, 0 < spin a i * N.field a i) : False := by
  have e := field_sum_eq N i A B hl hc
  have eA : (A.map fun a => spin a i * N.field a i) = A.map fun a => N.field a i :=
    List.map_congr_left fun a ha => by simp [spin, hA a ha]
  have eB : ((B.map fun a => spin a i * N.field a i)).sum = -(B.map fun a => N.field a i).sum := by
    clear hc h0 h1 e hl
    induction B with
    | nil => simp
    | cons b B ih =>
      rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons,
        ih fun a ha => hB a (by simp [ha])]
      simp [spin, hB b (by simp)]; ring
  have := (sum_nonneg_strict (fun a => spin a i * N.field a i) (A ++ B) h0).2 h1
  rw [List.map_append, List.sum_append, eA, eB, e] at this
  linarith

end Hopfield
