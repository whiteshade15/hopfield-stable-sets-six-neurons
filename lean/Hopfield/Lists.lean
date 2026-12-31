import Hopfield.Data2
import Hopfield.Data3
import Hopfield.Data4
import Hopfield.Data5

/-!
# Complete lists of storable and exact sets for two to five neurons

Every check is evaluated by the kernel (`decide +kernel`); `native_decide` is not used.
-/

open Finset
namespace Hopfield
variable {n : ℕ}

/-- The sets of a list of lines. -/
def setsOf (n : ℕ) (L : List Line) : List (Finset (State n)) := L.map fun l => ofMask n l.1

/-- What the kernel checks for a list `L` of exact classes and a list `E` of other storable ones. -/
theorem storable_list {L : List Line} {table : List (ℕ × List Row)}
    (ht : tableB n table = true) (hm : table.map Prod.fst = L.map Prod.fst)
    (hs : ∀ l ∈ L, SymStorable (ofMask n l.1))
    (hne : (L.map Prod.fst).all (nonemptyB n) = true)
    (hd : distinctB ((L.map Prod.fst).map (invN n)) = true) :
    IsClassList SymStorable (setsOf n L) ∧ IsClassList Storable (setsOf n L) ∧
    ∀ S : Finset (State n), S.Nonempty → (Storable S ↔ SymStorable S) := by
  have ne : ∀ l ∈ L, (ofMask n l.1).Nonempty := fun l hl =>
    nonemptyB_spec (List.all_eq_true.1 hne _ (List.mem_map_of_mem hl))
  have pw : (setsOf n L).Pairwise fun S T => ¬ Equivalent S T := by
    have := distinctB_spec hd
    rw [List.pairwise_map] at this
    exact List.pairwise_map.2 this
  have co : ∀ S : Finset (State n), S.Nonempty → Storable S → ∃ T ∈ setsOf n L, Equivalent T S := by
    intro S h1 h2
    obtain ⟨m, hmem, e⟩ := complete ht S h1 h2
    rw [hm] at hmem
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hmem
    exact ⟨_, List.mem_map_of_mem hl, e⟩
  have me : ∀ T ∈ setsOf n L, T.Nonempty ∧ SymStorable T := by
    intro T hT
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hT
    exact ⟨ne l hl, hs l hl⟩
  refine ⟨⟨me, fun S h1 h2 => co S h1 h2.storable, pw⟩,
    ⟨fun T hT => ⟨(me T hT).1, (me T hT).2.storable⟩, co, pw⟩, fun S h1 => ⟨fun h2 => ?_, fun h => h.storable⟩⟩
  obtain ⟨T, hT, e⟩ := co S h1 h2
  exact e.symStorable (me T hT).2

/-- Exact sets, when every storable set is equivalent to a listed exact one or is not exact. -/
theorem exact_list {L K : List Line} (hK : IsClassList Storable (setsOf n K))
    (hL : ∀ l ∈ L, SymExactNoTie (ofMask n l.1)) (hsub : L.Sublist K)
    (hno : ∀ k ∈ K, k ∈ L ∨ ¬ Exact (ofMask n k.1)) :
    IsClassList SymExactNoTie (setsOf n L) ∧ IsClassList SymExact (setsOf n L) ∧
    IsClassList Exact (setsOf n L) ∧
    ∀ S : Finset (State n), S.Nonempty → (Exact S ↔ SymExactNoTie S) := by
  obtain ⟨h1, h2, h3⟩ := hK
  have sub : (setsOf n L).Sublist (setsOf n K) := hsub.map _
  have pw := h3.sublist sub
  have me : ∀ T ∈ setsOf n L, T.Nonempty ∧ SymExactNoTie T := by
    intro T hT
    refine ⟨(h1 T (sub.subset hT)).1, ?_⟩
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hT
    exact hL l hl
  have co : ∀ S : Finset (State n), S.Nonempty → Exact S → ∃ T ∈ setsOf n L, Equivalent T S := by
    intro S a b
    obtain ⟨T, hT, e⟩ := h2 S a b.storable
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hT
    rcases hno k hk with h | h
    · exact ⟨_, List.mem_map_of_mem h, e⟩
    · exact absurd (e.symm.exact b) h
  refine ⟨⟨me, fun S a b => co S a b.symExact.exact, pw⟩,
    ⟨fun T hT => ⟨(me T hT).1, (me T hT).2.symExact⟩, fun S a b => co S a b.exact, pw⟩,
    ⟨fun T hT => ⟨(me T hT).1, (me T hT).2.symExact.exact⟩, co, pw⟩,
    fun S a => ⟨fun b => ?_, fun h => h.symExact.exact⟩⟩
  obtain ⟨T, hT, e⟩ := co S a b
  exact e.symExactNoTie (me T hT).2

theorem lines_spec {L : List Line} (h : L.all (lineB n) = true) :
    ∀ l ∈ L, SymExactNoTie (ofMask n l.1) := fun l hl => lineB_spec (List.all_eq_true.1 h l hl)

/-! ### Kernel checks -/

theorem ex2 : ∀ l ∈ lines2, SymExactNoTie (ofMask 2 l.1) := lines_spec (by decide +kernel)
theorem ex3 : ∀ l ∈ lines3, SymExactNoTie (ofMask 3 l.1) := lines_spec (by decide +kernel)
theorem ex4 : ∀ l ∈ lines4, SymExactNoTie (ofMask 4 l.1) := lines_spec (by decide +kernel)
theorem ex5 : ∀ l ∈ lines5, SymExactNoTie (ofMask 5 l.1) := lines_spec (by decide +kernel)

theorem table2_ok : tableB 2 table2 = true := by decide +kernel
theorem table3_ok : tableB 3 table3 = true := by decide +kernel
theorem table4_ok : tableB 4 table4 = true := by decide +kernel
theorem table5_ok : tableB 5 table5 = true := by decide +kernel

theorem extra5_storable : SymStorable (ofMask 5 extra5.1) :=
  ⟨_, symmB_spec (H := extra5.2.1) (W := extra5.2.2) (by decide +kernel), storeB_spec (by decide +kernel)⟩

/-- The class of `{6, 9, 15, 19, 20, 24}` is not exact, even with asymmetric weights. -/
theorem extra5_not_exact : ¬ Exact (ofMask 5 extra5.1) :=
  not_exact (x := 12) (cs := forced5) (by decide +kernel)

theorem table5_masks : table5.map Prod.fst = (lines5 ++ [extra5]).map Prod.fst := by decide +kernel
theorem ne5 : ((lines5 ++ [extra5]).map Prod.fst).all (nonemptyB 5) = true := by decide +kernel
theorem distinct5 : distinctB (((lines5 ++ [extra5]).map Prod.fst).map (invN 5)) = true := by
  decide +kernel

theorem small {L : List Line} {table : List (ℕ × List Row)}
    (hex : ∀ l ∈ L, SymExactNoTie (ofMask n l.1))
    (ht : tableB n table = true) (hm : table.map Prod.fst = L.map Prod.fst)
    (hne : (L.map Prod.fst).all (nonemptyB n) = true)
    (hd : distinctB ((L.map Prod.fst).map (invN n)) = true) :
    (IsClassList SymStorable (setsOf n L) ∧ IsClassList Storable (setsOf n L) ∧
      ∀ S : Finset (State n), S.Nonempty → (Storable S ↔ SymStorable S)) ∧
    (IsClassList SymExactNoTie (setsOf n L) ∧ IsClassList SymExact (setsOf n L) ∧
      IsClassList Exact (setsOf n L) ∧
      ∀ S : Finset (State n), S.Nonempty → (Exact S ↔ SymExactNoTie S)) := by
  have h := storable_list ht hm (fun l hl => (hex l hl).symExact.symStorable) hne hd
  exact ⟨h, exact_list h.2.1 hex (List.Sublist.refl _) fun k hk => Or.inl hk⟩

/-! ### Results -/

/-- Two neurons: 2 classes, the same for all five properties. -/
theorem two_neurons : (setsOf 2 lines2).length = 2 ∧
    (IsClassList SymStorable (setsOf 2 lines2) ∧ IsClassList Storable (setsOf 2 lines2) ∧
      ∀ S : Finset (State 2), S.Nonempty → (Storable S ↔ SymStorable S)) ∧
    (IsClassList SymExactNoTie (setsOf 2 lines2) ∧ IsClassList SymExact (setsOf 2 lines2) ∧
      IsClassList Exact (setsOf 2 lines2) ∧
      ∀ S : Finset (State 2), S.Nonempty → (Exact S ↔ SymExactNoTie S)) :=
  ⟨rfl, small ex2 table2_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

/-- Three neurons: 4 classes, the same for all five properties. -/
theorem three_neurons : (setsOf 3 lines3).length = 4 ∧
    (IsClassList SymStorable (setsOf 3 lines3) ∧ IsClassList Storable (setsOf 3 lines3) ∧
      ∀ S : Finset (State 3), S.Nonempty → (Storable S ↔ SymStorable S)) ∧
    (IsClassList SymExactNoTie (setsOf 3 lines3) ∧ IsClassList SymExact (setsOf 3 lines3) ∧
      IsClassList Exact (setsOf 3 lines3) ∧
      ∀ S : Finset (State 3), S.Nonempty → (Exact S ↔ SymExactNoTie S)) :=
  ⟨rfl, small ex3 table3_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

/-- Four neurons: 13 classes, the same for all five properties. -/
theorem four_neurons : (setsOf 4 lines4).length = 13 ∧
    (IsClassList SymStorable (setsOf 4 lines4) ∧ IsClassList Storable (setsOf 4 lines4) ∧
      ∀ S : Finset (State 4), S.Nonempty → (Storable S ↔ SymStorable S)) ∧
    (IsClassList SymExactNoTie (setsOf 4 lines4) ∧ IsClassList SymExact (setsOf 4 lines4) ∧
      IsClassList Exact (setsOf 4 lines4) ∧
      ∀ S : Finset (State 4), S.Nonempty → (Exact S ↔ SymExactNoTie S)) :=
  ⟨rfl, small ex4 table4_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

/-- Five neurons, storable sets: 82 classes, with symmetric or general weights. -/
theorem five_neurons_storable : (setsOf 5 (lines5 ++ [extra5])).length = 82 ∧
    IsClassList SymStorable (setsOf 5 (lines5 ++ [extra5])) ∧
    IsClassList Storable (setsOf 5 (lines5 ++ [extra5])) ∧
    ∀ S : Finset (State 5), S.Nonempty → (Storable S ↔ SymStorable S) := by
  refine ⟨rfl, storable_list table5_ok table5_masks (fun l hl => ?_) ne5 distinct5⟩
  rcases List.mem_append.1 hl with h | h
  · exact (ex5 l h).symExact.symStorable
  · obtain rfl := List.mem_singleton.1 h
    exact extra5_storable

/-- Five neurons, exact sets: 81 classes, with symmetric or general weights, with or without ties. -/
theorem five_neurons_exact : (setsOf 5 lines5).length = 81 ∧
    IsClassList SymExactNoTie (setsOf 5 lines5) ∧ IsClassList SymExact (setsOf 5 lines5) ∧
    IsClassList Exact (setsOf 5 lines5) ∧
    ∀ S : Finset (State 5), S.Nonempty → (Exact S ↔ SymExactNoTie S) := by
  refine ⟨rfl, exact_list five_neurons_storable.2.2.1 ex5 (List.sublist_append_left _ _) fun k hk => ?_⟩
  rcases List.mem_append.1 hk with h | h
  · exact Or.inl h
  · obtain rfl := List.mem_singleton.1 h
    exact Or.inr extra5_not_exact

/-- The set coded by the mask `extra5`. -/
theorem extra5_eq : ofMask 5 extra5.1 = {6, 9, 15, 19, 20, 24} := by decide +kernel

end Hopfield
