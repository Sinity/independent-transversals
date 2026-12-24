module

public import FactorTwo.Choices
public import FactorTwo.Pair
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# A hub and separate groups of at most two rows

Without the row `r` the rows fall into groups of at most two rows, without conflicts between
different groups. A label outside `r` has conflicts of mean at most `1 / 2` with all rows together.
A label of `r` has conflicts of mean at most `1 / 2` with every group.
-/

@[expose] public section

namespace FactorTwo

open Finset Function

variable {R : Type*} [Fintype R] [LinearOrder R] {L : R → Type*} [∀ i, Fintype (L i)]

/-- Probabilities `p` and symmetric strengths `c` of the conflicts, in `[0, 1]`. -/
structure IsSystem (p : ∀ i, L i → ℝ) (c : ∀ i j, L i → L j → ℝ) : Prop where
  nonneg : ∀ i a, 0 ≤ p i a
  sum_one : ∀ i, ∑ a, p i a = 1
  symm : ∀ i j a b, c i j a b = c j i b a
  zero_le : ∀ i j a b, 0 ≤ c i j a b
  le_one : ∀ i j a b, c i j a b ≤ 1

variable {p : ∀ i, L i → ℝ} {c : ∀ i j, L i → L j → ℝ}

/-- The mean conflict of the label `a` of row `i` with row `j`. -/
noncomputable def load (p : ∀ i, L i → ℝ) (c : ∀ i j, L i → L j → ℝ) (i : R) (a : L i) (j : R) :
    ℝ := ∑ b, p j b * c i j a b

omit [Fintype R] [LinearOrder R] in
theorem IsSystem.load_nonneg (h : IsSystem p c) (i : R) (a : L i) (j : R) : 0 ≤ load p c i a j :=
  sum_nonneg fun b _ ↦ mul_nonneg (h.nonneg j b) (h.zero_le i j a b)

/-- The factors `1 - c` for the label `a` of row `r` and the rows of `A`, and for the pairs in
`A`. -/
noncomputable def through (c : ∀ i j, L i → L j → ℝ) (r : R) (A : Finset R) (a : L r)
    (x : ∀ i, L i) : ℝ := (∏ i ∈ A, (1 - c r i a (x i))) * avoid c A x

omit [Fintype R] [∀ i, Fintype (L i)] in
theorem through_congr {r : R} {A : Finset R} {a : L r} (x y : ∀ i, L i)
    (h : ∀ i ∈ A, x i = y i) : through c r A a x = through c r A a y := by
  rw [through, through, avoid_congr x y h, prod_congr rfl fun i hi ↦ by rw [h i hi]]

/-- The claim for the rows of `A`. -/
def Good (p : ∀ i, L i → ℝ) (c : ∀ i j, L i → L j → ℝ) (r : R) (A : Finset R) : Prop :=
  (∀ a, 0 < mean p (through c r A a)) ∧
    -(#A * Real.log 2) ≤ ∑ a, p r a * Real.log (mean p (through c r A a))

theorem Good.union (hs : IsSystem p c) {r : R} {A B : Finset R} (hA : Good p c r A)
    (hB : Good p c r B) (hAB : Disjoint A B) (h : ∀ i ∈ A, ∀ j ∈ B, ∀ a b, c i j a b = 0) :
    Good p c r (A ∪ B) := by
  have h1 (a) : mean p (through c r (A ∪ B) a) =
      mean p (through c r A a) * mean p (through c r B a) := by
    rw [← mean_mul hs.sum_one through_congr B _ hAB through_congr]
    congr 1
    ext x
    rw [through, prod_union hAB, avoid_union hs.symm x B hAB h, through, through]
    ring
  refine ⟨fun a ↦ h1 a ▸ mul_pos (hA.1 a) (hB.1 a), ?_⟩
  simp only [h1, Real.log_mul (hA.1 _).ne' (hB.1 _).ne', mul_add, sum_add_distrib,
    card_union_of_disjoint hAB, Nat.cast_add, add_mul]
  linarith [hA.2, hB.2]

theorem good_empty (hs : IsSystem p c) (r : R) : Good p c r ∅ := by
  have h (a) : mean p (through c r ∅ a) = 1 := by
    rw [show through c r ∅ a = fun _ ↦ 1 by ext x; simp [through, avoid], mean_const hs.sum_one]
  simp [Good, h]

theorem good_singleton (hs : IsSystem p c) {r i : R} (h : ∀ a, load p c r a i ≤ 1 / 2) :
    Good p c r {i} := by
  have h1 (a) : 1 / 2 ≤ mean p (through c r {i} a) := by
    have h2 : through c r {i} a = fun x ↦ 1 - c r i a (x i) := by
      ext x
      simp [through, avoid_singleton]
    rw [h2, mean_one_row hs.sum_one i fun b ↦ 1 - c r i a b]
    simp only [mul_sub, mul_one, sum_sub_distrib, hs.sum_one]
    linarith [h a, show load p c r a i = ∑ b, p i b * c r i a b from rfl]
  refine ⟨fun a ↦ one_half_pos.trans_le (h1 a), ?_⟩
  calc -(#{i} * Real.log 2) = ∑ a, p r a * Real.log (1 / 2) := by
        rw [← sum_mul, hs.sum_one, one_div, Real.log_inv]
        simp
    _ ≤ _ := sum_le_sum fun a _ ↦
        mul_le_mul_of_nonneg_left (Real.log_le_log one_half_pos (h1 a)) (hs.nonneg r a)

theorem good_pair (hs : IsSystem p c) {r i j : R} (hij : i ≠ j)
    (hr : ∀ a, load p c r a i + load p c r a j ≤ 1 / 2)
    (hi : ∀ a, load p c i a r + load p c i a j ≤ 1 / 2)
    (hj : ∀ a, load p c j a r + load p c j a i ≤ 1 / 2) : Good p c r {i, j} := by
  have h1 (a) : mean p (through c r {i, j} a) =
      pairMean (p i) (p j) (c r i) (c r j) (c i j) a := by
    have h2 : through c r {i, j} a = fun x ↦
        (1 - c r i a (x i)) * (1 - c r j a (x j)) * (1 - c i j (x i) (x j)) := by
      ext x
      rw [through, prod_pair hij, avoid_insert hs.symm (by simpa using hij), avoid_singleton]
      simp
    rw [h2, mean_two_rows hs.sum_one hij
      fun b d ↦ (1 - c r i a b) * (1 - c r j a d) * (1 - c i j b d)]
    rfl
  have h3 := log_pair (hs.nonneg r) (hs.nonneg i) (hs.nonneg j) (hs.sum_one r) (hs.sum_one i)
    (hs.sum_one j) (hs.zero_le r i) (hs.le_one r i) (hs.zero_le r j) (hs.le_one r j)
    (hs.zero_le i j) hr (fun b ↦ by simpa only [load, hs.symm i r] using hi b)
    (fun d ↦ by simpa only [load, hs.symm j r, hs.symm j i] using hj d)
  simpa only [Good, h1, card_pair hij, Nat.cast_ofNat] using h3

/-- **A hub.** The geometric mean over the labels of `r`. -/
theorem good_hub {ι : Type*} [DecidableEq ι] (hs : IsSystem p c) (r : R) (group : R → ι)
    (small : ∀ k, #{i | i ≠ r ∧ group i = k} ≤ 2)
    (apart : ∀ i j, i ≠ r → j ≠ r → group i ≠ group j → ∀ a b, c i j a b = 0)
    (load_le : ∀ i ≠ r, ∀ a, ∑ j with j ≠ i, load p c i a j ≤ 1 / 2)
    (load_hub : ∀ k a, ∑ j with j ≠ r ∧ group j = k, load p c r a j ≤ 1 / 2) :
    Good p c r (univ.erase r) := by
  have one (k : ι) : Good p c r {i | i ≠ r ∧ group i = k} := by
    have h2 := small k
    have h3 := load_hub k
    have h4 : ∀ i ∈ ({i | i ≠ r ∧ group i = k} : Finset R), i ≠ r := fun i hi ↦
      (mem_filter.mp hi).2.1
    generalize ({i | i ≠ r ∧ group i = k} : Finset R) = B at h2 h3 h4
    have two {i j l : R} (hi : i ≠ r) (h5 : j ≠ i) (h6 : l ≠ i) (h7 : j ≠ l) (a : L i) :
        load p c i a j + load p c i a l ≤ 1 / 2 := by
      refine le_trans ?_ (load_le i hi a)
      rw [← sum_pair h7]
      refine sum_le_sum_of_subset_of_nonneg (fun m hm ↦ ?_) fun m _ _ ↦ hs.load_nonneg i a m
      rcases mem_insert.mp hm with rfl | hm
      · simpa using h5
      · rw [mem_singleton.mp hm]
        simpa using h6
    interval_cases h5 : #B
    · rw [card_eq_zero.mp h5]
      exact good_empty hs r
    · obtain ⟨i, rfl⟩ := card_eq_one.mp h5
      exact good_singleton hs fun a ↦ by simpa using h3 a
    · obtain ⟨i, j, hij, rfl⟩ := card_eq_two.mp h5
      have hi := h4 i (by simp)
      have hj := h4 j (by simp)
      exact good_pair hs hij (fun a ↦ by simpa [sum_pair hij] using h3 a)
        (two hi hi.symm hij.symm hj.symm) (two hj hj.symm hij hi.symm)
  have all (S : Finset ι) : Good p c r {i | i ≠ r ∧ group i ∈ S} := by
    induction S using Finset.induction_on with
    | empty => simpa using good_empty hs r
    | insert k S hk ih =>
      have e : univ.filter (fun i ↦ i ≠ r ∧ group i ∈ insert k S) =
          univ.filter (fun i ↦ i ≠ r ∧ group i ∈ S) ∪ univ.filter fun i ↦ i ≠ r ∧ group i = k := by
        ext i
        simp only [mem_filter, mem_univ, true_and, mem_insert, mem_union]
        tauto
      rw [e]
      refine ih.union hs (one k) (disjoint_left.mpr fun i h h' ↦ ?_) fun i h j h' ↦ ?_
      · exact hk ((mem_filter.mp h').2.2 ▸ (mem_filter.mp h).2.2)
      · obtain ⟨h1, h2⟩ := (mem_filter.mp h).2
        obtain ⟨h3, h4⟩ := (mem_filter.mp h').2
        exact apart i j h1 h3 fun h5 ↦ hk (h4 ▸ h5 ▸ h2)
  convert all (univ.image group) using 1
  ext i
  simp

omit [∀ i, Fintype (L i)] in
theorem avoid_update (symm : ∀ i j a b, c i j a b = c j i b a) (r : R) (a : L r) (x : ∀ i, L i) :
    avoid c univ (update x r a) = through c r (univ.erase r) a x := by
  have h := avoid_insert (c := c) symm (notMem_erase r univ) (update x r a)
  rw [insert_erase (mem_univ r), update_self] at h
  rw [h, ← through_congr (update x r a) x fun j hj ↦ update_of_ne (ne_of_mem_erase hj) _ _]
  rfl

/-- The mean over all choices. -/
theorem Good.mean_avoid (hs : IsSystem p c) {r : R} (h : Good p c r (univ.erase r)) :
    2 * (1 / 2) ^ Fintype.card R ≤ mean p (avoid c univ) := by
  have h1 : mean p (avoid c univ) =
      ∑ a, p r a * mean p (through c r (univ.erase r) a) := by
    rw [mean_resample hs.sum_one r]
    simp only [mean, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun a _ ↦ sum_congr rfl fun x _ ↦ ?_
    rw [avoid_update hs.symm]
    ring
  have h2 := h.2.trans (sum_mul_log_le (hs.nonneg r) (hs.sum_one r) h.1)
  rw [← h1] at h2
  have h3 : 0 < mean p (avoid c univ) := h1 ▸ sum_mul_pos (hs.nonneg r) (hs.sum_one r) h.1
  have h4 : 2 * (1 / 2 : ℝ) ^ Fintype.card R = Real.exp (-(#(univ.erase r) * Real.log 2)) := by
    rw [card_erase_of_mem (mem_univ r), card_univ, ← Real.log_pow, Real.exp_neg,
      Real.exp_log (by positivity)]
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos_iff.mpr ⟨r⟩).ne'
    rw [hn, Nat.succ_sub_one, pow_succ, one_div, inv_pow]
    ring
  rw [h4, ← Real.le_log_iff_exp_le h3]
  exact h2

end FactorTwo
