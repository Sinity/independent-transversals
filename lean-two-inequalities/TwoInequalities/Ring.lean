module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Order.CompleteLatticeIntervals
import Mathlib.Order.FixedPoints
import Mathlib.Tactic

/-!
# The inequality between numbers for a ring of rows

The rows of a ring are the elements of `ZMod n`, and `ε k` is the mass of the link from `k` to
`k + 1`. We write `ε k = a k * (2 - a (k + 1))` in two ways, once with `1 ≤ a` and once with `a ≤ 1`.
The matching sum of a path in the ring is then `chain a`, a sum of products of the numbers `a k` and
`2 - a k`, and the two ways together give the sum of the inverses for all paths of `n - 1` rows.
-/

@[expose] public section

namespace TwoInequalities

open Finset

/-- A fixed point of `c k = 2 - g (p k) / c (p k)` with values between `1` and `2`. -/
theorem exists_fixed {ι : Type*} (p : ι → ι) (g : ι → ℝ) (h0 : ∀ k, 0 ≤ g k)
    (h2 : ∀ k, g k + g (p k) ≤ 2) :
    ∃ c : ι → ℝ, (∀ k, 1 ≤ c k ∧ c k ≤ 2) ∧ ∀ k, c k = 2 - g (p k) / c (p k) := by
  have hlo : ∀ k, max 1 (g k) ≤ 2 := fun k ↦ max_le one_le_two (by linarith [h2 k, h0 (p k)])
  have : ∀ k, Fact (max 1 (g k) ≤ 2) := fun k ↦ ⟨hlo k⟩
  have pos : ∀ (k : ι) (t : Set.Icc (max 1 (g k)) 2), (0 : ℝ) < t := fun k t ↦
    zero_lt_one.trans_le ((le_max_left _ _).trans t.2.1)
  have mem : ∀ (k : ι) (t : Set.Icc (max 1 (g (p k))) 2),
      2 - g (p k) / t ∈ Set.Icc (max 1 (g k)) 2 := by
    intro k t
    have h3 : g (p k) / t ≤ g (p k) := div_le_self (h0 _) ((le_max_left _ _).trans t.2.1)
    have h4 : g (p k) / t ≤ 1 := (div_le_one (pos _ t)).mpr ((le_max_right _ _).trans t.2.1)
    have h5 : 0 ≤ g (p k) / t := div_nonneg (h0 _) (pos _ t).le
    exact ⟨max_le (by linarith) (by linarith [h2 k]), by linarith⟩
  let F : (∀ k, Set.Icc (max 1 (g k)) 2) →o (∀ k, Set.Icc (max 1 (g k)) 2) :=
    ⟨fun c k ↦ ⟨2 - g (p k) / c (p k), mem k (c (p k))⟩, fun c c' h k ↦
      sub_le_sub_left (div_le_div_of_nonneg_left (h0 _) (pos _ _) (h (p k))) 2⟩
  refine ⟨fun k ↦ F.gfp k, fun k ↦ ⟨(le_max_left _ _).trans (F.gfp k).2.1, (F.gfp k).2.2⟩,
    fun k ↦ ?_⟩
  exact congrArg Subtype.val (congrFun F.map_gfp k).symm

section Chain

variable {n : ℕ} {a a' : ZMod n → ℝ}

/-- The sum over `m ≤ j` of the product of `2 - a` over the first `m` of the `j` numbers
`v, v + 1, …` and of `a` over the others. -/
noncomputable def chain (a : ZMod n → ℝ) (v : ZMod n) : ℕ → ℝ
  | 0 => 1
  | j + 1 => a (v + j) * chain a v j + ∏ i ∈ range (j + 1), (2 - a (v + i))

theorem chain_one (v : ZMod n) : chain a v 1 = 2 := by
  simp [chain]

/-- The recursion of the matching sum of a path. -/
theorem chain_add_two (v : ZMod n) (j : ℕ) : chain a v (j + 2) =
    2 * chain a v (j + 1) - a (v + j) * (2 - a (v + j + 1)) * chain a v j := by
  have h1 : chain a v (j + 1) = _ := chain.eq_2 a v j
  have h2 : chain a v (j + 2) = _ := chain.eq_2 a v (j + 1)
  rw [prod_range_succ] at h2
  push_cast at h2
  rw [← add_assoc] at h2
  linear_combination h2 - (2 - a (v + j + 1)) * h1

/-- The same sum, taken from the other end. -/
theorem chain_front (v : ZMod n) (j : ℕ) : chain a v (j + 1) =
    (2 - a v) * chain a (v + 1) j + ∏ i ∈ range (j + 1), a (v + i) := by
  induction j with
  | zero => simp [chain]
  | succ j ih =>
    have h1 : chain a v (j + 2) = _ := chain.eq_2 a v (j + 1)
    have h2 : chain a (v + 1) (j + 1) = _ := chain.eq_2 a (v + 1) j
    have h3 : ∏ i ∈ range (j + 2), (2 - a (v + i)) =
        (2 - a v) * ∏ i ∈ range (j + 1), (2 - a (v + 1 + i)) := by
      rw [prod_range_succ', mul_comm]
      simp [add_assoc, add_comm (1 : ZMod n)]
    rw [h1, h2, ih, h3, prod_range_succ _ (j + 1)]
    push_cast
    rw [show v + 1 + (j : ZMod n) = v + (j + 1) by ring]
    ring

theorem chain_congr (h : ∀ k, a k * (2 - a (k + 1)) = a' k * (2 - a' (k + 1))) (v : ZMod n)
    (j : ℕ) : chain a v j = chain a' v j := by
  induction j using Nat.twoStepInduction with
  | zero => rfl
  | one => rw [chain_one, chain_one]
  | more j h1 h2 => rw [chain_add_two, chain_add_two, h1, h2, h]

theorem prod_range_add [NeZero n] (f : ZMod n → ℝ) (v : ZMod n) :
    ∏ i ∈ range n, f (v + i) = ∏ k, f k := by
  refine prod_nbij (fun i : ℕ ↦ v + (i : ZMod n)) (by simp) ?_ ?_ fun _ _ ↦ rfl
  · intro i hi j hj h
    have h' := (ZMod.natCast_eq_natCast_iff' i j n).mp (add_left_cancel h)
    rwa [Nat.mod_eq_of_lt (mem_range.mp hi), Nat.mod_eq_of_lt (mem_range.mp hj)] at h'
  · intro k _
    exact ⟨(k - v).val, by simpa using ZMod.val_lt (k - v), by simp⟩

/-- Compare the paths without the row `v` and without the row `v + 1`. -/
theorem chain_step (a : ZMod (n + 1) → ℝ) (v : ZMod (n + 1)) :
    a v * chain a (v + 1) n - (2 - a (v + 1)) * chain a (v + 1 + 1) n =
      ∏ k, a k - ∏ k, (2 - a k) := by
  have h1 : chain a (v + 1) (n + 1) = _ := chain.eq_2 a (v + 1) n
  have h2 := chain_front (a := a) (v + 1) n
  rw [prod_range_add (fun k ↦ 2 - a k)] at h1
  rw [prod_range_add a] at h2
  have h3 : v + 1 + (n : ZMod (n + 1)) = v := by
    have := ZMod.natCast_self (n + 1)
    push_cast at this
    rw [add_assoc, add_comm 1, this, add_zero]
  rw [h3] at h1
  linarith

end Chain

theorem prod_one_add_sub {ι : Type*} (s : Finset ι) (t : ι → ℝ) (h0 : ∀ k, 0 ≤ t k) :
    2 * ∑ k ∈ s, t k ≤ ∏ k ∈ s, (1 + t k) - ∏ k ∈ s, (1 - t k) ∧
      2 ≤ ∏ k ∈ s, (1 + t k) + ∏ k ∈ s, (1 - t k) := by
  classical
  induction s using Finset.induction_on with
  | empty => norm_num
  | insert j s hj ih =>
    rw [prod_insert hj, prod_insert hj, sum_insert hj]
    have h1 := sum_nonneg fun k (_ : k ∈ s) ↦ h0 k
    constructor <;> nlinarith [h0 j]

theorem prod_sub_le {ι : Type*} (s : Finset ι) (t : ι → ℝ) (h0 : ∀ k, 0 ≤ t k) :
    ∏ k ∈ s, (1 + t k) - ∏ k ∈ s, (1 - t k) ≤
      (∑ k ∈ s, t k) * (∏ k ∈ s, (1 + t k) + ∏ k ∈ s, (1 - t k)) := by
  classical
  induction s using Finset.induction_on with
  | empty => norm_num
  | insert j s hj ih =>
    rw [prod_insert hj, prod_insert hj, sum_insert hj]
    have h1 := sum_nonneg fun k (_ : k ∈ s) ↦ h0 k
    have h2 : 0 ≤ ∏ k ∈ s, (1 + t k) - ∏ k ∈ s, (1 - t k) :=
      (mul_nonneg zero_le_two h1).trans (prod_one_add_sub s t h0).1
    linarith [mul_nonneg (mul_nonneg h1 (h0 j)) h2, mul_nonneg (mul_nonneg (h0 j) (h0 j)) h2]

variable {n : ℕ} {a a' : ZMod (n + 1) → ℝ}

/-- The product of the numbers `a` and the product of the numbers `2 - a`. -/
theorem two_le_prod_add_prod (h1 : ∀ k, 1 ≤ a k) : 2 ≤ ∏ k, a k + ∏ k, (2 - a k) := by
  have h := (prod_one_add_sub univ (fun k ↦ a k - 1) fun k ↦ sub_nonneg.mpr (h1 k)).2
  convert h using 3 <;> ring

/-- The two sums over the rows `v` for the paths without `v`. -/
theorem sum_one_div_chain_le (h1 : ∀ k, 1 ≤ a k) (h2 : ∀ k, a k ≤ 2) (h1' : ∀ k, a' k ≤ 1)
    (hlink : ∀ k, a k * (2 - a (k + 1)) = a' k * (2 - a' (k + 1))) :
    (∀ v, 0 < chain a (v + 1) n) ∧ ∑ v, 1 / chain a (v + 1) n ≤ 1 ∧
      2 ≤ ∑ v, (∏ k, a k + ∏ k, (2 - a k)) / chain a (v + 1) n := by
  have hx : ∀ k, (a (k + 1) - a' (k + 1)) * a' k = (a k - a' k) * (2 - a (k + 1)) :=
    fun k ↦ by linear_combination -hlink k
  by_cases h0 : ∃ k, a k - a' k = 0
  · -- All numbers are `1`: the ring in which every link has mass `1`.
    obtain ⟨k, hk⟩ := h0
    have h3 : ∀ j : ℕ, a (k + j) - a' (k + j) = 0 := by
      intro j
      induction j with
      | zero => simpa using hk
      | succ j ih =>
        have h4 := hx (k + j)
        have h5 : a' (k + j) = 1 := by linarith [h1 (k + j), h1' (k + j)]
        rw [ih, h5] at h4
        push_cast
        rw [← add_assoc]
        linarith
    have h4 : ∀ l, a l = 1 := by
      intro l
      have h5 := h3 (l - k).val
      rw [ZMod.natCast_zmod_val, add_sub_cancel] at h5
      linarith [h1 l, h1' l]
    have h5 : ∀ v j, chain a v j = j + 1 := by
      intro v j
      induction j with
      | zero => simp [chain]
      | succ j ih =>
        rw [chain, ih]
        simp only [h4]
        norm_num
    have h6 : ((n + 1 : ℕ) : ℝ) * (1 / (n + 1)) = 1 := by
      push_cast
      exact mul_one_div_cancel (by positivity)
    simp only [h5, h4, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
    refine ⟨fun _ ↦ by positivity, h6.le, ?_⟩
    norm_num [div_eq_mul_one_div (2 : ℝ), mul_left_comm _ (2 : ℝ)]
    exact (mul_inv_cancel₀ (by positivity)).ge
  · push Not at h0
    have hpos : ∀ k, 0 < a k - a' k := fun k ↦
      lt_of_le_of_ne (by linarith [h1 k, h1' k]) (h0 k).symm
    have hprod : ∏ k, (a k - a' k) ≠ 0 := prod_ne_zero_iff.mpr fun k _ ↦ h0 k
    have shift : ∀ f : ZMod (n + 1) → ℝ, ∏ k, f (k + 1) = ∏ k, f k := fun f ↦
      Equiv.prod_comp (Equiv.addRight 1) f
    have hp : ∏ k, a' k = ∏ k, (2 - a k) := by
      have h := prod_congr rfl fun k (_ : k ∈ univ) ↦ hx k
      rw [prod_mul_distrib, prod_mul_distrib, shift fun k ↦ a k - a' k, shift fun k ↦ 2 - a k] at h
      exact mul_left_cancel₀ hprod h
    have hp' : ∏ k, a k = ∏ k, (2 - a' k) := by
      have h := prod_congr rfl fun k (_ : k ∈ univ) ↦
        show (a (k + 1) - a' (k + 1)) * a k = (a k - a' k) * (2 - a' (k + 1)) by
          linear_combination -hlink k
      rw [prod_mul_distrib, prod_mul_distrib, shift fun k ↦ a k - a' k,
        shift fun k ↦ 2 - a' k] at h
      exact mul_left_cancel₀ hprod h
    set D := ∏ k, a k - ∏ k, (2 - a k) with hD
    have hL : ∀ v, (a v - a' v) * chain a (v + 1) n = D := by
      intro v
      have h3 := chain_step a v
      have h4 := chain_step a' v
      rw [← chain_congr hlink, ← chain_congr hlink, hp, ← hp'] at h4
      rw [← hD] at h3
      have h5 : (4 - a (v + 1) - a' (v + 1)) * ((a v - a' v) * chain a (v + 1) n - D) = 0 := by
        linear_combination (a (v + 1) - a' (v + 1)) * h3 - chain a (v + 1) n * hx v +
          (2 - a (v + 1)) * (h3 - h4)
      have h6 : 4 - a (v + 1) - a' (v + 1) ≠ 0 := by linarith [h2 (v + 1), h1' (v + 1)]
      exact sub_eq_zero.mp ((mul_eq_zero.mp h5).resolve_left h6)
    have hx' : ∑ k, (a k - a' k) = ∑ k, (a k - 1) + ∑ k, (1 - a' k) := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun k _ ↦ by ring
    have e1 : ∀ k, 1 + (a k - 1) = a k := fun k ↦ by ring
    have e2 : ∀ k, 1 - (a k - 1) = 2 - a k := fun k ↦ by ring
    have e3 : ∀ k, 1 + (1 - a' k) = 2 - a' k := fun k ↦ by ring
    have e4 : ∀ k, 1 - (1 - a' k) = a' k := fun k ↦ by ring
    have hsum : ∑ k, (a k - a' k) ≤ D := by
      have h3 := (prod_one_add_sub univ (fun k ↦ a k - 1) fun k ↦ sub_nonneg.mpr (h1 k)).1
      have h4 := (prod_one_add_sub univ (fun k ↦ 1 - a' k) fun k ↦ sub_nonneg.mpr (h1' k)).1
      simp only [e1, e2] at h3
      simp only [e3, e4, hp, ← hp'] at h4
      linarith
    have hDpos : 0 < D := (sum_pos (fun k _ ↦ hpos k) univ_nonempty).trans_le hsum
    have h3 : ∀ v, 0 < chain a (v + 1) n := fun v ↦
      pos_of_mul_pos_right ((hL v).symm ▸ hDpos) (hpos v).le
    have h4 : ∀ v, 1 / chain a (v + 1) n = (a v - a' v) / D := fun v ↦ by
      rw [div_eq_div_iff (h3 v).ne' hDpos.ne', one_mul, hL]
    refine ⟨h3, ?_, ?_⟩
    · simp only [h4]
      rwa [← sum_div, div_le_one hDpos]
    · have h5 := prod_sub_le univ (fun k ↦ a k - 1) fun k ↦ sub_nonneg.mpr (h1 k)
      have h6 := prod_sub_le univ (fun k ↦ 1 - a' k) fun k ↦ sub_nonneg.mpr (h1' k)
      simp only [e1, e2] at h5
      simp only [e3, e4, hp, ← hp'] at h6
      rw [sum_congr rfl fun v _ ↦ by rw [← mul_one_div, h4], ← mul_sum, ← sum_div,
        ← mul_div_assoc, le_div_iff₀ hDpos, hx', hD]
      linarith

end TwoInequalities
