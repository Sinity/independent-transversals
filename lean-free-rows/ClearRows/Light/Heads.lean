module

public import ClearRows.Systems.Matching
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Systems in which each row has a pair with one other row only

* `one_sub_form_le_val`: a lower bound for the value, by a bilinear form.
* `form_le`: an upper bound for the form.
-/

@[expose] public section

namespace ClearRows.Light

open Finset

variable {I : Type*} [DecidableEq I]

/-- The bilinear form with the numbers `l`, and with `1` on the diagonal. -/
def form (l : I → I → ℝ) (s : Finset I) (u v : I → ℝ) : ℝ :=
  ∑ i ∈ s, (u i * v i + ∑ j ∈ s.erase i, u i * v j * l i j)

variable {l W : I → I → ℝ} {s : Finset I} {u v U V : I → ℝ}

/-- One row of the form is removed. -/
lemma form_erase (hl : ∀ i j, l i j = l j i) {i : I} (hi : i ∈ s) : form l s u v =
    u i * v i + ∑ j ∈ s.erase i, (u i * v j + u j * v i) * l i j + form l (s.erase i) u v := by
  unfold form
  rw [← add_sum_erase _ _ hi]
  have e : ∑ j ∈ s.erase i, (u j * v j + ∑ k ∈ s.erase j, u j * v k * l j k) =
      ∑ j ∈ s.erase i, u j * v i * l i j +
        ∑ j ∈ s.erase i, (u j * v j + ∑ k ∈ (s.erase i).erase j, u j * v k * l j k) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j hj ↦ ?_
    rw [← add_sum_erase _ _ (mem_erase.mpr ⟨(ne_of_mem_erase hj).symm, hi⟩), erase_right_comm,
      hl j i]
    ring
  rw [e]
  simp only [add_mul, sum_add_distrib]
  ring

lemma form_nonneg (hu : ∀ i ∈ s, 0 ≤ u i) (hv : ∀ i ∈ s, 0 ≤ v i)
    (l0 : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 0 ≤ l i j) : 0 ≤ form l s u v :=
  sum_nonneg fun i hi ↦ add_nonneg (mul_nonneg (hu i hi) (hv i hi)) (sum_nonneg fun j hj ↦
    mul_nonneg (mul_nonneg (hu i hi) (hv j (mem_of_mem_erase hj)))
      (l0 i hi j (mem_of_mem_erase hj) (ne_of_mem_erase hj).symm))

lemma form_le_mul (hu : ∀ i ∈ s, 0 ≤ u i) (hv : ∀ i ∈ s, 0 ≤ v i)
    (l1 : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → l i j ≤ 1) :
    form l s u v ≤ (∑ i ∈ s, u i) * ∑ i ∈ s, v i := by
  rw [sum_mul]
  refine sum_le_sum fun i hi ↦ ?_
  rw [← add_sum_erase s v hi, mul_add, mul_sum]
  exact add_le_add_right (sum_le_sum fun j hj ↦ mul_le_of_le_one_right
    (mul_nonneg (hu i hi) (hv j (mem_of_mem_erase hj)))
      (l1 i hi j (mem_of_mem_erase hj) (ne_of_mem_erase hj).symm)) _

/-- The bound for two rows. -/
lemma pair_le {a b a' b' z : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ha' : 0 ≤ a') (hb' : 0 ≤ b')
    (h : a + a' ≤ 1) (h' : b + b' ≤ 1) (z1 : z ≤ 1) (h1 : z + (a + b) ≤ 2)
    (h2 : z + (a' + b') ≤ 2) : 1 - (a * b + a' * b' + (a * b' + a' * b) * z) ≤
      (2 - (a + b)) * (2 - (a' + b')) - z := by
  have q1 : a * b' + a' * b ≤ a + b := by nlinarith
  have q2 : a * b' + a' * b ≤ a' + b' := by nlinarith
  have q3 : a * b' + a' * b ≤ 1 := by nlinarith
  have h3 := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h')
  have h4 := mul_nonneg (sub_nonneg.mpr z1) (sub_nonneg.mpr q3)
  have h5 : 0 ≤ (1 - (a + b)) * (1 - (a' + b')) + (1 - z) * (1 - (a * b' + a' * b)) := by
    rcases le_total (a + b) 1 with h6 | h6 <;> rcases le_total (a' + b') 1 with h7 | h7
    · linarith [mul_nonneg (sub_nonneg.mpr h6) (sub_nonneg.mpr h7)]
    · linarith [mul_le_mul (by linarith : a' + b' - 1 ≤ 1 - z)
        (by linarith : 1 - (a + b) ≤ 1 - (a * b' + a' * b)) (by linarith) (by linarith)]
    · linarith [mul_le_mul (by linarith : a + b - 1 ≤ 1 - z)
        (by linarith : 1 - (a' + b') ≤ 1 - (a * b' + a' * b)) (by linarith) (by linarith)]
    · linarith [mul_nonneg (sub_nonneg.mpr h6) (sub_nonneg.mpr h7)]
  linarith

/-- The bound for a product. -/
lemma prod_le {x y p q : ℝ} (h1 : 0 ≤ 1 - q) (h2 : 1 - q ≤ y) (h3 : 1 - p ≤ x) (hp : 0 ≤ p)
    (hp1 : p ≤ 1) (hq : 0 ≤ q) : 1 - (p + q) ≤ x * y := by
  have h4 := mul_le_mul_of_nonneg_right h3 (h1.trans h2)
  have h5 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hp1)
  linarith [mul_nonneg hp hq]

/-- **The lower bound for the value**, if each row has a pair with one other row only. -/
theorem one_sub_form_le_val (hl : ∀ i j, l i j = l j i)
    (one : ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, i ≠ j → i ≠ k → l i j ≠ 0 → l i k ≠ 0 → j = k)
    (l0 : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 0 ≤ l i j) (l1 : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → l i j ≤ 1)
    (le : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → l i j + (u i + v i) ≤ 2) (hu : ∀ i ∈ s, 0 ≤ u i)
    (hv : ∀ i ∈ s, 0 ≤ v i) (su : ∑ i ∈ s, u i ≤ 1) (sv : ∑ i ∈ s, v i ≤ 1) :
    1 - form l s u v ≤ val (fun i ↦ u i + v i) l s := by
  induction hn : #s using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    subst hn
    rcases s.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · simp [form, val_empty]
    have lt := card_erase_lt_of_mem hi
    -- The bound for a smaller set, and the sums.
    have small {t : Finset I} (hts : t ⊆ s) (ht : #t < #s) :
        0 ≤ 1 - form l t u v ∧ 1 - form l t u v ≤ val (fun i ↦ u i + v i) l t := by
      have h1 := sum_nonneg fun i hi ↦ hu i (hts hi)
      have h2 := sum_nonneg fun i hi ↦ hv i (hts hi)
      have h3 := (sum_le_sum_of_subset_of_nonneg hts fun i hi _ ↦ hu i hi).trans su
      have h4 := (sum_le_sum_of_subset_of_nonneg hts fun i hi _ ↦ hv i hi).trans sv
      have h5 := form_le_mul (fun i hi ↦ hu i (hts hi)) (fun i hi ↦ hv i (hts hi))
        fun i hi j hj ↦ l1 i (hts hi) j (hts hj)
      refine ⟨by linarith [mul_le_mul h3 h4 h2 zero_le_one], ih _ ht
        (fun i hi j hj k hk ↦ one i (hts hi) j (hts hj) k (hts hk))
        (fun i hi j hj ↦ l0 i (hts hi) j (hts hj)) (fun i hi j hj ↦ l1 i (hts hi) j (hts hj))
        (fun i hi j hj ↦ le i (hts hi) j (hts hj)) (fun i hi ↦ hu i (hts hi))
        (fun i hi ↦ hv i (hts hi)) h3 h4 rfl⟩
    have f0 {t : Finset I} (hts : t ⊆ s) : 0 ≤ form l t u v :=
      form_nonneg (fun i hi ↦ hu i (hts hi)) (fun i hi ↦ hv i (hts hi))
        fun i hi j hj ↦ l0 i (hts hi) j (hts hj)
    have ui := hu i hi
    have vi := hv i hi
    by_cases h : ∃ j ∈ s.erase i, l i j ≠ 0
    · obtain ⟨j, hj, hij⟩ := h
      obtain ⟨hji, hjs⟩ := mem_erase.mp hj
      have hi' : i ∈ s.erase j := mem_erase.mpr ⟨hji.symm, hi⟩
      have zi (k : I) (hk : k ∈ (s.erase i).erase j) : l i k = 0 := by
        by_contra h
        exact ne_of_mem_erase hk (one i hi j hjs k (mem_of_mem_erase (mem_of_mem_erase hk))
          hji.symm (ne_of_mem_erase (mem_of_mem_erase hk)).symm hij h).symm
      have zj (k : I) (hk : k ∈ (s.erase i).erase j) : l j k = 0 := by
        by_contra h
        exact ne_of_mem_erase (mem_of_mem_erase hk) (one j hjs i hi k
          (mem_of_mem_erase (mem_of_mem_erase hk)) hji (ne_of_mem_erase hk).symm
            (hl i j ▸ hij) h).symm
      have hts : (s.erase i).erase j ⊆ s := (erase_subset j _).trans (erase_subset i s)
      obtain ⟨h1, h2⟩ := small hts (card_erase_le.trans_lt lt)
      have uj := hu j hjs
      have vj := hv j hjs
      have h3 : u i + u j ≤ 1 := by
        rw [← add_sum_erase _ _ hi, ← add_sum_erase _ _ hj] at su
        linarith [sum_nonneg fun k hk ↦ hu k (hts hk)]
      have h4 : v i + v j ≤ 1 := by
        rw [← add_sum_erase _ _ hi, ← add_sum_erase _ _ hj] at sv
        linarith [sum_nonneg fun k hk ↦ hv k (hts hk)]
      have h5 := pair_le ui vi uj vj h3 h4 (l1 i hi j hjs hji.symm)
        (le i hi j hjs hji.symm) (hl i j ▸ le j hjs i hi hji)
      have h6 : 0 ≤ u i * v i + u j * v j + (u i * v j + u j * v i) * l i j :=
        add_nonneg (add_nonneg (mul_nonneg ui vi) (mul_nonneg uj vj)) (mul_nonneg
          (add_nonneg (mul_nonneg ui vj) (mul_nonneg uj vi)) (l0 i hi j hjs hji.symm))
      have e1 : val (fun i ↦ u i + v i) l s = ((2 - (u i + v i)) * (2 - (u j + v j)) - l i j) *
          val (fun i ↦ u i + v i) l ((s.erase i).erase j) := by
        rw [val_eq hl hi, expand, ← add_sum_erase _ _ hj, sum_eq_zero fun k hk ↦ by
          rw [zi k hk, zero_mul], val_eq hl hj, expand, sum_eq_zero fun k hk ↦ by
          rw [zj k hk, zero_mul]]
        ring
      have e2 : form l s u v = u i * v i + u j * v j + (u i * v j + u j * v i) * l i j +
          form l ((s.erase i).erase j) u v := by
        rw [form_erase hl hi, form_erase hl hj, ← add_sum_erase _ _ hj, sum_eq_zero fun k hk ↦ by
          rw [zi k hk, mul_zero], sum_eq_zero fun k hk ↦ by rw [zj k hk, mul_zero]]
        ring
      rw [e1, e2]
      have h7 : u i * v i + u j * v j + (u i * v j + u j * v i) * l i j ≤ 1 := by
        have h8 := mul_le_of_le_one_right (add_nonneg (mul_nonneg ui vj) (mul_nonneg uj vi))
          (l1 i hi j hjs hji.symm)
        linarith [mul_le_mul h3 h4 (add_nonneg vi vj) zero_le_one]
      exact prod_le h1 h2 h5 h6 h7 (f0 hts)
    · push Not at h
      obtain ⟨h1, h2⟩ := small (erase_subset i s) lt
      have h3 : u i ≤ 1 := (single_le_sum hu hi).trans su
      have h4 : v i ≤ 1 := (single_le_sum hv hi).trans sv
      have h5 := mul_nonneg (sub_nonneg.mpr h3) (sub_nonneg.mpr h4)
      have h6 := mul_nonneg ui vi
      rw [val_eq hl hi, expand, form_erase hl hi, sum_eq_zero fun k hk ↦ by rw [h k hk, mul_zero],
        sum_eq_zero fun k hk ↦ by rw [h k hk, zero_mul], add_zero, sub_zero]
      exact prod_le h1 h2 (by linarith) h6
        ((mul_le_mul h4 h3 ui zero_le_one).trans_eq' (mul_comm _ _) |>.trans_eq (one_mul 1))
        (f0 (erase_subset i s))

/-- **The upper bound for the form.** -/
theorem form_le (hl : ∀ i j, l i j = l j i) (l0 : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 0 ≤ l i j)
    (W0 : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 0 ≤ W i j)
    (hlW : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → l i j ≤ W i j * W j i)
    (W1 : ∀ i ∈ s, ∑ j ∈ s.erase i, W i j ≤ 1)
    (sum_le : ∀ i ∈ s, U i + V i + ∑ j ∈ s.erase i, W i j ≤ 2)
    (hu : ∀ i ∈ s, 0 ≤ u i) (hv : ∀ i ∈ s, 0 ≤ v i) (huU : ∀ i ∈ s, 2 * u i ≤ U i)
    (hvV : ∀ i ∈ s, 2 * v i ≤ V i) :
    4 * form l s u v ≤ ∑ i ∈ s, u i + ∑ i ∈ s, v i := by
  have mem {i j : I} (hj : j ∈ s.erase i) : j ∈ s ∧ i ≠ j :=
    ⟨mem_of_mem_erase hj, (ne_of_mem_erase hj).symm⟩
  have W1' {i j : I} (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j) : W i j ≤ 1 :=
    (single_le_sum (f := W i) (fun k hk ↦ W0 i hi k (mem hk).1 (mem hk).2)
      (mem_erase.mpr ⟨hij.symm, hj⟩)).trans (W1 i hi)
  have flip (f : I → I → ℝ) : ∑ i ∈ s, ∑ j ∈ s.erase i, f i j = ∑ i ∈ s, ∑ j ∈ s.erase i, f j i :=
    sum_comm' fun i j ↦ by simp only [mem_erase]; tauto
  -- The form is symmetric, and it is nonnegative at `u - v`.
  have h1 : 4 * form l s u v ≤ ∑ i ∈ s, ((u i + v i) * (u i + v i) +
      ∑ j ∈ s.erase i, (u i + v i) * (u j + v j) * l i j) := by
    have h2 : ∑ i ∈ s, ∑ j ∈ s.erase i, (u i - v i) ^ 2 * l i j ≤ ∑ i ∈ s, (u i - v i) ^ 2 := by
      refine sum_le_sum fun i hi ↦ ?_
      rw [← mul_sum]
      refine mul_le_of_le_one_right (sq_nonneg _) (le_trans (sum_le_sum fun j hj ↦ ?_) (W1 i hi))
      exact (hlW i hi j (mem hj).1 (mem hj).2).trans (mul_le_of_le_one_right
        (W0 i hi j (mem hj).1 (mem hj).2) (W1' (mem hj).1 hi (mem hj).2.symm))
    have h3 : ∑ i ∈ s, ∑ j ∈ s.erase i, (u i - v i) ^ 2 * l i j =
        ∑ i ∈ s, ∑ j ∈ s.erase i, (u j - v j) ^ 2 * l i j := by
      rw [flip]
      exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by rw [hl]
    have h4 : ∑ i ∈ s, ∑ j ∈ s.erase i, u i * v j * l i j =
        ∑ i ∈ s, ∑ j ∈ s.erase i, u j * v i * l i j := by
      rw [flip]
      exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by rw [hl]
    have h5 : 0 ≤ ∑ i ∈ s, ∑ j ∈ s.erase i, (u i - v i + (u j - v j)) ^ 2 * l i j :=
      sum_nonneg fun i hi ↦ sum_nonneg fun j hj ↦
        mul_nonneg (sq_nonneg _) (l0 i hi j (mem hj).1 (mem hj).2)
    have h6 : ∑ i ∈ s, ∑ j ∈ s.erase i, (u i - v i + (u j - v j)) ^ 2 * l i j =
        ∑ i ∈ s, ∑ j ∈ s.erase i, (u i - v i) ^ 2 * l i j +
          ∑ i ∈ s, ∑ j ∈ s.erase i, (u j - v j) ^ 2 * l i j +
            2 * ∑ i ∈ s, ∑ j ∈ s.erase i, (u i + v i) * (u j + v j) * l i j -
              4 * ∑ i ∈ s, ∑ j ∈ s.erase i, u i * v j * l i j -
                4 * ∑ i ∈ s, ∑ j ∈ s.erase i, u j * v i * l i j := by
      simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring
    have h7 : ∑ i ∈ s, (u i + v i) * (u i + v i) =
        ∑ i ∈ s, (u i - v i) ^ 2 + 4 * ∑ i ∈ s, u i * v i := by
      simp only [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun i _ ↦ by ring
    rw [form, sum_add_distrib, sum_add_distrib, h7]
    linarith
  refine h1.trans ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun i hi ↦ ?_
  have h2 : ∑ j ∈ s.erase i, (u j + v j) * l i j ≤ ∑ j ∈ s.erase i, W i j / 2 := by
    refine sum_le_sum fun j hj ↦ ?_
    obtain ⟨hjs, hij⟩ := mem hj
    have h3 : u j + v j ≤ 1 - W j i / 2 := by
      have h4 := single_le_sum (f := W j) (fun k hk ↦ W0 j hjs k (mem hk).1 (mem hk).2)
        (mem_erase.mpr ⟨hij, hi⟩)
      linarith [sum_le j hjs, huU j hjs, hvV j hjs]
    have h4 := mul_le_mul h3 (hlW i hi j hjs hij) (l0 i hi j hjs hij)
      (by linarith [W1' hjs hi hij.symm])
    have h5 := mul_nonneg (W0 i hi j hjs hij) (sq_nonneg (1 - W j i))
    linarith
  rw [← sum_div] at h2
  have h3 : (u i + v i) + ∑ j ∈ s.erase i, (u j + v j) * l i j ≤ 1 := by
    linarith [sum_le i hi, huU i hi, hvV i hi]
  have h4 := mul_le_mul_of_nonneg_left h3 (add_nonneg (hu i hi) (hv i hi))
  rw [mul_add, mul_sum, mul_one] at h4
  simpa only [mul_assoc] using h4

end ClearRows.Light
