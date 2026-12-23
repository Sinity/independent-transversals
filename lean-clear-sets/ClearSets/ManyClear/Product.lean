module

public import ClearRows.Links.Heavy
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The matching polynomial and a product

Let every row have conflicts with at most two others, with probability at most `1 / 4` each, or with
one other row, which has no further conflicts, with probability at most `1 / 2`.
`prod_le_mu`: every coefficient of the matching polynomial is at least the coefficient of
`∏ i, (1 + c i * z)`, where `c i` is the probability that the row `i` has no conflict.
-/

@[expose] public section

namespace ClearRows.Links

open Finset Polynomial

variable {I : Type*} [DecidableEq I] {p v : I → I → ℝ} {s : Finset I} {i j : I}

/-- A system in which each weight is `0`, `1 / 2` or `1`. -/
structure Halves (p v : I → I → ℝ) (s : Finset I) : Prop extends System p v s where
  half : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → v i j = 0 ∨ v i j = 1 / 2 ∨ v i j = 1

/-- The polynomial `1 + c * z`. -/
noncomputable def lin (c : ℝ) : ℝ[X] := 1 + C c * X

/-- The probability that the row `i` has no conflict with `s`. -/
def rest (p : I → I → ℝ) (s : Finset I) (i : I) : ℝ := 1 - ∑ j ∈ s.erase i, p i j

/-- The product for the rows in `s`. -/
noncomputable def linProd (p : I → I → ℝ) (s : Finset I) : ℝ[X] := ∏ i ∈ s, lin (rest p s i)

lemma nonneg_X : Nonneg X := fun k ↦ by
  rw [coeff_X]
  split_ifs <;> norm_num

lemma nonneg_lin {c : ℝ} (hc : 0 ≤ c) : Nonneg (lin c) :=
  Nonneg.one.add ((Nonneg.C hc).mul nonneg_X)

lemma nonneg_prod {t : Finset I} {f : I → ℝ[X]} (h : ∀ i ∈ t, Nonneg (f i)) :
    Nonneg (∏ i ∈ t, f i) := by
  induction t using Finset.induction_on with
  | empty => simpa using Nonneg.one
  | insert i t hi ih =>
    rw [prod_insert hi]
    exact (h i (mem_insert_self i t)).mul (ih fun j hj ↦ h j (mem_insert_of_mem hj))

lemma w_eq_lin : w = lin 1 := by rw [w_eq, lin, C_1, one_mul]

lemma two_mul_u_eq : 2 * u = 2 * X + X ^ 2 := by
  rw [two_mul_u, w_eq]
  ring

lemma mu_nonneg (h : System p v s) : Nonneg (mu p s) :=
  (bound (#s + 1)).nonneg h (Nat.lt_succ_self _)

lemma Halves.mono {t : Finset I} (h : Halves p v s) (hts : t ⊆ s) : Halves p v t :=
  ⟨h.toSystem.mono hts, fun i hi j hj ↦ h.half i (hts hi) j (hts hj)⟩

/-- A conflict has weight at least `1 / 2`. -/
lemma Halves.half_le (h : Halves p v s) (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j) (hp : p i j ≠ 0) :
    1 / 2 ≤ v i j := by
  have h1 := h.nonneg i hi j hj hij
  have h2 := h.le_half i hi j hj hij
  rcases h.half i hi j hj hij with h3 | h3 | h3
  · exact absurd (le_antisymm (by linarith) h1) hp
  · rw [h3]
  · rw [h3]
    norm_num

/-- A row with two conflicts. -/
lemma Halves.le_quarter (h : Halves p v s) {k : I} (hi : i ∈ s) (hj : j ∈ s) (hk : k ∈ s)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hp : p i k ≠ 0) : p i j ≤ 1 / 4 := by
  have h1 := h.half_le hi hk hik hp
  have h2 := h.le_half i hi j hj hij
  have h3 : v i j + v i k ≤ 1 := by
    rw [← sum_pair hjk]
    refine (sum_le_sum_of_subset_of_nonneg (fun l hl ↦ ?_) fun l hl _ ↦ ?_).trans (h.sum_le i hi)
    · rcases mem_insert.mp hl with rfl | hl
      · exact mem_erase.mpr ⟨hij.symm, hj⟩
      · rw [mem_singleton.mp hl]
        exact mem_erase.mpr ⟨hik.symm, hk⟩
    · exact h.weight_nonneg i hi l (mem_of_mem_erase hl) (ne_of_mem_erase hl).symm
  linarith

/-- There is no third conflict. -/
lemma Halves.third (h : Halves p v s) {k : I} (hi : i ∈ s) (hj : j ∈ s) (hk : k ∈ s)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hp : p i j ≠ 0) (hp' : p i k ≠ 0) :
    ∀ l ∈ s, l ≠ i → l ≠ j → l ≠ k → p i l = 0 := by
  intro l hl hli hlj hlk
  by_contra h0
  have h1 := h.half_le hi hj hij hp
  have h2 := h.half_le hi hk hik hp'
  have h3 := h.half_le hi hl hli.symm h0
  have h4 : v i j + (v i k + v i l) ≤ 1 := by
    rw [← sum_pair hlk.symm, ← sum_insert (by simp [hjk, hlj.symm])]
    refine (sum_le_sum_of_subset_of_nonneg (fun m hm ↦ ?_) fun m hm _ ↦ ?_).trans (h.sum_le i hi)
    · simp only [mem_insert, mem_singleton] at hm
      rcases hm with rfl | rfl | rfl
      exacts [mem_erase.mpr ⟨hij.symm, hj⟩, mem_erase.mpr ⟨hik.symm, hk⟩, mem_erase.mpr ⟨hli, hl⟩]
    · exact h.weight_nonneg i hi m (mem_of_mem_erase hm) (ne_of_mem_erase hm).symm
  linarith

lemma Halves.rest_nonneg (h : Halves p v s) (hi : i ∈ s) : 0 ≤ rest p s i := by
  have h1 : ∑ j ∈ s.erase i, p i j ≤ ∑ j ∈ s.erase i, v i j := sum_le_sum fun j hj ↦ by
    have h2 := h.le_half i hi j (mem_of_mem_erase hj) (ne_of_mem_erase hj).symm
    have h3 := h.weight_nonneg i hi j (mem_of_mem_erase hj) (ne_of_mem_erase hj).symm
    linarith
  rw [rest]
  linarith [h.sum_le i hi]

lemma Halves.nonneg_linProd (h : Halves p v s) : Nonneg (linProd p s) :=
  nonneg_prod fun _ hi ↦ nonneg_lin (h.rest_nonneg hi)

/-! ### Rows with one conflict -/

/-- The row `i` has no conflicts except with `j`. -/
def End (p : I → I → ℝ) (s : Finset I) (i j : I) : Prop := ∀ k ∈ s, k ≠ i → k ≠ j → p i k = 0

lemma sum_end {f : I → ℝ[X]} (hj : j ∈ s) (hij : i ≠ j) (he : End p s i j) :
    ∑ k ∈ s.erase i, C (p i k) * f k = C (p i j) * f j :=
  sum_eq_single_of_mem j (mem_erase.mpr ⟨hij.symm, hj⟩) fun k hk hkj ↦ by
    rw [he k (mem_of_mem_erase hk) (ne_of_mem_erase hk) hkj, C_0, zero_mul]

lemma mu_end (h : System p v s) (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j) (he : End p s i j) :
    mu p s = w * mu p (s.erase i) - 2 * u * (C (p i j) * mu p ((s.erase i).erase j)) := by
  rw [mu_eq h.symm hi, expand, sum_end hj hij he]

lemma mu_single (h : System p v s) (hi : i ∈ s) (he : ∀ k ∈ s, k ≠ i → p i k = 0) :
    mu p s = w * mu p (s.erase i) := by
  rw [mu_eq h.symm hi, expand, sum_eq_zero fun k hk ↦ by
    rw [he k (mem_of_mem_erase hk) (ne_of_mem_erase hk), C_0, zero_mul], mul_zero, sub_zero]

/-- One end of a path is removed. -/
lemma mul_mu_le (h : Halves p v s) (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j) (he : End p s i j)
    (hp : p i j ≤ 1 / 4) :
    Nonneg (mu p s - lin (1 - 2 * p i j) * mu p (s.erase i)) := by
  induction hn : #s using Nat.strong_induction_on generalizing s i j with
  | _ n ih =>
    subst hn
    have hj' : j ∈ s.erase i := mem_erase.mpr ⟨hij.symm, hj⟩
    have hs := h.mono (erase_subset i s)
    have hs' := hs.mono (erase_subset j (s.erase i))
    have p0 := h.nonneg i hi j hj hij
    have half : C (1 / 2 : ℝ) * 2 = 1 := by
      rw [show (2 : ℝ[X]) = C 2 from rfl, ← C_mul]
      norm_num
    -- The bound for the two smaller sets.
    have key : p i j ≠ 0 → Nonneg (mu p (s.erase i) - a * mu p ((s.erase i).erase j)) := by
      intro hp0
      by_cases hk : ∀ k ∈ s.erase i, k ≠ j → p j k = 0
      · rw [mu_single hs.toSystem hj' hk, w, add_mul, add_sub_cancel_left]
        exact nonneg_b.mul (mu_nonneg hs'.toSystem)
      push Not at hk
      obtain ⟨k, hk, hkj, hjk⟩ := hk
      have hks := mem_of_mem_erase hk
      have hki := ne_of_mem_erase hk
      have he' : End p (s.erase i) j k :=
        fun l hl hlj hlk ↦ h.third hj hi hks hij.symm hkj.symm hki.symm (by rwa [h.symm j i])
          hjk l (mem_of_mem_erase hl) hlj (ne_of_mem_erase hl) hlk
      have q1 := h.le_quarter hj hks hi hkj.symm hij.symm hki (by rwa [h.symm j i])
      have h1 := ih _ (card_erase_lt_of_mem hi) hs hj' hk hkj.symm he' q1 rfl
      have e : mu p (s.erase i) - a * mu p ((s.erase i).erase j) =
          (mu p (s.erase i) - lin (1 - 2 * p j k) * mu p ((s.erase i).erase j)) +
            C (1 / 2 - 2 * p j k) * X * mu p ((s.erase i).erase j) := by
        rw [lin, a, b]
        simp only [C_sub, C_mul, C_1, show (C 2 : ℝ[X]) = 2 from rfl]
        linear_combination -(X * mu p ((s.erase i).erase j)) * half
      rw [e]
      exact h1.add (((Nonneg.C (by linarith)).mul nonneg_X).mul (mu_nonneg hs'.toSystem))
    have e : mu p s - lin (1 - 2 * p i j) * mu p (s.erase i) =
        C (2 * p i j) * X * (mu p (s.erase i) - a * mu p ((s.erase i).erase j)) := by
      rw [mu_end h.toSystem hi hj hij he, two_mul_u_eq, w_eq_lin, lin, lin, a, b]
      simp only [C_sub, C_mul, C_1, show (C 2 : ℝ[X]) = 2 from rfl]
      linear_combination C (p i j) * X ^ 2 * mu p ((s.erase i).erase j) * half
    rw [e]
    rcases eq_or_ne (p i j) 0 with h0 | h0
    · rw [h0, mul_zero, C_0, zero_mul, zero_mul]
      exact Nonneg.zero
    · exact ((Nonneg.C (by linarith)).mul nonneg_X).mul (key h0)

/-! ### The product -/

lemma rest_erase (hi : i ∈ s) (hij : j ≠ i) : rest p (s.erase i) j = rest p s j + p j i := by
  have h1 : i ∈ s.erase j := mem_erase.mpr ⟨hij.symm, hi⟩
  rw [rest, rest, ← add_sum_erase _ _ h1, erase_right_comm]
  ring

lemma rest_end (hj : j ∈ s) (hij : i ≠ j) (he : End p s i j) : rest p s i = 1 - p i j := by
  rw [rest, sum_eq_single_of_mem j (mem_erase.mpr ⟨hij.symm, hj⟩) fun k hk hkj ↦
    he k (mem_of_mem_erase hk) (ne_of_mem_erase hk) hkj]

/-- The other factors. -/
noncomputable def others (p : I → I → ℝ) (s : Finset I) (i j : I) : ℝ[X] :=
  ∏ k ∈ (s.erase i).erase j, lin (rest p s k)

lemma linProd_eq (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j) :
    linProd p s = lin (rest p s i) * (lin (rest p s j) * others p s i j) := by
  rw [linProd, others, ← mul_prod_erase s _ hi, ← mul_prod_erase (s.erase i) _
    (mem_erase.mpr ⟨hij.symm, hj⟩)]

lemma linProd_erase (symm : ∀ i j, p i j = p j i) (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j)
    (he : End p s i j) :
    linProd p (s.erase i) = lin (rest p s j + p i j) * others p s i j := by
  rw [linProd, others, ← mul_prod_erase (s.erase i) _ (mem_erase.mpr ⟨hij.symm, hj⟩),
    rest_erase hi hij.symm, symm j i]
  refine congrArg _ (prod_congr rfl fun k hk ↦ ?_)
  have hk' := mem_erase.mp (mem_of_mem_erase hk)
  rw [rest_erase hi hk'.1, symm k i, he k hk'.2 hk'.1 (ne_of_mem_erase hk), add_zero]

/-- Every coefficient of the matching polynomial is at least the coefficient of the product. -/
def Above (p : I → I → ℝ) (s : Finset I) : Prop := Nonneg (mu p s - linProd p s)

/-- A row without conflicts. -/
lemma above_single (h : Halves p v s) (hi : i ∈ s) (he : ∀ k ∈ s, k ≠ i → p i k = 0)
    (ih : Above p (s.erase i)) : Above p s := by
  have e1 : rest p s i = 1 := by
    rw [rest, sum_eq_zero fun k hk ↦ he k (mem_of_mem_erase hk) (ne_of_mem_erase hk), sub_zero]
  have e2 : linProd p s = w * linProd p (s.erase i) := by
    rw [linProd, linProd, ← mul_prod_erase s _ hi, e1, w_eq_lin]
    refine congrArg _ (prod_congr rfl fun k hk ↦ ?_)
    rw [rest_erase hi (ne_of_mem_erase hk), h.symm k i,
      he k (mem_of_mem_erase hk) (ne_of_mem_erase hk), add_zero]
  rw [Above, mu_single h.toSystem hi he, e2, ← mul_sub]
  exact (nonneg_a.add nonneg_b).mul ih

/-- Two rows with a conflict only between them. -/
lemma above_pair (h : Halves p v s) (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j) (he : End p s i j)
    (he' : End p s j i) (ih : Above p ((s.erase i).erase j)) : Above p s := by
  have hs := h.mono (erase_subset i s)
  have hj' : j ∈ s.erase i := mem_erase.mpr ⟨hij.symm, hj⟩
  have p0 := h.nonneg i hi j hj hij
  have p1 : p i j ≤ 1 := by
    have h1 := h.rest_nonneg hi
    rw [rest_end hj hij he] at h1
    linarith
  have e1 : mu p (s.erase i) = w * mu p ((s.erase i).erase j) :=
    mu_single hs.toSystem hj' fun k hk hkj ↦
      he' k (mem_of_mem_erase hk) hkj (ne_of_mem_erase hk)
  have e2 : others p s i j = linProd p ((s.erase i).erase j) := by
    refine prod_congr rfl fun k hk ↦ ?_
    have hkj := ne_of_mem_erase hk
    have hk' := mem_erase.mp (mem_of_mem_erase hk)
    rw [rest_erase hj' hkj, rest_erase hi hk'.1, h.symm k i, h.symm k j, he k hk'.2 hk'.1 hkj,
      he' k hk'.2 hkj hk'.1, add_zero, add_zero]
  have e : mu p s - linProd p s = (1 + C (2 * (1 - p i j)) * X + C (1 - p i j) * X ^ 2) *
      (mu p ((s.erase i).erase j) - linProd p ((s.erase i).erase j)) +
        C (p i j * (1 - p i j)) * X ^ 2 * linProd p ((s.erase i).erase j) := by
    rw [mu_end h.toSystem hi hj hij he, e1, linProd_eq hi hj hij, rest_end hj hij he,
      rest_end hi hij.symm he', h.symm j i, e2, two_mul_u_eq, w_eq, lin]
    simp only [C_sub, C_mul, C_1, show (C 2 : ℝ[X]) = 2 from rfl]
    ring
  rw [Above, e]
  refine ((Nonneg.add (Nonneg.one.add ((Nonneg.C ?_).mul nonneg_X))
    ((Nonneg.C ?_).mul (nonneg_X.pow 2))).mul ih).add
      (((Nonneg.C (mul_nonneg p0 ?_)).mul (nonneg_X.pow 2)).mul
        (hs.mono (erase_subset _ _)).nonneg_linProd)
  all_goals linarith

/-- The end of a path whose next conflict has at least the same probability. -/
lemma above_end (h : Halves p v s) (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j) (he : End p s i j)
    (hp : p i j ≤ 1 / 4) (hq : p i j ≤ 1 - rest p s j - p i j) (ih : Above p (s.erase i)) :
    Above p s := by
  have p0 := h.nonneg i hi j hj hij
  have e : mu p s - linProd p s = (mu p s - lin (1 - 2 * p i j) * mu p (s.erase i)) +
      lin (1 - 2 * p i j) * (mu p (s.erase i) - linProd p (s.erase i)) +
        C (p i j * (1 - rest p s j - p i j - p i j)) * X ^ 2 * others p s i j := by
    rw [linProd_erase h.symm hi hj hij he, linProd_eq hi hj hij, rest_end hj hij he]
    simp only [lin, C_sub, C_mul, C_1, C_add, show (C 2 : ℝ[X]) = 2 from rfl]
    ring
  rw [Above, e]
  refine ((mul_mu_le h hi hj hij he hp).add ((nonneg_lin (by linarith)).mul ih)).add
    (((Nonneg.C (mul_nonneg p0 (by linarith))).mul (nonneg_X.pow 2)).mul
      (nonneg_prod fun k hk ↦ nonneg_lin (h.rest_nonneg ?_)))
  exact mem_of_mem_erase (mem_of_mem_erase hk)

/-! ### A new value for one pair -/

/-- The value for the pair `i`, `j` is replaced by `t`. -/
def put (p : I → I → ℝ) (i j : I) (t : ℝ) (k l : I) : ℝ :=
  if (k = i ∧ l = j) ∨ (k = j ∧ l = i) then t else p k l

lemma put_self (t : ℝ) : put p i j t i j = t := ite_eq_left (.inl ⟨rfl, rfl⟩)

lemma put_of_ne {t : ℝ} {k l : I} (h : ¬ ((k = i ∧ l = j) ∨ (k = j ∧ l = i))) :
    put p i j t k l = p k l := ite_eq_right h

lemma put_symm (symm : ∀ i j, p i j = p j i) (t : ℝ) (k l : I) :
    put p i j t k l = put p i j t l k := by
  unfold put
  rw [symm k l]
  exact if_congr (by tauto) rfl rfl

lemma put_eq (symm : ∀ i j, p i j = p j i) : put p i j (p i j) = p := by
  funext k l
  unfold put
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [rfl, symm _ _]
  · rfl

lemma Halves.put (h : Halves p v s) (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j) (hp : p i j ≠ 0)
    {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1 / 4) : Halves (put p i j t) v s := by
  have h1 := h.half_le hi hj hij hp
  have h2 := h.half_le hj hi hij.symm (by rwa [h.symm j i])
  have h3 : 1 / 4 ≤ v i j * v j i := by nlinarith
  refine ⟨⟨put_symm h.symm t, fun k hk l hl hkl ↦ ?_, h.weight_nonneg, fun k hk l hl hkl ↦ ?_,
    fun k hk l hl hkl ↦ ?_, h.sum_le⟩, h.half⟩
  all_goals
    unfold ClearRows.Links.put
    split_ifs with h4
  · exact t0
  · exact h.nonneg k hk l hl hkl
  · rcases h4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith
  · exact h.le_mul k hk l hl hkl
  · rcases h4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith
  · exact h.le_half k hk l hl hkl

lemma mu_put (symm : ∀ i j, p i j = p j i) (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j) (t : ℝ) :
    mu (put p i j t) s =
      mu (put p i j 0) s - 2 * u * (C t * mu p ((s.erase i).erase j)) := by
  have ne {r : ℝ} {k l : I} (hk : k ∈ (s.erase i).erase j) : put p i j r l k = p l k := by
    have h1 := ne_of_mem_erase hk
    have h2 := ne_of_mem_erase (mem_of_mem_erase hk)
    exact put_of_ne (by simp [h1, h2])
  have e {r : ℝ} {T : Finset I} (hT : T ⊆ (s.erase i).erase j) : mu (put p i j r) T = mu p T :=
    mu_congr (put_symm symm r) symm fun k _ l hl _ ↦ ne (hT hl)
  have key (r : ℝ) : mu (put p i j r) s =
      (w ^ 2 - 2 * u * C r) * mu p ((s.erase i).erase j) -
        2 * u * w * ∑ k ∈ (s.erase i).erase j, C (p i k) * mu p (((s.erase i).erase j).erase k) -
          2 * u * w * ∑ l ∈ (s.erase i).erase j, C (p j l) * mu p (((s.erase i).erase j).erase l) +
            4 * u ^ 2 * ∑ k ∈ (s.erase i).erase j, ∑ l ∈ ((s.erase i).erase j).erase k,
              C (p i k) * C (p j l) * mu p ((((s.erase i).erase j).erase k).erase l) := by
    rw [mu_eq_expandTwo (put_symm symm r) hi hj hij, expandTwo, put_self, e subset_rfl]
    refine congrArg₂ _ (congrArg₂ _ (congrArg _ (congrArg _ (sum_congr rfl fun k hk ↦ ?_)))
      (congrArg _ (sum_congr rfl fun l hl ↦ ?_)))
        (congrArg _ (sum_congr rfl fun k hk ↦ sum_congr rfl fun l hl ↦ ?_))
    · rw [ne hk, e (erase_subset _ _)]
    · rw [ne hl, e (erase_subset _ _)]
    · rw [ne hk, ne (mem_of_mem_erase hl), e ((erase_subset _ _).trans (erase_subset _ _))]
  rw [key t, key 0, C_0]
  ring

lemma rest_put (hj : j ∈ s) (hij : i ≠ j) (t : ℝ) :
    rest (put p i j t) s i = rest (put p i j 0) s i - t := by
  have h1 : j ∈ s.erase i := mem_erase.mpr ⟨hij.symm, hj⟩
  have e (r : ℝ) : rest (put p i j r) s i = 1 - (r + ∑ k ∈ (s.erase i).erase j, p i k) := by
    rw [rest, ← add_sum_erase _ _ h1, put_self, sum_congr rfl fun k hk ↦ ?_]
    exact put_of_ne (by simp [ne_of_mem_erase hk, hij])
  rw [e, e]
  ring

lemma put_comm (t : ℝ) : put p i j t = put p j i t := by
  funext k l
  exact if_congr or_comm rfl rfl

lemma others_put (t : ℝ) : others (put p i j t) s i j = others p s i j := by
  refine prod_congr rfl fun k hk ↦ congrArg _ (congrArg _ (sum_congr rfl fun l _ ↦ ?_))
  have h1 := ne_of_mem_erase hk
  have h2 := ne_of_mem_erase (mem_of_mem_erase hk)
  exact put_of_ne (by simp [h1, h2])

/-- The difference is concave in one value, so it is enough to know its sign at `0` and
at `1 / 4`. -/
lemma above_of_put (h : Halves p v s) (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j)
    (hp : p i j ≤ 1 / 4) (h0 : Above (put p i j 0) s) (h1 : Above (put p i j (1 / 4)) s) :
    Above p s := by
  have p0 := h.nonneg i hi j hj hij
  have r (t : ℝ) : linProd (put p i j t) s = lin (rest (put p i j 0) s i - t) *
      (lin (rest (put p i j 0) s j - t) * others p s i j) := by
    rw [linProd_eq hi hj hij, rest_put hj hij, others_put, put_comm t, rest_put hi hij.symm,
      put_comm 0]
  have e : mu p s - linProd p s =
      C (1 - 4 * p i j) * (mu (put p i j 0) s - linProd (put p i j 0) s) +
        C (4 * p i j) * (mu (put p i j (1 / 4)) s - linProd (put p i j (1 / 4)) s) +
          C (p i j * (1 / 4 - p i j)) * X ^ 2 * others p s i j := by
    have e1 : mu p s = _ := (congrArg (mu · s) (put_eq h.symm).symm).trans
      (mu_put h.symm hi hj hij _)
    have e2 : linProd p s = _ := (congrArg (linProd · s) (put_eq h.symm).symm).trans (r _)
    rw [e1, e2, mu_put h.symm hi hj hij (1 / 4), r 0, r (1 / 4)]
    have h2 : C (1 / 4 : ℝ) * 4 = 1 := by
      rw [show (4 : ℝ[X]) = C 4 from rfl, ← C_mul]
      norm_num
    simp only [lin, C_sub, C_mul, C_1, C_0, show (C 4 : ℝ[X]) = 4 from rfl]
    generalize C (1 / 4 : ℝ) = c at *
    linear_combination (2 * u * C (p i j) * mu p ((s.erase i).erase j) -
      C (p i j) * X * others p s i j * (2 + (C (rest (put p i j 0) s i) +
        C (rest (put p i j 0) s j)) * X) + C (p i j) * c * X ^ 2 * others p s i j) * h2
  rw [Above, e]
  exact (((Nonneg.C (by linarith)).mul h0).add ((Nonneg.C (by linarith)).mul h1)).add
    (((Nonneg.C (mul_nonneg p0 (by linarith))).mul (nonneg_X.pow 2)).mul
      (nonneg_prod fun k hk ↦ nonneg_lin (h.rest_nonneg (mem_of_mem_erase (mem_of_mem_erase hk)))))

/-! ### The bound -/

/-- A row with one conflict. -/
lemma above_of_end (h : Halves p v s) (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j) (he : End p s i j)
    (hp : p i j ≠ 0) (ih : ∀ t ⊂ s, ∀ q, Halves q v t → Above q t) : Above p s := by
  have hj' : j ∈ s.erase i := mem_erase.mpr ⟨hij.symm, hj⟩
  have lt : (s.erase i).erase j ⊂ s := (erase_ssubset hj').trans (erase_ssubset hi)
  by_cases he' : End p s j i
  · exact above_pair h hi hj hij he he' (ih _ lt _ (h.mono lt.subset))
  unfold End at he'
  push Not at he'
  obtain ⟨k, hk, hkj, hki, hjk⟩ := he'
  have p1 : p i j ≤ 1 / 4 := by
    rw [h.symm i j]
    exact h.le_quarter hj hi hk hij.symm hkj.symm hki.symm hjk
  have third := h.third hj hi hk hij.symm hkj.symm hki.symm (by rwa [h.symm j i]) hjk
  have e1 (t : ℝ) (l : I) : put p j k t i l = p i l := put_of_ne (by simp [hij, hki.symm])
  have e2 (t : ℝ) : End (put p j k t) s i j := fun l hl hli hlj ↦ (e1 t l).trans (he l hl hli hlj)
  refine above_of_put h hj hk hkj.symm
    (h.le_quarter hj hk hi hkj.symm hij.symm hki (by rwa [h.symm j i])) ?_ ?_
  · have h' := h.put hj hk hkj.symm hjk le_rfl (by norm_num)
    refine above_pair h' hi hj hij (e2 0) (fun l hl hlj hli ↦ ?_) (ih _ lt _ (h'.mono lt.subset))
    by_cases hlk : l = k
    · rw [hlk, put_self]
    · rw [put_of_ne (by simp [hlk, hkj.symm]), third l hl hlj hli hlk]
  · have h' := h.put hj hk hkj.symm hjk (by norm_num : (0 : ℝ) ≤ 1 / 4) le_rfl
    refine above_end h' hi hj hij (e2 _) (by rwa [e1]) ?_
      (ih _ (erase_ssubset hi) _ (h'.mono (erase_subset _ _)))
    have h1 : put p j k (1 / 4) j i + put p j k (1 / 4) j k ≤
        ∑ l ∈ s.erase j, put p j k (1 / 4) j l := by
      rw [← sum_pair hki.symm]
      refine sum_le_sum_of_subset_of_nonneg (fun l hl ↦ ?_) fun l hl _ ↦
        h'.nonneg j hj l (mem_of_mem_erase hl) (ne_of_mem_erase hl).symm
      rcases mem_insert.mp hl with rfl | hl
      · exact mem_erase.mpr ⟨hij, hi⟩
      · rw [mem_singleton.mp hl]
        exact mem_erase.mpr ⟨hkj, hk⟩
    rw [put_symm h.symm _ j i, put_self, e1] at h1
    rw [rest, e1]
    linarith

lemma ring_sub_pow (n : ℕ) : Nonneg (ring n - a ^ n) := by
  rw [ring]
  split_ifs with h
  · rw [h, pow_zero, sub_self]
    exact Nonneg.zero
  · rw [add_sub_cancel_left]
    exact nonneg_b.pow _

/-- The pairs with a value different from `0` and `1 / 4`. -/
noncomputable def between (p : I → I → ℝ) (s : Finset I) : Finset (I × I) :=
  {x ∈ s ×ˢ s | x.1 ≠ x.2 ∧ p x.1 x.2 ≠ 0 ∧ p x.1 x.2 ≠ 1 / 4}

lemma between_put (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j) (h0 : p i j ≠ 0) (h1 : p i j ≠ 1 / 4)
    {t : ℝ} (ht : t = 0 ∨ t = 1 / 4) : #(between (put p i j t) s) < #(between p s) := by
  have no : ¬ (t ≠ 0 ∧ t ≠ 1 / 4) := by tauto
  refine card_lt_card ((ssubset_iff_of_subset fun x hx ↦ ?_).mpr ⟨(i, j), ?_, ?_⟩)
  · obtain ⟨hx, hne, h2⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨hx, hne, ?_⟩
    by_cases h3 : (x.1 = i ∧ x.2 = j) ∨ (x.1 = j ∧ x.2 = i)
    · rw [put, ite_eq_left h3] at h2
      exact absurd h2 no
    · rwa [put_of_ne h3] at h2
  · exact mem_filter.mpr ⟨mk_mem_product hi hj, hij, h0, h1⟩
  · intro h
    have h2 := (mem_filter.mp h).2.2
    dsimp only at h2
    rw [put_self] at h2
    exact no h2

/-- **The matching polynomial and the product.** -/
theorem prod_le_mu (h : Halves p v s) : Nonneg (mu p s - ∏ i ∈ s, lin (rest p s i)) := by
  change Above p s
  induction s using Finset.strongInduction generalizing p with
  | _ s ih =>
  induction hn : #(between p s) using Nat.strong_induction_on generalizing p with
  | _ n ihn =>
  subst hn
  by_cases h1 : ∃ i ∈ s, ∀ k ∈ s, k ≠ i → p i k = 0
  · obtain ⟨i, hi, he⟩ := h1
    exact above_single h hi he (ih _ (erase_ssubset hi) (h.mono (erase_subset _ _)))
  push Not at h1
  by_cases h2 : ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ p i j ≠ 0 ∧ End p s i j
  · obtain ⟨i, hi, j, hj, hij, hp, he⟩ := h2
    exact above_of_end h hi hj hij he hp fun t ht q hq ↦ ih t ht hq
  have two {i j : I} (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j) (hp : p i j ≠ 0) :
      ∃ k ∈ s, k ≠ i ∧ k ≠ j ∧ p i k ≠ 0 := by
    by_contra h3
    push Not at h3
    exact h2 ⟨i, hi, j, hj, hij, hp, h3⟩
  have quarter {i j : I} (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j) (hp : p i j ≠ 0) :
      p i j ≤ 1 / 4 := by
    obtain ⟨k, hk, hki, hkj, h3⟩ := two hi hj hij hp
    exact h.le_quarter hi hj hk hij hki.symm hkj.symm h3
  by_cases h3 : ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ p i j ≠ 0 ∧ p i j ≠ 1 / 4
  · obtain ⟨i, hi, j, hj, hij, h4, h5⟩ := h3
    exact above_of_put h hi hj hij (quarter hi hj hij h4)
      (ihn _ (between_put hi hj hij h4 h5 (.inl rfl))
        (h.put hi hj hij h4 le_rfl (by norm_num)) rfl)
      (ihn _ (between_put hi hj hij h4 h5 (.inr rfl))
        (h.put hi hj hij h4 (by norm_num) le_rfl) rfl)
  -- All conflicts have probability `1 / 4`, and every row has two of them.
  push Not at h3
  have e : linProd p s = a ^ #s := by
    refine prod_eq_pow_card fun i hi ↦ ?_
    obtain ⟨j, hj, hji, hp⟩ := h1 i hi
    obtain ⟨k, hk, hki, hkj, hp'⟩ := two hi hj hji.symm hp
    rw [rest, sum_eq_add j k hkj.symm (fun l hl hne ↦
        h.third hi hj hk hji.symm hki.symm hkj.symm hp hp' l (mem_of_mem_erase hl)
          (ne_of_mem_erase hl) hne.1 hne.2)
      (fun h4 ↦ absurd (mem_erase.mpr ⟨hji, hj⟩) h4) (fun h4 ↦ absurd (mem_erase.mpr ⟨hki, hk⟩) h4),
      h3 i hi j hj hji.symm hp, h3 i hi k hk hki.symm hp', lin, a, b]
    norm_num
  rw [Above, e, ← sub_add_sub_cancel (mu p s) (ring #s)]
  exact ((bound (#s + 1)) p v s h.toSystem (Nat.lt_succ_self _)).add (ring_sub_pow _)

end ClearRows.Links
