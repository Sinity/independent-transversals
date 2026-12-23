module

public import ClawFree.Capacity
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Nonnegative numbers

The bound of `ClawFree.Capacity` for nonnegative vectors and nonnegative log-concave sequences
without internal zeros. Add `t > 0` to all entries of the vectors and to all quotients of
consecutive members of the sequences. This makes everything positive, preserves log-concavity, and
does not decrease `mixed`. Then let `t` tend to `0`.
-/

public section

namespace ClawFree

open Filter Finset Topology

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {b : ι → ℕ → ℝ}

theorem mixed_nonneg {R : List (ι → ℝ)} (hR : ∀ u ∈ R, ∀ r, 0 ≤ u r) :
    ∀ {b : ι → ℕ → ℝ}, (∀ j k, 0 ≤ b j k) → 0 ≤ mixed b R := by
  induction R with
  | nil => exact fun hb ↦ prod_nonneg fun j _ ↦ hb j 0
  | cons u R ih =>
    intro b hb
    rw [mixed_cons]
    exact sum_nonneg fun r _ ↦ mul_nonneg (hR u List.mem_cons_self r)
      (ih (fun v hv ↦ hR v (List.mem_cons_of_mem _ hv)) fun j k ↦ hb j _)

theorem mixed_mono {L R : List (ι → ℝ)}
    (h : List.Forall₂ (fun u v ↦ ∀ r, 0 ≤ u r ∧ u r ≤ v r) L R) :
    ∀ {b b' : ι → ℕ → ℝ}, (∀ j k, 0 ≤ b j k) → (∀ j k, b j k ≤ b' j k) →
      mixed b L ≤ mixed b' R := by
  induction h with
  | nil => exact fun hb h ↦ prod_le_prod₀ (fun j _ ↦ hb j 0) fun j _ ↦ h j 0
  | @cons u v L R huv hLR ih =>
    intro b b' hb h
    have hL : ∀ u ∈ L, ∀ r, 0 ≤ u r := by
      intro u hu
      obtain ⟨hl, hg⟩ := List.forall₂_iff_get.mp hLR
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu
      exact fun r ↦ (hg i hi (hl ▸ hi) r).1
    rw [mixed_cons, mixed_cons]
    refine sum_le_sum fun r _ ↦ ?_
    exact mul_le_mul (huv r).2 (ih (fun j k ↦ hb j _) fun j k ↦ h j _)
      (mixed_nonneg hL fun j k ↦ hb j _) ((huv r).1.trans (huv r).2)

private theorem continuous_mixed {R : List (ℝ → ι → ℝ)}
    (hR : ∀ u ∈ R, ∀ r, Continuous fun t ↦ u t r) :
    ∀ {b : ℝ → ι → ℕ → ℝ}, (∀ j k, Continuous fun t ↦ b t j k) →
      Continuous fun t ↦ mixed (b t) (R.map fun u ↦ u t) := by
  induction R with
  | nil => exact fun hb ↦ continuous_finsetProd _ fun j _ ↦ hb j 0
  | cons u R ih =>
    intro b hb
    simp only [List.map_cons, mixed_cons]
    exact continuous_finsetSum _ fun r _ ↦ (hR u List.mem_cons_self r).mul
      (ih (fun v hv ↦ hR v (List.mem_cons_of_mem _ hv)) fun j k ↦ hb j _)

/-- The sequences with `t` added to all quotients of consecutive members. -/
private noncomputable def raise (b : ι → ℕ → ℝ) (t : ℝ) (j : ι) (k : ℕ) : ℝ :=
  ∏ i ∈ range k, (b j (i + 1) / b j i + t)

omit [DecidableEq ι] [Fintype ι] in
private theorem raise_zero (h0 : ∀ j, b j 0 = 1) (hzero : ∀ j k, b j k = 0 → b j (k + 1) = 0)
    (j : ι) (k : ℕ) : raise b 0 j k = b j k := by
  induction k with
  | zero => rw [raise, range_zero, prod_empty, h0]
  | succ k ih =>
    rw [raise, prod_range_succ, ← raise, ih, add_zero]
    by_cases h : b j k = 0
    · rw [h, hzero j k h, zero_mul]
    · exact mul_div_cancel₀ _ h

omit [DecidableEq ι] [Fintype ι] in
private theorem good_raise (hb : ∀ j k, 0 ≤ b j k) (hzero : ∀ j k, b j k = 0 → b j (k + 1) = 0)
    (hlog : ∀ j k, b j k * b j (k + 2) ≤ b j (k + 1) ^ 2) {t : ℝ} (ht : 0 < t) :
    Good (raise b t) := by
  have hpos : ∀ j i, 0 < b j (i + 1) / b j i + t := fun j i ↦
    add_pos_of_nonneg_of_pos (div_nonneg (hb j _) (hb j _)) ht
  intro j k
  refine ⟨prod_pos fun i _ ↦ hpos j i, ?_⟩
  have h : b j (k + 2) / b j (k + 1) ≤ b j (k + 1) / b j k := by
    by_cases h1 : b j (k + 1) = 0
    · rw [h1, div_zero, zero_div]
    · have h0 : b j k ≠ 0 := fun h ↦ h1 (hzero j k h)
      rw [div_le_div_iff₀ ((hb j _).lt_of_ne' h1) ((hb j _).lt_of_ne' h0)]
      linarith [hlog j k]
  have h1 : raise b t j (k + 1) = raise b t j k * (b j (k + 1) / b j k + t) :=
    prod_range_succ _ _
  have h2 : raise b t j (k + 2) = raise b t j (k + 1) * (b j (k + 2) / b j (k + 1) + t) :=
    prod_range_succ _ _
  have h3 : 0 < raise b t j k := prod_pos fun i _ ↦ hpos j i
  rw [h2, h1]
  have h4 := mul_le_mul_of_nonneg_left (add_le_add_left h t)
    (mul_nonneg (sq_nonneg (raise b t j k)) (hpos j k).le)
  linarith

/-- **The bound for nonnegative numbers.** -/
theorem div_pow_le_mixed_of_nonneg [Nonempty ι] (hb : ∀ j k, 0 ≤ b j k) (h0 : ∀ j, b j 0 = 1)
    (hzero : ∀ j k, b j k = 0 → b j (k + 1) = 0)
    (hlog : ∀ j k, b j k * b j (k + 2) ≤ b j (k + 1) ^ 2) {n : ℕ} {a : Fin n → ι → ℝ} {c : ℝ}
    (ha : ∀ i r, 0 ≤ a i r) (h : ∀ x : Fin n → ℝ, (∀ i, 0 < x i) →
      c * ∏ i, x i ≤ mixed b (List.replicate n (∑ i, x i • a i))) :
    c / n ^ n ≤ mixed b (List.ofFn a) := by
  let R : List (ℝ → ι → ℝ) := List.ofFn fun i t r ↦ a i r + t
  have hR : ∀ t, R.map (fun u ↦ u t) = List.ofFn fun i r ↦ a i r + t := fun t ↦ by
    simp only [R, List.map_ofFn]
    rfl
  have hcont : Continuous fun t ↦ mixed (raise b t) (R.map fun u ↦ u t) := by
    refine continuous_mixed (fun u hu r ↦ ?_) fun j k ↦
      continuous_finsetProd _ fun i _ ↦ continuous_const.add continuous_id
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).mp hu
    exact continuous_const.add continuous_id
  have hlim : mixed (raise b 0) (R.map fun u ↦ u 0) = mixed b (List.ofFn a) := by
    rw [hR, show raise b 0 = b from funext₂ (raise_zero h0 hzero)]
    simp only [add_zero]
  rw [← hlim]
  refine ge_of_tendsto (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall (s := Set.Ioi (0 : ℝ)) fun t ht ↦ ?_)
  have ht : 0 < t := ht
  have key := div_pow_le_mixed (good_raise hb hzero hlog ht) (a := fun i r ↦ a i r + t) (R := [])
    (c := c) (fun i r ↦ add_pos_of_nonneg_of_pos (ha i r) ht) (by simp) fun x hx ↦ ?_
  · rwa [List.append_nil, ← hR] at key
  · rw [List.append_nil]
    refine (h x hx).trans (mixed_mono ?_ hb fun j k ↦ ?_)
    · refine List.forall₂_iff_get.mpr ⟨by simp, fun i h1 h2 r ↦ ?_⟩
      simp only [List.get_eq_getElem, List.getElem_replicate, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul]
      exact ⟨sum_nonneg fun i _ ↦ mul_nonneg (hx i).le (ha i r),
        sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ht.le) (hx i).le⟩
    · rw [← raise_zero h0 hzero j k]
      exact prod_le_prod₀ (fun i _ ↦ by rw [add_zero]; exact div_nonneg (hb j _) (hb j _))
        fun i _ ↦ by linarith

end ClawFree
