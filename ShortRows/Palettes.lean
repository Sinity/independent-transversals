module

public import ShortRows.Marks
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Several independent sets of marks

`mean p F` is the mean of `F ω` for independent sets `ω 0, ω 1, …` of marked labels, where the
labels in `ω i` are marked with probability `p i`.
-/

@[expose] public section

namespace ShortRows

open Finset
open scoped Classical

variable {V : Type*} [Fintype V]

/-- The mean over `m` independent sets of marked labels. -/
noncomputable def mean (p : ℕ → ℝ) {m : ℕ} (F : (Fin m → Finset V) → ℝ) : ℝ :=
  ∑ ω, (∏ i : Fin m, prob (p i) (ω i)) * F ω

theorem mean_mono {p : ℕ → ℝ} (h0 : ∀ i, 0 ≤ p i) (h1 : ∀ i, p i ≤ 1) {m : ℕ}
    {F F' : (Fin m → Finset V) → ℝ} (h : ∀ ω, F ω ≤ F' ω) : mean p F ≤ mean p F' :=
  sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left (h ω)
    (prod_nonneg fun i _ ↦ prob_nonneg (h0 i) (h1 i) _)

theorem mean_sum {p : ℕ → ℝ} {m : ℕ} {ι : Type*} (s : Finset ι)
    (F : ι → (Fin m → Finset V) → ℝ) :
    mean p (fun ω ↦ ∑ i ∈ s, F i ω) = ∑ i ∈ s, mean p (F i) := by
  simp only [mean, mul_sum]; exact sum_comm

theorem mean_mul_left {p : ℕ → ℝ} {m : ℕ} (c : ℝ) (F : (Fin m → Finset V) → ℝ) :
    mean p (fun ω ↦ c * F ω) = c * mean p F := by
  simp only [mean, mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring

/-- The last set of marks may be drawn first. -/
theorem mean_succ (p : ℕ → ℝ) {m : ℕ} (F : (Fin (m + 1) → Finset V) → ℝ) :
    mean p F = ∑ P : Finset V, prob (p m) P *
      mean p fun ω : Fin m → Finset V ↦ F (Fin.snoc ω P) := by
  rw [mean, ← (Fin.snocEquiv fun _ : Fin (m + 1) ↦ Finset V).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun P _ ↦ ?_
  rw [mean, mul_sum]
  refine sum_congr rfl fun ω _ ↦ ?_
  have : (Fin.snocEquiv fun _ : Fin (m + 1) ↦ Finset V) (P, ω)
      = (Fin.snoc ω P : Fin (m + 1) → Finset V) := rfl
  rw [this, Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
  ring

/-- The probability that each label `v` of `Y` lies in the set `ω (g v)`. -/
theorem mean_prod_mem (p : ℕ → ℝ) {m : ℕ} (Y : Finset V) (g : Y → Fin m) :
    mean p (fun ω ↦ ∏ v : Y, if (v : V) ∈ ω (g v) then (1 : ℝ) else 0) = ∏ v : Y, p (g v) := by
  have h1 : ∀ ω : Fin m → Finset V, (∏ v : Y, if (v : V) ∈ ω (g v) then (1 : ℝ) else 0)
      = ∏ i, if (Y.attach.filter fun v ↦ g v = i).image Subtype.val ⊆ ω i ∧
          Disjoint (ω i) ∅ then (1 : ℝ) else 0 := by
    intro ω
    rw [prod_ite_zero, prod_ite_zero]
    simp only [prod_const_one]
    congr 1
    simp only [mem_univ, true_imp_iff, disjoint_empty_right, and_true, image_subset_iff,
      mem_filter, mem_attach, true_and]
    exact propext ⟨fun h i v e ↦ e ▸ h v, fun h v ↦ h _ v rfl⟩
  simp_rw [mean, h1, ← prod_mul_distrib]
  have h2 := prod_univ_sum (fun _ : Fin m ↦ (univ : Finset (Finset V))) fun i P ↦
    prob (p i) P * if (Y.attach.filter fun v ↦ g v = i).image Subtype.val ⊆ P ∧
      Disjoint P ∅ then (1 : ℝ) else 0
  rw [Fintype.piFinset_univ] at h2
  rw [← h2]
  simp_rw [sum_prob_subset_disjoint _ (disjoint_empty_right _)]
  simp only [card_empty, pow_zero, mul_one]
  rw [← prod_fiberwise (univ : Finset Y) g fun v ↦ p (g v)]
  refine prod_congr rfl fun i _ ↦ ?_
  rw [card_image_of_injective _ Subtype.val_injective, prod_congr rfl
    (g := fun _ ↦ p i) fun v hv ↦ by rw [(mem_filter.mp hv).2], prod_const]
  rfl

/-- Independence of the marks of different labels. -/
theorem mean_prod_sum (p : ℕ → ℝ) {m : ℕ} (c : V → Fin m → ℝ) (Y : Finset V) :
    mean p (fun ω ↦ ∏ v ∈ Y, ∑ i, c v i * (if v ∈ ω i then 1 else 0))
      = ∏ v ∈ Y, ∑ i, c v i * p i := by
  have h : ∀ ω : Fin m → Finset V, ∏ v ∈ Y, ∑ i, c v i * (if v ∈ ω i then (1 : ℝ) else 0)
      = ∑ g : Y → Fin m, (∏ v : Y, c v (g v)) *
          ∏ v : Y, if (v : V) ∈ ω (g v) then (1 : ℝ) else 0 := by
    intro ω
    rw [← prod_coe_sort Y fun v ↦ ∑ i, c v i * (if v ∈ ω i then (1 : ℝ) else 0), prod_univ_sum,
      Fintype.piFinset_univ]
    exact sum_congr rfl fun g _ ↦ prod_mul_distrib
  simp_rw [h, mean_sum, mean_mul_left, mean_prod_mem, ← prod_mul_distrib]
  have := prod_univ_sum (fun _ : Y ↦ (univ : Finset (Fin m))) fun (v : Y) i ↦ c v i * p i
  rw [Fintype.piFinset_univ] at this
  rw [← this, ← prod_coe_sort Y fun v ↦ ∑ i, c v i * p i]

end ShortRows
