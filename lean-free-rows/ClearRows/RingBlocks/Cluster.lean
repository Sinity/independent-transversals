module

public import ClearRows.RingBlocks.Cross
public import ClearRows.RingBlocks.Growth
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The bound for all blocks

* `clean_le`: a new block adds only the added conflicts that it is part of.
* `le_mean`: the lower bound for the choices without added conflicts.
-/

@[expose] public section

namespace ClearRows.RingBlocks

open Finset Function NearRing

variable {n : ℕ} [NeZero n] {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {a : ZMod n → V → Bool} {P : ZMod n → V → ℝ} {β : ZMod n → ℕ} {b : Bool}
  {w : ZMod n × Bool → ZMod n → Bool} {S : Finset (ZMod n × Bool)}

open scoped Classical in
/-- There are no added conflicts in the blocks `T`. -/
noncomputable def clean (G : SimpleGraph V) (a : ZMod n → V → Bool) (β : ZMod n → ℕ) (T : Finset ℕ)
    (x : ZMod n → V) : ℝ :=
  if ∀ u v, β u ∈ T → β v ∈ T → ¬ Added G a u v (x u) (x v) then 1 else 0

omit [Fintype V] in
lemma clean_nonneg (T : Finset ℕ) (x : ZMod n → V) : 0 ≤ clean G a β T x := by
  unfold clean
  split_ifs <;> norm_num

omit [Fintype V] in
lemma clean_anti {T T' : Finset ℕ} (hT : T' ⊆ T) (x : ZMod n → V) :
    clean G a β T x ≤ clean G a β T' x := by
  unfold clean
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (fun u v hu hv ↦ h1 u v (hT hu) (hT hv)) h2
  · exact zero_le_one
  · exact le_rfl

variable (G a P β b w S) in
/-- The weight of the choices without added conflicts in the blocks `T`. -/
noncomputable def total (T : Finset ℕ) : ℝ :=
  mean P fun x ↦ (∏ j ∈ T, weight G a P β b w S j x) * clean G a β T x

omit [Fintype V] in
/-- **A new block.** -/
lemma clean_le (T : Finset ℕ) (j : ℕ) (x : ZMod n → V) : clean G a β T x ≤
    clean G a β (insert j T) x + (∑ u ∈ rows β j, ∑ v ∈ rows β j, hit G a u v x) / 2 +
      ∑ k ∈ T, ∑ u ∈ rows β j, ∑ v ∈ rows β k, hit G a u v x := by
  have H0 (j k : ℕ) : 0 ≤ ∑ u ∈ rows β j, ∑ v ∈ rows β k, hit G a u v x :=
    sum_nonneg fun u _ ↦ sum_nonneg fun v _ ↦ hit_nonneg u v x
  have H1 := sum_nonneg fun k (_ : k ∈ T) ↦ H0 j k
  have H2 := H0 j j
  by_cases h1 : ∀ u v, β u ∈ insert j T → β v ∈ insert j T → ¬ Added G a u v (x u) (x v)
  · have h2 : clean G a β (insert j T) x = 1 := ite_eq_left h1
    have h3 : clean G a β T x ≤ 1 := by
      unfold clean
      split_ifs <;> norm_num
    linarith
  have h2 : clean G a β (insert j T) x = 0 := ite_eq_right h1
  by_cases h3 : ∀ u v, β u ∈ T → β v ∈ T → ¬ Added G a u v (x u) (x v)
  swap
  · have : clean G a β T x = 0 := ite_eq_right h3
    linarith
  have h4 : clean G a β T x = 1 := ite_eq_left h3
  rw [h2, h4, zero_add]
  push Not at h1
  obtain ⟨u, v, hu, hv, hA⟩ := h1
  have one {u v : ZMod n} (hA : Added G a u v (x u) (x v)) : hit G a u v x = 1 := ite_eq_left hA
  -- A conflict with an old block.
  have mixed {u v : ZMod n} (hu : β u = j) (hv : β v ∈ T) (hA : Added G a u v (x u) (x v)) :
      1 ≤ ∑ k ∈ T, ∑ u ∈ rows β j, ∑ v ∈ rows β k, hit G a u v x := by
    refine le_trans ?_ (single_le_sum (fun k _ ↦ H0 j k) hv)
    refine le_trans ?_ (single_le_sum
      (fun u _ ↦ sum_nonneg fun v _ ↦ hit_nonneg u v x) (mem_rows.mpr hu))
    exact (one hA).ge.trans (single_le_sum (f := fun v ↦ hit G a u v x)
      (fun v _ ↦ hit_nonneg u v x) (mem_rows.mpr rfl))
  rcases mem_insert.mp hu with hu | hu <;> rcases mem_insert.mp hv with hv | hv
  · have huv : u ≠ v := fun h ↦ G.irrefl (h ▸ hA.1)
    have h5 : 2 ≤ ∑ u ∈ rows β j, ∑ v ∈ rows β j, hit G a u v x := by
      have row {u v : ZMod n} (hv : β v = j) (hA : Added G a u v (x u) (x v)) :
          1 ≤ ∑ v ∈ rows β j, hit G a u v x :=
        (one hA).ge.trans (single_le_sum (f := fun v ↦ hit G a u v x)
          (fun v _ ↦ hit_nonneg u v x) (mem_rows.mpr hv))
      have h6 := sum_le_sum_of_subset_of_nonneg (s := {u, v}) (t := rows β j)
        (f := fun u ↦ ∑ v ∈ rows β j, hit G a u v x)
        (insert_subset (mem_rows.mpr hu) (singleton_subset_iff.mpr (mem_rows.mpr hv)))
        fun u _ _ ↦ sum_nonneg fun v _ ↦ hit_nonneg u v x
      rw [sum_pair huv] at h6
      linarith [row hv hA, row hu hA.symm]
    linarith
  · linarith [mixed hu hv hA]
  · linarith [mixed hv hu hA.symm]
  · exact absurd hA (h3 u v hu hv)

/-- The rows of the blocks `T`. -/
lemma dependsOn_total (L : Layout β w S) (T : Finset ℕ) :
    DependsOn (fun x ↦ (∏ j ∈ T, weight G a P β b w S j x) * clean G a β T x)
      {i | β i ∈ T} := fun x y hxy ↦ by
  have h1 : ∏ j ∈ T, weight G a P β b w S j x = ∏ j ∈ T, weight G a P β b w S j y :=
    prod_congr rfl fun j hj ↦ dependsOn_weight L j fun i hi ↦
      hxy i (by rw [Set.mem_ofPred_eq, mem_rows.mp (mem_coe.mp hi)]; exact hj)
  have h2 : clean G a β T x = clean G a β T y := by
    unfold clean
    congr 1
    refine propext (forall₂_congr fun u v ↦ ?_)
    refine imp_congr_right fun hu ↦ imp_congr_right fun hv ↦ ?_
    rw [hxy u hu, hxy v hv]
  dsimp only
  rw [h1, h2]

variable (h : Close G a P)
include h

/-- **The recursion** holds for the blocks. -/
theorem recursion (L : Layout β w S) :
    Recursion (total G a P β b w S) (cross G a P β b w S) (gain G a P β S) := by
  refine ⟨?_, cross_comm, cross_nonneg h.toRows, gain_nonneg h.toRows,
    fun j ↦ (gain_le L j).trans (by norm_num), fun j T hj ↦ cross_few h L hj, fun j T hj ↦ ?_⟩
  · have : total G a P β b w S ∅ = mean P fun _ ↦ 1 := by simp [total, clean]
    rw [this, mean_one h.sum_one]
  let H (k : ℕ) (x : ZMod n → V) : ℝ := ∑ u ∈ rows β j, ∑ v ∈ rows β k, hit G a u v x
  let F := weight G a P β b w S
  let R (T : Finset ℕ) (x : ZMod n → V) : ℝ := (∏ j ∈ T, F j x) * clean G a β T x
  have F0 (j : ℕ) (x : ZMod n → V) : 0 ≤ F j x := weight_nonneg h.toRows j x
  have H0 (k : ℕ) (x : ZMod n → V) : 0 ≤ H k x :=
    sum_nonneg fun u _ ↦ sum_nonneg fun v _ ↦ hit_nonneg u v x
  have dH (k : ℕ) : DependsOn (H k) ((rows β j ∪ rows β k : Finset (ZMod n)) : Set (ZMod n)) :=
    fun x y hxy ↦ sum_congr rfl fun u hu ↦ sum_congr rfl fun v hv ↦ by
      rw [hit, hit, hxy u (mem_coe.mpr (mem_union_left _ hu)),
        hxy v (mem_coe.mpr (mem_union_right _ hv))]
  have dR (T : Finset ℕ) (k : ℕ) (hj : j ∉ T) (hk : k ∉ T) :
      DependsOn (R T) ((rows β j ∪ rows β k : Finset (ZMod n)) : Set (ZMod n))ᶜ :=
    (dependsOn_total L T).mono fun i hi hi' ↦ by
      rcases mem_union.mp (mem_coe.mp hi') with hi' | hi'
      · exact hj (mem_rows.mp hi' ▸ hi)
      · exact hk (mem_rows.mp hi' ▸ hi)
  have dF (j k : ℕ) : DependsOn (fun x ↦ ∏ l ∈ {j, k}, F l x)
      ((rows β j ∪ rows β k : Finset (ZMod n)) : Set (ZMod n)) := fun x y hxy ↦
    prod_congr rfl fun l hl ↦ dependsOn_weight L l fun i hi ↦ hxy i (by
      rcases mem_insert.mp hl with rfl | hl
      · exact mem_coe.mpr (mem_union_left _ hi)
      · exact mem_coe.mpr (mem_union_right _ (mem_singleton.mp hl ▸ hi)))
  -- The products of means.
  have e1 : mean P (fun x ↦ F j x * R T x) = (1 + gain G a P β S j) * total G a P β b w S T := by
    rw [← mean_weight h L]
    exact mean_mul_mean h.sum_one (rows β j) (dependsOn_weight L j)
      (by simpa using dR T j hj hj)
  have e2 (T : Finset ℕ) (k : ℕ) (hj : j ∉ T) (hk : k ∉ T) :
      mean P (fun x ↦ (∏ l ∈ {j, k}, F l x) * H k x * R T x) =
        cross G a P β b w S j k * total G a P β b w S T :=
    mean_mul_mean h.sum_one (rows β j ∪ rows β k)
      (fun _ _ hxy ↦ congrArg₂ (· * ·) (dF j k hxy) (dH k hxy)) (dR T k hj hk)
  have key (x : ZMod n → V) : F j x * R T x ≤ R (insert j T) x +
      1 / 2 * ((∏ l ∈ {j, j}, F l x) * H j x * R T x) +
        ∑ k ∈ T, (∏ l ∈ {j, k}, F l x) * H k x * R (T.erase k) x := by
    have p0 : 0 ≤ ∏ j ∈ T, F j x := prod_nonneg fun k _ ↦ F0 k x
    have h1 := mul_le_mul_of_nonneg_left (clean_le (G := G) (a := a) (β := β) T j x)
      (mul_nonneg (mul_nonneg (F0 j x) p0) (clean_nonneg (G := G) (a := a) (β := β) T x))
    have c1 : clean G a β T x * clean G a β T x = clean G a β T x := by
      unfold clean
      split_ifs <;> norm_num
    have c2 : clean G a β T x * clean G a β (insert j T) x ≤ clean G a β (insert j T) x := by
      refine mul_le_of_le_one_left (clean_nonneg _ x) ?_
      unfold clean
      split_ifs <;> norm_num
    have h2 : ∑ k ∈ T, F j x * (∏ j ∈ T, F j x) * clean G a β T x * H k x ≤
        ∑ k ∈ T, (∏ l ∈ {j, k}, F l x) * H k x * R (T.erase k) x := by
      refine sum_le_sum fun k hk ↦ ?_
      rw [prod_pair (ne_of_mem_of_not_mem hk hj).symm, ← mul_prod_erase T _ hk]
      have h3 := mul_le_mul_of_nonneg_left
        (clean_anti (G := G) (a := a) (β := β) (erase_subset k T) x)
        (mul_nonneg (mul_nonneg (mul_nonneg (F0 j x) (F0 k x)) (H0 k x))
          (prod_nonneg fun l (_ : l ∈ T.erase k) ↦ F0 l x))
      simp only [R]
      linarith
    have h3 := mul_le_mul_of_nonneg_left c2 (mul_nonneg (F0 j x) p0)
    rw [← mul_sum] at h2
    simp only [R, prod_insert hj, pair_eq_singleton, prod_singleton] at h2 ⊢
    simp only [H] at h2 ⊢
    have h4 : F j x * (∏ j ∈ T, F j x) * clean G a β T x * clean G a β T x =
        F j x * ((∏ j ∈ T, F j x) * clean G a β T x) := by
      rw [mul_assoc _ _ (clean _ _ _ _ _), c1, mul_assoc]
    linarith
  have h1 := mean_mono h.nonneg fun x _ ↦ key x
  rw [mean_add, mean_add, mean_mul_left, mean_sum, e1, e2 T j hj hj,
    sum_congr rfl fun k hk ↦ e2 (T.erase k) k (fun h' ↦ hj (mem_of_mem_erase h'))
      (notMem_erase k T)] at h1
  have h2 : total G a P β b w S (insert j T) = mean P (R (insert j T)) := rfl
  rw [h2]
  linarith

/-- **The bound for all blocks.** -/
theorem le_mean (L : Layout β w S) :
    1 + 433 / 500 * ∑ s ∈ S, cut G a P s.1 - 2 / 3 * ∑ u, ∑ v, plain G a P b u v ≤
      total G a P β b w S (univ.image β) := by
  have hT (i : ZMod n) : β i ∈ univ.image β := mem_image_of_mem β (mem_univ i)
  have h1 := (recursion (b := b) h L).exp_le (univ.image β)
  have h2 := sum_cross_le (b := b) h L _ hT
  have h3 : ∑ j ∈ univ.image β, gain G a P β S j = ∑ s ∈ S, cut G a P s.1 :=
    sum_fiberwise_of_maps_to (fun s _ ↦ hT s.1) _
  rw [h3] at h1 h2
  have h4 := Real.add_one_le_exp (19 / 20 * ∑ s ∈ S, cut G a P s.1 -
    2 / 3 * ∑ j ∈ univ.image β, ∑ k ∈ univ.image β, cross G a P β b w S j k)
  linarith

end ClearRows.RingBlocks
