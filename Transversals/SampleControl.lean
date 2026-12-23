module

public import Transversals.Sample

@[expose] public section

/-! A hereditary family of constraints: bounded one-slot deletion costs
control all supported observables, and yield a lower bound on total mass. -/
namespace Transversals.Sparse.Sample
open Finset Transversals.Batch
open scoped Classical
noncomputable section

variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α]

private theorem restrict_indicator (Q : (ι → α) → Prop) (f : (ι → α) → ℝ) :
    restrictAvg Q f = avg (fun u => if Q u then f u else 0) := by
  simp [restrictAvg, safeAvg, avoid]

variable (P : Finset ι → (ι → α) → Prop) (a : ℝ) (ha : 0 ≤ a)

include ha in
private theorem delete_many (S : Finset ι)
    (one : ∀ T ⊆ S, ∀ j ∈ T, mass (P (T.erase j)) ≤ Real.exp a * mass (P T))
    (J : Finset ι) :
    mass (P (S \ J)) ≤ Real.exp (a * J.card) * mass (P S) := by
  induction J using Finset.induction_on with
  | empty => simp
  | @insert j J hj ih =>
    rw [sdiff_insert, card_insert_of_notMem hj, Nat.cast_add, Nat.cast_one,
      mul_add, mul_one, add_comm, Real.exp_add, mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (Real.exp_pos a).le)
    by_cases hmem : j ∈ S \ J
    · exact one _ sdiff_subset j hmem
    · rw [erase_eq_of_notMem hmem]
      exact le_mul_of_one_le_left (safeAvg_nonneg _ _ fun _ => zero_le_one)
        (Real.one_le_exp ha)

variable [Nonempty α]

private theorem delete_control (ha' : 0 ≤ a)
    (mono : ∀ S T, S ⊆ T → ∀ u, P T u → P S u)
    (supp : ∀ S u v, (∀ i ∈ S, u i = v i) → (P S u ↔ P S v))
    (S : Finset ι)
    (one : ∀ T ⊆ S, ∀ j ∈ T, mass (P (T.erase j)) ≤ Real.exp a * mass (P T)) :
    controlled (P S) a := by
  intro J f hf hdep
  change restrictAvg (P S) f ≤ Real.exp (a * J.card) * avg f * mass (P S)
  let R := S \ J
  let g := fun u => if P R u then (1 : ℝ) else 0
  have hg : ∀ u v : ι → α, (∀ i ∉ J, u i = v i) → g u = g v := by
    intro u v huv
    have he := supp R u v (fun i hi => huv i (mem_sdiff.mp hi).2)
    simp [g, he]
  rw [restrict_indicator]
  calc
    _ ≤ avg (fun u => f u * g u) := by
      apply avg_mono
      intro u
      by_cases hu : P S u
      · simp [g, hu, mono R S sdiff_subset u hu]
      · rw [ite_eq_right hu]
        exact mul_nonneg (hf u) (show 0 ≤ g u by unfold g; split <;> simp)
    _ = avg f * mass (P R) := by
      rw [avg_indep J f g hdep hg, mass, restrict_indicator]
    _ ≤ avg f * (Real.exp (a * J.card) * mass (P S)) :=
      mul_le_mul_of_nonneg_left (delete_many P a ha' S one J) (avg_nonneg hf)
    _ = _ := by ring

include ha in
/-- Conditioning on a hereditary family. To add one slot we may assume
controlled moments on all smaller subsets and a deletion bound for every
slot already present. Neither assumption requires positive mass. -/
theorem hereditary
    (empty : ∀ u, P ∅ u)
    (mono : ∀ S T, S ⊆ T → ∀ u, P T u → P S u)
    (supp : ∀ S u v, (∀ i ∈ S, u i = v i) → (P S u ↔ P S v))
    (step : ∀ S i, i ∉ S → (∀ T ⊆ S, controlled (P T) a) →
      (∀ j ∈ S, mass (P (S.erase j)) ≤ Real.exp a * mass (P S)) →
      Real.exp (-a) * mass (P S) ≤ mass (P (insert i S))) :
    Real.exp (-(a * Fintype.card ι)) ≤ mass (P univ) := by
  have one (S : Finset ι) : ∀ i ∈ S, mass (P (S.erase i)) ≤ Real.exp a * mass (P S) := by
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      intro i hi
      have hsm := erase_ssubset hi
      have hdel : ∀ T ⊆ S.erase i, ∀ j ∈ T,
          mass (P (T.erase j)) ≤ Real.exp a * mass (P T) :=
        fun T ht => ih T (Finset.ssubset_of_subset_of_ssubset ht hsm)
      have hc : ∀ T ⊆ S.erase i, controlled (P T) a := fun T ht =>
        delete_control P a ha mono supp T (fun U hu => hdel U (hu.trans ht))
      have h := step (S.erase i) i (notMem_erase _ _) hc (hdel _ (Subset.refl _))
      have hm := mul_le_mul_of_nonneg_left h (Real.exp_pos a).le
      rwa [insert_erase hi, ← mul_assoc, ← Real.exp_add, add_neg_cancel,
        Real.exp_zero, one_mul] at hm
  have h := delete_many P a ha univ (fun T _ => one T) univ
  have h0 : mass (P ∅) = 1 := by simp [mass, restrict_indicator, empty]
  rw [sdiff_self, Finset.bot_eq_empty, h0, card_univ] at h
  have hm := mul_le_mul_of_nonneg_left h (Real.exp_pos (-(a * Fintype.card ι))).le
  rwa [mul_one, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hm

end
end Transversals.Sparse.Sample
