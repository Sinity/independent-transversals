module

public import MergeDense.Stage
public import OneFreeRow.Total
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Logic.Relation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Merging and the weighted count

`count E A q` is the sum over the independent choices of one label from each row in `A` of the
products of their weights `q`. A pair of labels without conflict can replace their union in any
choice. So a merge does not increase the count, up to the density of the coupling
(`count_merge`).

After all merges, `exists_good` gives a part `q` of the masses. It misses at most the losses, and
the counts for it are at most the counts before the merges times the densities, also if all
neighbours of a fixed label are deleted.
-/

@[expose] public section

namespace MergeDense.Internal

open Finset OneFreeRow
open scoped Classical

variable {R X : Type*} [Fintype R] [Fintype X] {E : X → X → Prop}

/-- Conflicts between labels in different rows. -/
def RowConflict (E : X → X → Prop) (r : R) (v : Set X) (s : R) (w : Set X) : Prop :=
  r ≠ s ∧ Conflict E v w

/-- A law on the labels, for the rows that are not counted. -/
noncomputable def point (v : Set X) : ℝ := if v = ∅ then 1 else 0

omit [Fintype X] in
theorem point_nonneg (v : Set X) : 0 ≤ point v := by
  unfold point
  split_ifs <;> norm_num

theorem sum_point : ∑ v : Set X, point v = 1 := by simp [point]

/-- The weighted count for the rows in `A`. -/
noncomputable def count (E : X → X → Prop) (A : Finset R) (q : R → Set X → ℝ) : ℝ :=
  total (RowConflict E) A fun r v ↦ if r ∈ A then q r v else point v

theorem count_nonneg {A : Finset R} {q : R → Set X → ℝ} (hq : ∀ r v, 0 ≤ q r v) :
    0 ≤ count E A q := by
  refine sum_nonneg fun x _ ↦ mul_nonneg (prod_nonneg fun r _ ↦ ?_) (by split_ifs <;> norm_num)
  dsimp only
  split_ifs
  exacts [hq _ _, point_nonneg _]

theorem count_congr {A : Finset R} {q q' : R → Set X → ℝ} (h : ∀ r ∈ A, q r = q' r) :
    count E A q = count E A q' := by
  unfold count
  congr 1
  funext r v
  split_ifs with hr
  · rw [h r hr]
  · rfl

/-- A sum over all choices, with two rows apart. -/
private theorem sum_eq_sum_update_two {M Q : R} (hMQ : M ≠ Q) (F : (R → Set X) → ℝ) :
    ∑ x, F x = ∑ x : R → Set X, point (x M) * (point (x Q) *
      ∑ v, ∑ w, F (Function.update (Function.update x M v) Q w)) := by
  rw [sum_eq_sum_update Q sum_point F, sum_eq_sum_update M sum_point]
  refine sum_congr rfl fun x _ ↦ ?_
  simp only [Function.update_of_ne hMQ.symm, ← mul_sum]

omit [Fintype X] in
/-- The product of the weights, with two rows apart. -/
private theorem prod_update_two {M Q : R} (hMQ : M ≠ Q) (f : R → Set X → ℝ) (x : R → Set X)
    (v w : Set X) :
    ∏ r, f r (Function.update (Function.update x M v) Q w r) =
      f M v * f Q w * ∏ r ∈ (univ.erase Q).erase M, f r (x r) := by
  rw [← mul_prod_erase univ _ (mem_univ Q), ← mul_prod_erase (univ.erase Q) _
    (mem_erase.mpr ⟨hMQ, mem_univ M⟩), Function.update_self, Function.update_of_ne hMQ,
    Function.update_self, prod_congr rfl fun r hr ↦ by
      rw [Function.update_of_ne (ne_of_mem_erase (mem_of_mem_erase hr)),
        Function.update_of_ne (ne_of_mem_erase hr)]]
  ring

omit [Fintype R] [Fintype X] in
/-- A choice that contains the union of two labels stays independent when it is split. -/
private theorem free_of_free (hE : ∀ a b, E a b → E b a) {A : Finset R} {M Q : R} (hM : M ∈ A)
    (hMQ : M ≠ Q) {v w : Set X} (hvw : ¬ Conflict E v w) {x : R → Set X}
    (h : ∀ r ∈ A.erase Q, ∀ s ∈ A.erase Q, ¬ RowConflict E r
      (Function.update (Function.update x M (v ∪ w)) Q ∅ r) s
      (Function.update (Function.update x M (v ∪ w)) Q ∅ s)) :
    ∀ r ∈ A, ∀ s ∈ A, ¬ RowConflict E r (Function.update (Function.update x M v) Q w r) s
      (Function.update (Function.update x M v) Q w s) := by
  have hMe : M ∈ A.erase Q := mem_erase.mpr ⟨hMQ, hM⟩
  have hM' : Function.update (Function.update x M (v ∪ w)) Q ∅ M = v ∪ w := by
    rw [Function.update_of_ne hMQ, Function.update_self]
  have hr' : ∀ {r}, r ≠ M → r ≠ Q →
      Function.update (Function.update x M (v ∪ w)) Q ∅ r = x r := fun {r} h1 h2 ↦ by
    rw [Function.update_of_ne h2, Function.update_of_ne h1]
  have hM2 : Function.update (Function.update x M v) Q w M = v := by
    rw [Function.update_of_ne hMQ, Function.update_self]
  have hr2 : ∀ {r}, r ≠ M → r ≠ Q →
      Function.update (Function.update x M v) Q w r = x r := fun {r} h1 h2 ↦ by
    rw [Function.update_of_ne h2, Function.update_of_ne h1]
  -- The merged label against another row.
  have key : ∀ s ∈ A, s ≠ M → s ≠ Q → ¬ Conflict E v (x s) ∧ ¬ Conflict E w (x s) := by
    intro s hs h1 h2
    have h3 := h M hMe s (mem_erase.mpr ⟨h2, hs⟩)
    rw [hM', hr' h1 h2] at h3
    exact not_or.mp fun h4 ↦ h3 ⟨h1.symm, conflict_union_left.mpr h4⟩
  rintro r hr s hs ⟨hrs, hc⟩
  rcases eq_or_ne r Q with rfl | hrQ
  · rw [Function.update_self] at hc
    rcases eq_or_ne s M with rfl | hsM
    · rw [hM2] at hc
      exact hvw ((conflict_comm hE _ _).mp hc)
    · rw [hr2 hsM hrs.symm] at hc
      exact (key s hs hsM hrs.symm).2 hc
  rcases eq_or_ne s Q with rfl | hsQ
  · rw [Function.update_self] at hc
    rcases eq_or_ne r M with rfl | hrM
    · rw [hM2] at hc
      exact hvw hc
    · rw [hr2 hrM hrQ] at hc
      exact (key r hr hrM hrQ).2 ((conflict_comm hE _ _).mp hc)
  rcases eq_or_ne r M with rfl | hrM
  · rw [hM2, hr2 hrs.symm hsQ] at hc
    exact (key s hs hrs.symm hsQ).1 hc
  rcases eq_or_ne s M with rfl | hsM
  · rw [hM2, hr2 hrM hrQ] at hc
    exact (key r hr hrM hrQ).1 ((conflict_comm hE _ _).mp hc)
  rw [hr2 hrM hrQ, hr2 hsM hsQ] at hc
  refine h r (mem_erase.mpr ⟨hrQ, hr⟩) s (mem_erase.mpr ⟨hsQ, hs⟩) ⟨hrs, ?_⟩
  rwa [hr' hrM hrQ, hr' hsM hsQ]

/-- **One merge.** The count after the merge is at most the density times the count before it. -/
theorem count_merge (hE : ∀ a b, E a b → E b a) {A : Finset R} {M Q : R} (hM : M ∈ A) (hQ : Q ∈ A)
    (hMQ : M ≠ Q) {q q' : R → Set X → ℝ} (hq : ∀ r v, 0 ≤ q r v) {γ : ℝ} (hγ : 0 ≤ γ)
    {σ : Set X → Set X → ℝ} (hσ0 : ∀ v w, 0 ≤ σ v w)
    (hσ : ∀ v w, σ v w ≤ if Conflict E v w then 0 else γ * (q M v * q Q w))
    (hq'M : ∀ z, q' M z = ∑ v, ∑ w, if v ∪ w = z then σ v w else 0)
    (hq' : ∀ r ∈ A, r ≠ M → r ≠ Q → q' r = q r) :
    count E (A.erase Q) q' ≤ γ * count E A q := by
  have hMe : M ∈ A.erase Q := mem_erase.mpr ⟨hMQ, hM⟩
  unfold count total
  refine (sum_eq_sum_update_two hMQ _).trans_le
    (le_trans ?_ (congrArg (γ * ·) (sum_eq_sum_update_two hMQ _)).ge)
  dsimp only
  rw [mul_sum]
  refine sum_le_sum fun x _ ↦ ?_
  rw [mul_left_comm γ, mul_left_comm γ]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (point_nonneg _))
    (point_nonneg _)
  set P := ∏ r ∈ (univ.erase Q).erase M, if r ∈ A then q r (x r) else point (x r) with hP
  have hP0 : 0 ≤ P := prod_nonneg fun r _ ↦ by
    split_ifs
    exacts [hq _ _, point_nonneg _]
  have hP' : ∏ r ∈ (univ.erase Q).erase M,
      (if r ∈ A.erase Q then q' r (x r) else point (x r)) = P := by
    refine prod_congr rfl fun r hr ↦ ?_
    have h1 := ne_of_mem_erase hr
    have h2 := ne_of_mem_erase (mem_of_mem_erase hr)
    simp only [mem_erase, h2, ne_eq, not_false_eq_true, true_and]
    split_ifs with h3
    · rw [hq' r h3 h1 h2]
    · rfl
  -- Only the empty label of the row `Q` counts after the merge.
  let ind (z : Set X) : ℝ := if ∀ r ∈ A.erase Q, ∀ s ∈ A.erase Q, ¬ RowConflict E r
      (Function.update (Function.update x M z) Q ∅ r) s
      (Function.update (Function.update x M z) Q ∅ s) then 1 else 0
  calc _ = ∑ z, q' M z * (P * ind z) := by
        refine sum_congr rfl fun z _ ↦ ?_
        rw [sum_eq_single ∅ (fun w _ hw ↦ ?_) fun h ↦ absurd (mem_univ _) h]
        · rw [prod_update_two hMQ fun r v ↦ if r ∈ A.erase Q then q' r v else point v, hP']
          simp only [hMe, ite_true, notMem_erase, ite_false, point, mul_one, ind]
          ring
        · rw [prod_update_two hMQ fun r v ↦ if r ∈ A.erase Q then q' r v else point v]
          simp only [notMem_erase, ite_false, point, hw, mul_zero, zero_mul]
    _ = ∑ v, ∑ w, σ v w * (P * ind (v ∪ w)) := by
        simp only [hq'M]
        exact sum_merged_mul σ fun z ↦ P * ind z
    _ ≤ _ := by
        rw [mul_sum]
        refine sum_le_sum fun v _ ↦ ?_
        rw [mul_sum]
        refine sum_le_sum fun w _ ↦ ?_
        rw [prod_update_two hMQ fun r v ↦ if r ∈ A then q r v else point v]
        simp only [hM, hQ, ite_true]
        rw [← hP]
        have hnn : 0 ≤ γ * (q M v * q Q w * P) :=
          mul_nonneg hγ (mul_nonneg (mul_nonneg (hq _ _) (hq _ _)) hP0)
        have h1 := hσ v w
        by_cases hc : Conflict E v w
        · rw [ite_eq_left hc] at h1
          rw [h1.antisymm (hσ0 v w), zero_mul, ← mul_assoc]
          exact mul_nonneg hnn (by split_ifs <;> norm_num)
        · rw [ite_eq_right hc] at h1
          by_cases hf : ∀ r ∈ A.erase Q, ∀ s ∈ A.erase Q, ¬ RowConflict E r
              (Function.update (Function.update x M (v ∪ w)) Q ∅ r) s
              (Function.update (Function.update x M (v ∪ w)) Q ∅ s)
          · rw [show ind (v ∪ w) = 1 from ite_eq_left hf,
              ite_eq_left (free_of_free hE hM hMQ hc hf), mul_one, mul_one]
            linarith [mul_le_mul_of_nonneg_right h1 hP0]
          · rw [show ind (v ∪ w) = 0 from ite_eq_right hf, mul_zero, mul_zero, ← mul_assoc]
            exact mul_nonneg hnn (by split_ifs <;> norm_num)

/-- The labels without conflict with `u`. -/
noncomputable def avoid (E : X → X → Prop) (u : Set X) (q : R → Set X → ℝ) (r : R) (v : Set X) :
    ℝ := if Conflict E u v then 0 else q r v

/-- **All merges.** Some part `q` of the masses misses at most the losses. The counts for `q` are at
most the counts before the merges times the densities. -/
theorem exists_good (hE : ∀ a b, E a b → E b a) {r₀ : R} {S₀ S : Stage R X} (h₀ : S₀.Valid E r₀)
    (hl : S₀.loss = 0) (hg : S₀.gain = 0) (h : Relation.ReflTransGen (Merges E r₀) S₀ S) :
    S.Valid E r₀ ∧ S.mass r₀ = S₀.mass r₀ ∧ ∃ q : R → Set X → ℝ, (∀ r v, 0 ≤ q r v) ∧
      (∀ r v, q r v ≤ S.mass r v) ∧ (∀ r, ∑ v, (S.mass r v - q r v) ≤ S.loss r) ∧
      ∀ u, count E (S.rows.erase r₀) (avoid E u q) ≤
        2 ^ (∑ r ∈ S.rows.erase r₀, S.gain r) * count E (S₀.rows.erase r₀) (avoid E u S₀.mass) := by
  induction h with
  | refl => exact ⟨h₀, rfl, S₀.mass, h₀.mass_nonneg, fun _ _ ↦ le_rfl, by simp [hl],
      by simp [hg]⟩
  | @tail S S' _ hS ih =>
    obtain ⟨hV, hr₀, q, hq0, hqm, hql, hqc⟩ := ih
    refine ⟨hV.merge hE hS, ?_⟩
    obtain ⟨M, hM, Q, hQ, hMQ, hMr, hQr, φ, g, hφ, hg, -, τ, hτ, hτM, hτQ, -, hexc, hrows, hmass,
      hloss, hgain⟩ := hS
    obtain ⟨rows', mass', loss', gain'⟩ := S'
    dsimp only at hrows hmass hloss hgain
    subst hrows hmass hloss hgain
    dsimp only
    refine ⟨by rw [Function.update_of_ne hMr.symm, hr₀], ?_⟩
    -- The part of the coupling that is kept.
    let α (r : R) (v : Set X) : ℝ := q r v / S.mass r v
    have hα0 : ∀ r v, 0 ≤ α r v := fun r v ↦ div_nonneg (hq0 r v) (hV.mass_nonneg r v)
    have hα1 : ∀ r v, α r v ≤ 1 := fun r v ↦ div_le_one_of_le₀ (hqm r v) (hV.mass_nonneg r v)
    have hα : ∀ r v, S.mass r v * α r v = q r v := fun r v ↦ by
      rcases eq_or_ne (S.mass r v) 0 with h | h
      · rw [h, zero_mul]
        exact (hq0 r v).antisymm (h ▸ hqm r v)
      · exact mul_div_cancel₀ _ h
    let c (v w : Set X) : ℝ :=
      if Conflict E v w then 0 else 2 ^ g * (S.mass M v * S.mass Q w)
    have hc0 : ∀ v w, 0 ≤ c v w := fun v w ↦ by
      dsimp only [c]
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (by positivity) (mul_nonneg (hV.mass_nonneg _ _) (hV.mass_nonneg _ _))
    let σ (v w : Set X) : ℝ := min (τ v w) (c v w) * (α M v * α Q w)
    have hσ0 : ∀ v w, 0 ≤ σ v w := fun v w ↦
      mul_nonneg (le_min (hτ v w) (hc0 v w)) (mul_nonneg (hα0 _ _) (hα0 _ _))
    have hαα : ∀ v w, α M v * α Q w ≤ 1 := fun v w ↦
      (mul_le_of_le_one_right (hα0 _ _) (hα1 _ _)).trans (hα1 _ _)
    have hσ1 : ∀ v w, σ v w ≤ τ v w := fun v w ↦
      (mul_le_of_le_one_right (le_min (hτ v w) (hc0 v w)) (hαα v w)).trans (min_le_left _ _)
    have hσ2 : ∀ v w, σ v w ≤ if Conflict E v w then 0 else 2 ^ g * (q M v * q Q w) := by
      intro v w
      refine (mul_le_mul_of_nonneg_right (min_le_right _ _)
        (mul_nonneg (hα0 _ _) (hα0 _ _))).trans (le_of_eq ?_)
      dsimp only [c]
      split_ifs
      · rw [zero_mul]
      · rw [← hα M v, ← hα Q w]
        ring
    refine ⟨Function.update q M fun z ↦ ∑ v, ∑ w, if v ∪ w = z then σ v w else 0,
      fun r v ↦ ?_, fun r v ↦ ?_, fun r ↦ ?_, fun u ↦ ?_⟩
    · rcases eq_or_ne r M with rfl | hrM
      · rw [Function.update_self]
        exact sum_nonneg fun v _ ↦ sum_nonneg fun w _ ↦ by split_ifs <;> simp [hσ0]
      · rw [Function.update_of_ne hrM]
        exact hq0 r v
    · rcases eq_or_ne r M with rfl | hrM
      · rw [Function.update_self, Function.update_self]
        exact sum_le_sum fun v _ ↦ sum_le_sum fun w _ ↦ by split_ifs <;> simp [hσ1]
      · rw [Function.update_of_ne hrM, Function.update_of_ne hrM]
        exact hqm r v
    · rcases eq_or_ne r M with rfl | hrM
      · simp only [Function.update_self]
        have h1 := sum_merged_mul τ fun _ ↦ 1
        have h2 := sum_merged_mul σ fun _ ↦ 1
        simp only [mul_one] at h1 h2
        rw [sum_sub_distrib, h1, h2, ← sum_sub_distrib]
        have h3 : ∀ v w, τ v w - σ v w ≤
            max 0 (τ v w - c v w) + (τ v w * (1 - α r v) + τ v w * (1 - α Q w)) := by
          intro v w
          have h4 : τ v w - min (τ v w) (c v w) = max 0 (τ v w - c v w) := by
            rcases le_total (τ v w) (c v w) with h | h
            · rw [min_eq_left h, max_eq_left (by linarith), sub_self]
            · rw [min_eq_right h, max_eq_right (by linarith)]
          have h5 : min (τ v w) (c v w) * (1 - α r v * α Q w) ≤ τ v w * (1 - α r v * α Q w) :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) (sub_nonneg.mpr (hαα v w))
          have h6 : τ v w * (1 - α r v * α Q w) ≤ τ v w * ((1 - α r v) + (1 - α Q w)) :=
            mul_le_mul_of_nonneg_left (by
              nlinarith [mul_nonneg (sub_nonneg.mpr (hα1 r v)) (sub_nonneg.mpr (hα1 Q w))])
              (hτ v w)
          dsimp only [σ]
          linarith
        have hrow : ∀ r, ∑ v, S.mass r v * (1 - α r v) ≤ S.loss r := fun r ↦ by
          refine (le_of_eq (sum_congr rfl fun v _ ↦ ?_)).trans (hql r)
          rw [mul_sub, mul_one, hα]
        calc ∑ v, (∑ w, τ v w - ∑ w, σ v w) = ∑ v, ∑ w, (τ v w - σ v w) := by
              simp only [sum_sub_distrib]
          _ ≤ ∑ v, ∑ w, (max 0 (τ v w - c v w) + (τ v w * (1 - α r v) + τ v w * (1 - α Q w))) :=
              sum_le_sum fun v _ ↦ sum_le_sum fun w _ ↦ h3 v w
          _ = ∑ v, ∑ w, max 0 (τ v w - c v w) + (∑ v, S.mass r v * (1 - α r v) +
                ∑ w, S.mass Q w * (1 - α Q w)) := by
              simp only [sum_add_distrib, ← sum_mul, hτM]
              rw [sum_comm (f := fun v w ↦ τ v w * (1 - α Q w))]
              simp only [← sum_mul, hτQ]
          _ ≤ _ := by linarith [hrow r, hrow Q]
      · simp only [Function.update_of_ne hrM]
        exact hql r
    · have hMA : M ∈ S.rows.erase r₀ := mem_erase.mpr ⟨hMr, hM⟩
      have hQA : Q ∈ S.rows.erase r₀ := mem_erase.mpr ⟨hQr, hQ⟩
      have hav : ∀ r v, 0 ≤ avoid E u q r v := fun r v ↦ by
        unfold avoid
        split_ifs
        exacts [le_rfl, hq0 r v]
      have hstep := count_merge hE hMA hQA hMQ hav (γ := 2 ^ g) (by positivity)
        (σ := fun v w ↦ if Conflict E u (v ∪ w) then 0 else σ v w)
        (q' := avoid E u (Function.update q M fun z ↦
          ∑ v, ∑ w, if v ∪ w = z then σ v w else 0))
        (fun v w ↦ by split_ifs; exacts [le_rfl, hσ0 v w]) (fun v w ↦ ?_) (fun z ↦ ?_)
        fun r _ hrM _ ↦ ?_
      · rw [erase_right_comm]
        refine hstep.trans ((mul_le_mul_of_nonneg_left (hqc u) (by positivity)).trans_eq ?_)
        have hsum : ∑ r ∈ (S.rows.erase r₀).erase Q,
            Function.update S.gain M (S.gain M + S.gain Q + g) r =
              g + ∑ r ∈ S.rows.erase r₀, S.gain r := by
          have hMA' : M ∈ (S.rows.erase r₀).erase Q := mem_erase.mpr ⟨hMQ, hMA⟩
          rw [← add_sum_erase _ _ hMA', Function.update_self, ← add_sum_erase _ S.gain hQA,
            ← add_sum_erase _ S.gain hMA', sum_congr rfl fun r hr ↦
              Function.update_of_ne (ne_of_mem_erase hr) _ _]
          ring
        rw [hsum, Real.rpow_add two_pos, mul_assoc]
      · by_cases h1 : Conflict E u (v ∪ w)
        · rw [ite_eq_left h1]
          split_ifs
          · exact le_rfl
          · exact mul_nonneg (by positivity) (mul_nonneg (hav _ _) (hav _ _))
        · rw [ite_eq_right h1]
          rw [conflict_union_right, not_or] at h1
          simpa only [avoid, ite_eq_right h1.1, ite_eq_right h1.2] using hσ2 v w
      · simp only [avoid, Function.update_self]
        split_ifs with h1
        · refine (sum_eq_zero fun v _ ↦ sum_eq_zero fun w _ ↦ ?_).symm
          split_ifs with h2 h3
          · rfl
          · exact absurd (h2 ▸ h1) h3
          · rfl
        · refine sum_congr rfl fun v _ ↦ sum_congr rfl fun w _ ↦ ?_
          split_ifs with h2 h3
          · exact absurd (h2 ▸ h3) h1
          · rfl
          · rfl
      · funext v
        simp only [avoid, Function.update_of_ne hrM]

end MergeDense.Internal
