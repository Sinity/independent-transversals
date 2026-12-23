module

public import ClearRows.NearRing.Main
import Mathlib.Tactic.Ring

/-!
# One conflict in the ring

The labels are the pairs of a row and one of its halves. `loss_le_gain` compares the loss when one
conflict is added to the ring with the gain when one conflict of the ring is removed.
-/

@[expose] public section

namespace ClearRows.NearRing

open Finset Polynomial

variable {n : ℕ}

/-- The ring conflict between the rows `i` and `i + 1`. -/
def Next (u v : ZMod n × Bool) : Prop := u.2 = false ∧ v = (u.1 + 1, true)

/-- The halves of the ring. -/
def half (_ : ZMod n) (u : ZMod n × Bool) : Bool := u.2

/-- The weights of the ring. -/
noncomputable def weight (i : ZMod n) (u : ZMod n × Bool) : ℝ := if u.1 = i then 1 / 2 else 0

/-- The two labels of a ring conflict belong to the same place. -/
lemma Next.place_eq {u v : ZMod n × Bool} (h : Next u v ∨ Next v u) :
    place u.1 (half u.1 u) = place v.1 (half v.1 v) := by
  rcases h with ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> simp [place, half, h]

variable [NeZero n]

lemma rows : Rows (weight (n := n)) half := by
  refine ⟨fun i u ↦ by rw [weight]; split_ifs <;> norm_num, fun i ↦ ?_, fun i ↦ ?_⟩ <;>
    simp [weight, half, Fintype.sum_prod_type]

/-- A mean over labels as a sum over the halves. -/
lemma mean_weight (f : (ZMod n → ZMod n × Bool) → ℝ[X]) :
    mean (fun i u ↦ C (weight i u)) f =
      C (1 / 2) ^ n * ∑ h : ZMod n → Bool, f fun i ↦ (i, h i) := by
  rw [mean, mul_sum]
  symm
  refine Fintype.sum_of_injective (fun h i ↦ (i, h i))
    (fun h h' e ↦ funext fun i ↦ (Prod.ext_iff.mp (congrFun e i)).2) _ _ (fun x hx ↦ ?_) fun h ↦ ?_
  · have : ∃ i, (x i).1 ≠ i := by
      by_contra! hc
      exact hx ⟨fun i ↦ (x i).2, funext fun i ↦ Prod.ext (hc i).symm rfl⟩
    obtain ⟨i, hi⟩ := this
    rw [prod_eq_zero (mem_univ i) (by simp [weight, hi]), zero_mul]
  · simp [weight, ZMod.card]

variable {G : SimpleGraph (ZMod n × Bool)} [DecidableRel G.Adj]

/-- The sum of `w ^ u` over all choices of halves, where `u` is the number of clear rows. -/
noncomputable def total (G : SimpleGraph (ZMod n × Bool)) [DecidableRel G.Adj] : ℝ[X] :=
  ∑ h : ZMod n → Bool, w ^ #(clear G fun i ↦ (i, h i))

/-- The value of the ring. -/
lemma total_ring (hn : 2 ≤ n) (hG : ∀ u v, G.Adj u v ↔ Next u v ∨ Next v u) :
    C (1 / 2) ^ n * total G = C (1 / 2) ^ n * (2 * c 0 n) := by
  rw [← mean_eq rows hn, mean_weight, total]
  refine congrArg _ (sum_congr rfl fun h _ ↦ ?_)
  rw [← loss_eq (a := half) hn]
  · refine prod_congr rfl fun j _ ↦ ?_
    rw [factor, ite_eq_right]
    rintro ⟨h1, h2, h3⟩
    simp only [half] at h1 h2
    exact h3 ((hG _ _).mpr (.inl ⟨h1, by simp [h2]⟩))
  · exact fun i k h1 ↦ h1.2 (Next.place_eq ((hG _ _).mp h1.1))

/-- The gain. -/
lemma gain_ring (hn : 2 ≤ n) {G' : SimpleGraph (ZMod n × Bool)} [DecidableRel G'.Adj]
    (hG : ∀ u v, G.Adj u v ↔ Next u v ∨ Next v u) (i : ZMod n)
    (hG' : ∀ u v, G'.Adj u v → G.Adj u v) (hi : ¬ G'.Adj (i, false) (i + 1, true)) :
    Le (C (1 / 4) * (C (1 / 2) ^ (n - 2) * (t * o 0 (n - 1))))
      (C (1 / 2) ^ n * total G' - C (1 / 2) ^ n * total G) := by
  have h1 := gain (G := G') rows hn
  have h2 : mean (fun i u ↦ C (weight (n := n) i u))
      (fun x ↦ ∏ j, factor G' half j (x j) (x (j + 1))) = C (1 / 2) ^ n * total G' := by
    rw [mean_weight, total]
    refine congrArg _ (sum_congr rfl fun h _ ↦ loss_eq hn fun i k h1 ↦ ?_)
    exact h1.2 (Next.place_eq ((hG _ _).mp (hG' _ _ h1.1)))
  rw [h2, ← total_ring hn hG] at h1
  refine Le.trans (Le.mul (Nonneg.C (by norm_num)) ?_ (Le.C ?_) (Le.refl _)) h1
  · have := o0 (n - 1)
    nn
  · have e0 (j : ZMod n) (u v : ZMod n × Bool) :
        0 ≤ weight j u * weight (j + 1) v * lack G' half j u v := by
      rw [weight, weight, lack]
      split_ifs <;> norm_num
    calc (1 / 4 : ℝ) = weight i (i, false) * weight (i + 1) (i + 1, true) *
          lack G' half i (i, false) (i + 1, true) := by
          simp only [weight, lack, half, hi]
          norm_num
      _ ≤ ∑ v, weight i (i, false) * weight (i + 1) v * lack G' half i (i, false) v :=
          single_le_sum (fun v _ ↦ e0 i (i, false) v) (mem_univ (i + 1, true))
      _ ≤ ∑ u, ∑ v, weight i u * weight (i + 1) v * lack G' half i u v :=
          single_le_sum (f := fun u ↦ ∑ v, weight i u * weight (i + 1) v * lack G' half i u v)
            (fun u _ ↦ sum_nonneg fun v _ ↦ e0 i u v) (mem_univ (i, false))
      _ ≤ missing G' half weight :=
          single_le_sum (f := fun j ↦ ∑ u, ∑ v, weight j u * weight (j + 1) v *
            lack G' half j u v) (fun j _ ↦ sum_nonneg fun u _ ↦ sum_nonneg fun v _ ↦ e0 j u v)
              (mem_univ i)

/-- The loss. -/
lemma loss_ring (h3 : 3 ≤ n) {G' : SimpleGraph (ZMod n × Bool)} [DecidableRel G'.Adj]
    (hG : ∀ u v, G.Adj u v ↔ Next u v ∨ Next v u) {x y : ZMod n × Bool}
    (hxy : x.1.val < y.1.val)
    (hG' : ∀ u v, G'.Adj u v ↔ G.Adj u v ∨ (u = x ∧ v = y) ∨ (u = y ∧ v = x)) :
    Le (C (1 / 2) ^ n * total G - C (1 / 2) ^ n * total G')
      (C (1 / 4) * (C (1 / 2) ^ (n - 2) * (C (3 / 4) * (t * o 0 (n - 1))))) := by
  have hN : Near G' half (weight (n := n)) 0 := by
    constructor <;> intro i u hu hau <;> rw [zero_div] <;> refine (sum_eq_zero fun v _ ↦ ?_).le <;>
      rw [ite_eq_right_iff] <;> rintro ⟨h1, h2⟩ <;> by_contra hv <;> refine h2 ((hG' _ _).mpr
        (.inl ((hG _ _).mpr (.inl ⟨by assumption, ?_⟩)))) <;>
      simp only [weight, ne_eq, ite_eq_right_iff, Classical.not_imp] at hu hv <;>
      exact Prod.ext (by simp [hu.1, hv.1]) (by assumption)
  have h1 := total_loss rows hN le_rfl h3
  have h2 : mean (fun i u ↦ C (weight (n := n) i u))
      (fun x ↦ ∏ j, factor G' half j (x j) (x (j + 1))) = C (1 / 2) ^ n * total G := by
    rw [total_ring (by omega) hG, ← mean_eq rows (by omega), mean_weight, mean_weight]
    refine congrArg _ (sum_congr rfl fun h _ ↦ prod_congr rfl fun j _ ↦ ?_)
    rw [factor, ite_eq_right]
    rintro ⟨h4, h5, h6⟩
    simp only [half] at h4 h5
    exact h6 ((hG' _ _).mpr (.inl ((hG _ _).mpr (.inl ⟨h4, by simp [h5]⟩))))
  have h4 : mean (fun i u ↦ C (weight (n := n) i u)) (fun x ↦ w ^ #(clear G' x)) =
      C (1 / 2) ^ n * total G' := by
    rw [mean_weight, total]
  rw [h2, h4] at h1
  refine h1.trans ?_
  have h5 : bound 0 n = C (1 / 2) ^ (n - 2) * (C (3 / 4) * (t * o 0 (n - 1))) := by
    rw [bound]
    simp [growth]
  have h6 : surplus G' half (weight (n := n)) ≤ 1 / 4 := by
    have e (p : ZMod n × ZMod n) (hp : p.1.val < p.2.val) (u v : ZMod n × Bool) :
        weight p.1 u * weight p.2 v * (if Added G' half p.1 p.2 u v then 1 else 0) ≤
          if p = (x.1, y.1) then if u = x then if v = y then (1 / 4 : ℝ) else 0 else 0 else 0 := by
      by_cases hu : u.1 = p.1
      swap
      · rw [weight, ite_eq_right hu]
        split_ifs <;> norm_num
      by_cases hv : v.1 = p.2
      swap
      · rw [show weight p.2 v = 0 from ite_eq_right hv]
        split_ifs <;> norm_num
      by_cases hA : Added G' half p.1 p.2 u v
      · have hA' : u = x ∧ v = y := by
          rcases (hG' _ _).mp hA.1 with h | h | ⟨rfl, rfl⟩
          · have := Next.place_eq ((hG _ _).mp h)
            rw [hu, hv] at this
            exact absurd this hA.2
          · exact h
          · rw [hu, hv] at hxy
            omega
        rw [ite_eq_left hA, ite_eq_left (by rw [← hA'.1, ← hA'.2, hu, hv]), ite_eq_left hA'.1,
          ite_eq_left hA'.2, weight, weight, ite_eq_left hu, ite_eq_left hv]
        norm_num
      · rw [ite_eq_right hA, mul_zero]
        split_ifs <;> norm_num
    refine (sum_le_sum fun p hp ↦ sum_le_sum fun u _ ↦ sum_le_sum fun v _ ↦
      e p (mem_filter.mp hp).2 u v).trans ?_
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun p _ _ ↦ sum_nonneg fun u _ ↦
      sum_nonneg fun v _ ↦ by split_ifs <;> norm_num).trans ?_
    simp [sum_ite_irrel]
  rw [← h5]
  exact Le.mul_left (nonneg_bound le_rfl) (Le.C h6)

end ClearRows.NearRing
