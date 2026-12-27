import Activity.Expansion
import Activity.Polynomial

/-!
# Neutral avoidance, for every finite system

Row `r` has ordinary mass `mass m r ≤ 2`; the missing mass is replaced by vacancy weight
`(2 - mass m r)/(1+t)`. The activity is `t(1+t)`.
-/

open Finset Function FreeLabel
open scoped Classical
namespace Neutral

variable {R : Type*} {L : R → Type*} [Fintype R] [∀ r, Fintype (L r)]

/-- Vacancy weight with the neutral replacement of missing mass. The activity is `t(1+t)`. -/
noncomputable def vac (t : ℝ) (m : (Σ r, L r) → ℝ) (r : R) : ℝ :=
  1 / (t*(1+t)) + 1/(1+t) * (2 - mass m r)

/-- Rows of mass at most two and labels of conflict mass at most one. -/
structure Partial (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ) : Prop where
  nonneg : ∀ v, 0 ≤ m v
  rows : ∀ r, mass m r ≤ 2
  load : ∀ v, ∑ u, conflict G v u * m u ≤ 1

theorem Partial.strip {G : SimpleGraph (Σ r, L r)} {m : (Σ r, L r) → ℝ} (h : Partial G m)
    (S : Set (Σ r, L r)) : Partial (strip G S) (off S m) where
  nonneg := off_nonneg h.nonneg S
  rows r := by
    rw [mass_off]
    linarith [h.rows r, mark_nonneg h.nonneg S r]
  load v := (load_strip h.nonneg S v).trans (h.load v)

omit [Fintype R] in
theorem vac_pos {t : ℝ} (ht : 0 < t) {m : (Σ r, L r) → ℝ} (h : ∀ r, mass m r ≤ 2) (r : R) :
    0 < vac t m r := by
  have := sub_nonneg.mpr (h r)
  unfold vac; positivity

theorem rate_inv {t : ℝ} (ht : 0 < t) :
    rate t * (1/(t*(1+t)) + 1/(1+t) * 2) = 1 := by
  unfold rate; field_simp

/-- The bound for marks, and its strictness for full rows, on one set of rows. -/
def Good (L : R → Type*) [∀ r, Fintype (L r)] (t : ℝ) (A : Finset R) : Prop :=
  ∀ (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ), Partial G m →
    ∀ S : Set (Σ r, L r), ∑ r, mark S m r ≤ 1 →
      count G m (vac t m) A ≤ (1+t) * count G (off S m) (vac t m) A ∧
      ((∀ r ∈ A, mass m r = 2) →
        count G m (vac t m) A < (1+t) * count G (off S m) (vac t m) A)

/-- One-row deletion, from avoidance on the remaining rows. -/
theorem deletion {t : ℝ} (ht : 0 < t) {C : Finset R} {i : R} (hi : i ∈ C)
    (ih : Good L t (C.erase i)) {G : SimpleGraph (Σ r, L r)} {m : (Σ r, L r) → ℝ}
    (h : Partial G m) :
    count G m (vac t m) (C.erase i) ≤ rate t * count G m (vac t m) C ∧
    (0 < mass m i → (∀ r ∈ C.erase i, mass m r = 2) →
      count G m (vac t m) (C.erase i) < rate t * count G m (vac t m) C) := by
  have hv : 0 < 1+t := by linarith
  have hR := rate_pos ht
  set K := count G m (vac t m) (C.erase i)
  have hav (a : L i) := ih G m h (nbr G ⟨i, a⟩) (by rw [mark_nbr]; exact h.load _)
  have hle (a : L i) : 1/(1+t) * K ≤ count G (off (nbr G ⟨i, a⟩) m) (vac t m) (C.erase i) := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hv, mul_comm]
    exact (hav a).1
  have hid : rate t * (vac t m i * K + ∑ a, m ⟨i, a⟩ * (1/(1+t) * K)) = K := by
    rw [← sum_mul]
    have := rate_inv ht
    unfold vac mass
    linear_combination K * this
  rw [count_row hi]
  constructor
  · calc K = _ := hid.symm
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (add_le_add_right (sum_le_sum fun a _ => ?_) _) hR.le
        exact mul_le_mul_of_nonneg_left (hle a) (h.nonneg _)
  · intro hpos hfull
    obtain ⟨a, -, ha⟩ : ∃ a ∈ univ, 0 < m ⟨i, a⟩ := by
      by_contra hn
      push Not at hn
      exact hpos.not_ge (sum_nonpos hn)
    calc K = _ := hid.symm
      _ < _ := by
        refine mul_lt_mul_of_pos_left (add_lt_add_right (sum_lt_sum
          (fun a _ => mul_le_mul_of_nonneg_left (hle a) (h.nonneg _)) ⟨a, mem_univ a, ?_⟩) _) hR
        refine mul_lt_mul_of_pos_left ?_ ha
        rw [div_mul_eq_mul_div, one_mul, div_lt_iff₀ hv, mul_comm]
        exact (hav a).2 hfull

/-- **Neutral avoidance.** Every marked set of mass at most one is avoided with probability at
least `1/(1+t)`, strictly if all the rows are full. -/
theorem avoid {t : ℝ} (ht : 0 < t) (hL : rate t ≤ Real.log (1+t)) (A : Finset R) :
    Good L t A := by
  induction hn : #A using Nat.strong_induction_on generalizing A with
  | _ n ih =>
    subst hn
    intro G m h S hS
    have hv : 0 < 1+t := by linarith
    set G' := strip G S with hG'
    set m0 := off S m with hm0
    have h0 : Partial G' m0 := h.strip S
    set W : Finset R → ℝ := fun B => count G' m0 (vac t m0) (A \ B) with hW
    set u : R → ℝ := mark S m with hu
    have hu0 : ∀ i, 0 ≤ u i := mark_nonneg h.nonneg S
    have hmass (r : R) : mass m0 r = mass m r - u r := mass_off S m r
    -- the two ends of the expansion
    have e1 : count G' m (vac t m) A = poly A u W (1 - 1/(1+t)) := by
      rw [count_isolated, poly, show (fun r => vac t m r + mark S m r) =
        fun r => vac t m0 r + (1 - 1/(1+t)) * u r from funext fun r => by
          simp only [vac, hmass]; ring]
      exact count_add G' (vac t m0) (fun r => (1 - 1/(1+t)) * u r) A m0
    have e0 : count G (off S m) (vac t m) A = poly A u W (-(1/(1+t))) := by
      rw [← count_strip_off, poly, show vac t m =
        fun r => vac t m0 r + -(1/(1+t)) * u r from funext fun r => by
          simp only [vac, hmass]; ring]
      exact count_add G' (vac t m0) (fun r => -(1/(1+t)) * u r) A m0
    have hdel (B : Finset R) (i : R) (hi : i ∈ A) (hiB : i ∉ B) :=
      deletion ht (mem_sdiff.mpr ⟨hi, hiB⟩) (ih _ (card_lt_card
        ((erase_ssubset (mem_sdiff.mpr ⟨hi, hiB⟩)).trans_subset sdiff_subset)) _ rfl) h0
    have hins (B : Finset R) (i : R) : A \ insert i B = (A \ B).erase i := by
      ext y; simp only [mem_sdiff, mem_insert, mem_erase]; tauto
    have hpoly := poly_lt (s := A) (u := u) (W := W) ht hL (fun i _ => hu0 i)
      ((sum_le_sum_of_subset_of_nonneg (subset_univ A) fun i _ _ => hu0 i).trans hS)
      (fun B _ => count_pos h0.nonneg (vac_pos ht h0.rows) _)
      (fun B _ i hi hiB => by
        simp only [hW, hins]
        exact (hdel B i hi hiB).1)
    have hstrip := count_le_strip (G := G) (A := A) h.nonneg
      (fun r => (vac_pos ht h.rows r).le) S
    rw [e0]
    rw [← hG', e1] at hstrip
    refine ⟨hstrip.trans hpoly.1, fun hfull => hstrip.trans_lt (hpoly.2 fun i hi hone => ?_)⟩
    -- all marked mass is in row `i`, so the other rows are still full
    have hother (r : R) (hr : r ≠ i) : u r = 0 := by
      have := add_le_sum (fun k _ => hu0 k) (mem_univ i) (mem_univ r) hr.symm
      linarith [hu0 r]
    have := (hdel ∅ i hi (notMem_empty i)).2 (by rw [hmass, hfull i hi, hone]; norm_num)
      (fun r hr => by
        rw [sdiff_empty] at hr
        rw [hmass, hfull r (mem_of_mem_erase hr), hother r (ne_of_mem_erase hr), sub_zero])
    simp only [hW]
    rwa [← hins] at this

end Neutral
