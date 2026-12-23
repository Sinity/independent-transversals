module

public import MergeDense.Average
public import MergeDense.Table
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Graphs with rows of `2 * d` labels

At the start every label has mass `1 / d`. The weighted count for this stage is the number of
independent transversals divided by `d ^ n`. With `exists_good` and `two_le_sum` this gives the
theorem on merging (`bound_of_merges`).
-/

@[expose] public section

namespace MergeDense.Internal

open Finset OneFreeRow
open scoped Classical

variable {R : Type*} [Fintype R] {L : R → Type*} [∀ r, Fintype (L r)]

/-- The rows of a graph, with mass `1 / d` for every label and without costs. -/
noncomputable def start (d : ℕ) : Stage R (Σ r, L r) where
  rows := univ
  mass r v := if ∃ a : L r, v = {⟨r, a⟩} then 1 / d else 0
  loss := 0
  gain := 0

/-- Edges between different rows. -/
def CrossAdj (G : SimpleGraph (Σ r, L r)) (u v : Σ r, L r) : Prop := u.1 ≠ v.1 ∧ G.Adj u v

variable {G : SimpleGraph (Σ r, L r)} {d : ℕ}

omit [Fintype R] [∀ r, Fintype (L r)] in
theorem crossAdj_symm (u v : Σ r, L r) (h : CrossAdj G u v) : CrossAdj G v u :=
  ⟨h.1.symm, h.2.symm⟩

omit [Fintype R] [∀ r, Fintype (L r)] in
theorem conflict_singleton {u v : Σ r, L r} : Conflict (CrossAdj G) {u} {v} ↔ CrossAdj G u v := by
  simp [Conflict]

/-- A sum over the labels of a row at the start. -/
theorem sum_start_mul (r : R) (f : Set (Σ r, L r) → ℝ) :
    ∑ v, (start d).mass r v * f v = ∑ a : L r, 1 / (d : ℝ) * f {⟨r, a⟩} := by
  have hinj : Function.Injective fun a : L r ↦ ({⟨r, a⟩} : Set (Σ r, L r)) :=
    Set.singleton_injective.comp sigma_mk_injective
  have h : ∀ v, (start d).mass r v * f v =
      if v ∈ univ.image (fun a : L r ↦ ({⟨r, a⟩} : Set (Σ r, L r))) then 1 / (d : ℝ) * f v
        else 0 := fun v ↦ by
    simp only [start, ite_mul, zero_mul, mem_image, mem_univ, true_and, eq_comm]
  simp only [h]
  rw [sum_ite_mem, univ_inter, sum_image fun a _ b _ hab ↦ hinj hab]

theorem valid_start (hd : 0 < d) (size : ∀ r, Fintype.card (L r) = 2 * d)
    (degree : ∀ v, {u | CrossAdj G v u}.ncard ≤ d) (r₀ : R) :
    (start d).Valid (CrossAdj G) r₀ := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hnbr : ∀ v s, nbr (CrossAdj G) (start d).mass v s =
      ∑ b : L s, 1 / (d : ℝ) * if Conflict (CrossAdj G) v {⟨s, b⟩} then 1 else 0 := fun v s ↦ by
    rw [← sum_start_mul s fun w ↦ if Conflict (CrossAdj G) v w then 1 else 0]
    simp only [nbr, mul_ite, mul_one, mul_zero]
  have hnonneg : ∀ (r : R) v, 0 ≤ (start (L := L) d).mass r v := fun r v ↦ by
    dsimp only [start]
    split_ifs
    exacts [by positivity, le_rfl]
  have hdeg : ∀ (r : R) v, (start d).mass r v ≠ 0 →
      ∑ s ∈ (univ : Finset R).erase r, nbr (CrossAdj G) (start d).mass v s ≤ 1 := by
    intro r v hv
    obtain ⟨a, rfl⟩ : ∃ a : L r, v = {⟨r, a⟩} := by
      by_contra h
      exact hv (ite_eq_right h)
    refine (sum_le_univ_sum_of_nonneg fun s ↦ nbr_nonneg hnonneg _ s).trans ?_
    simp only [hnbr, ← mul_sum, conflict_singleton]
    rw [← Fintype.sum_sigma' fun s b ↦ if CrossAdj G ⟨r, a⟩ ⟨s, b⟩ then (1 : ℝ) else 0, sum_boole,
      ← Set.ncard_coe_finset, coe_filter_univ, one_div, inv_mul_le_one₀ hd']
    exact_mod_cast degree ⟨r, a⟩
  have hsum : ∀ r : R, ∑ v, (start (L := L) d).mass r v = 2 := fun r ↦ by
    have h := sum_start_mul (L := L) (d := d) r fun _ ↦ 1
    simp only [mul_one, sum_const, card_univ, size, nsmul_eq_mul] at h
    rw [h]
    push_cast
    field_simp
  refine ⟨mem_univ _, hnonneg, hsum, fun r _ v hv ↦ hdeg r v hv, fun _ ↦ le_rfl, fun _ ↦ le_rfl,
    fun r _ _ ↦ ?_⟩
  change _ + 2 * (0 : ℝ) + 2 * (0 : ℝ) ≤ 2
  rw [mul_zero, add_zero, add_zero, ← hsum r]
  refine sum_le_sum fun v _ ↦ ?_
  by_cases hv : (start d).mass r v = 0
  · rw [hv, zero_mul]
  · exact mul_le_of_le_one_right (hnonneg r v) (hdeg r v hv)

/-- The weighted count at the start is at most the number of independent transversals, divided by
`d ^ n`. -/
theorem sum_count_start_le (r₀ : R) :
    ∑ v, (start d).mass r₀ v * count (CrossAdj G) ((univ : Finset R).erase r₀)
        (avoid (CrossAdj G) v (start d).mass) ≤
      ({x : ∀ r, L r | ∀ r s, r ≠ s → ¬ G.Adj ⟨r, x r⟩ ⟨s, x s⟩}.ncard : ℝ) *
        (1 / d) ^ Fintype.card R := by
  set N := {x : ∀ r, L r | ∀ r s, r ≠ s → ¬ G.Adj ⟨r, x r⟩ ⟨s, x s⟩} with hN
  have hd : (0 : ℝ) ≤ 1 / d := by positivity
  let code (x : ∀ r, L r) : Set (Σ r, L r) × (R → Set (Σ r, L r)) :=
    ({⟨r₀, x r₀⟩}, fun r ↦ if r = r₀ then ∅ else {⟨r, x r⟩})
  let term (p : Set (Σ r, L r) × (R → Set (Σ r, L r))) : ℝ := (start d).mass r₀ p.1 *
    ((∏ r, if r ∈ (univ : Finset R).erase r₀ then avoid (CrossAdj G) p.1 (start d).mass r (p.2 r)
      else point (p.2 r)) * if ∀ r ∈ (univ : Finset R).erase r₀, ∀ s ∈ (univ : Finset R).erase r₀,
        ¬ RowConflict (CrossAdj G) r (p.2 r) s (p.2 s) then 1 else 0)
  have hsum : ∑ v, (start d).mass r₀ v * count (CrossAdj G) ((univ : Finset R).erase r₀)
      (avoid (CrossAdj G) v (start d).mass) = ∑ p, term p := by
    rw [Fintype.sum_prod_type]
    exact sum_congr rfl fun v _ ↦ by rw [count, total, mul_sum]
  -- A choice that counts comes from an independent transversal.
  have hcode : ∀ p, term p ≠ 0 → p ∈ N.toFinset.image code := by
    rintro ⟨v, y⟩ hp
    have h1 := left_ne_zero_of_mul hp
    have h2 := left_ne_zero_of_mul (right_ne_zero_of_mul hp)
    have h3 := right_ne_zero_of_mul (right_ne_zero_of_mul hp)
    simp only [ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at h3
    rw [prod_ne_zero_iff] at h2
    obtain ⟨a, ha⟩ : ∃ a : L r₀, v = {⟨r₀, a⟩} := by
      by_contra h
      exact h1 (ite_eq_right h)
    have hy : ∀ r, r ≠ r₀ → ∃ b : L r, y r = {⟨r, b⟩} ∧ ¬ Conflict (CrossAdj G) v (y r) := by
      intro r hr
      have h4 := h2 r (mem_univ r)
      simp only [mem_erase, ne_eq, hr, not_false_eq_true, mem_univ, and_self, ite_true, avoid] at h4
      split_ifs at h4 with h5
      · exact absurd rfl h4
      · by_contra h
        push Not at h
        exact h4 (ite_eq_right fun ⟨b, hb⟩ ↦ h5 (h b hb))
    have hy₀ : y r₀ = ∅ := by
      have h4 := h2 r₀ (mem_univ r₀)
      simp only [notMem_erase, ite_false, point] at h4
      by_contra h
      exact h4 (ite_eq_right h)
    have hex : ∀ r, ∃ b : L r, (r = r₀ → v = {⟨r, b⟩}) ∧
        (r ≠ r₀ → y r = {⟨r, b⟩} ∧ ¬ Conflict (CrossAdj G) v (y r)) := by
      intro r
      rcases eq_or_ne r r₀ with rfl | hr
      · exact ⟨a, fun _ ↦ ha, fun h ↦ absurd rfl h⟩
      · obtain ⟨b, hb⟩ := hy r hr
        exact ⟨b, fun h ↦ absurd h hr, fun _ ↦ hb⟩
    choose x hx₀ hx using hex
    refine mem_image.mpr ⟨x, Set.mem_toFinset.mpr fun r s hrs hadj ↦ ?_, Prod.ext (hx₀ r₀ rfl).symm
      (funext fun r ↦ ?_)⟩
    · have hfree : ∀ {s}, s ≠ r₀ → ¬ G.Adj ⟨r₀, x r₀⟩ ⟨s, x s⟩ := fun {s} hs hadj ↦ by
        obtain ⟨h5, h6⟩ := hx s hs
        rw [hx₀ r₀ rfl, h5, conflict_singleton] at h6
        exact h6 ⟨hs.symm, hadj⟩
      rcases eq_or_ne r r₀ with rfl | hr
      · exact hfree hrs.symm hadj
      rcases eq_or_ne s r₀ with rfl | hs
      · exact hfree hr hadj.symm
      refine h3 r (mem_erase.mpr ⟨hr, mem_univ r⟩) s (mem_erase.mpr ⟨hs, mem_univ s⟩) ⟨hrs, ?_⟩
      rw [(hx r hr).1, (hx s hs).1, conflict_singleton]
      exact ⟨hrs, hadj⟩
    · change (if r = r₀ then ∅ else {⟨r, x r⟩} : Set (Σ r, L r)) = y r
      split_ifs with hr
      · rw [hr, hy₀]
      · exact (hx r hr).1.symm
  have hmass : ∀ (r : R) v, (start (L := L) d).mass r v ≤ 1 / d := fun r v ↦ by
    dsimp only [start]
    split_ifs
    exacts [le_rfl, hd]
  have hmass0 : ∀ (r : R) v, 0 ≤ (start (L := L) d).mass r v := fun r v ↦ by
    dsimp only [start]
    split_ifs
    exacts [hd, le_rfl]
  have hterm : ∀ p, term p ≤ (1 / d) ^ Fintype.card R := by
    intro p
    have h1 : ∏ r, (if r ∈ (univ : Finset R).erase r₀ then
        avoid (CrossAdj G) p.1 (start d).mass r (p.2 r) else point (p.2 r)) ≤
        ∏ r, if r ∈ (univ : Finset R).erase r₀ then 1 / (d : ℝ) else 1 := by
      refine prod_le_prod₀ (fun r _ ↦ ?_) fun r _ ↦ ?_
      · unfold avoid
        split_ifs
        exacts [le_rfl, hmass0 _ _, point_nonneg _]
      · unfold avoid point
        split_ifs
        exacts [hd, hmass _ _, le_rfl, zero_le_one]
    have h2 : ∏ r, (if r ∈ (univ : Finset R).erase r₀ then 1 / (d : ℝ) else 1) =
        (1 / d) ^ (Fintype.card R - 1) := by
      rw [prod_ite_mem, univ_inter, prod_const, card_erase_of_mem (mem_univ r₀), card_univ]
    have h3 : Fintype.card R = Fintype.card R - 1 + 1 :=
      (Nat.succ_pred_eq_of_pos (Fintype.card_pos_iff.mpr ⟨r₀⟩)).symm
    rw [h3, pow_succ']
    refine mul_le_mul (hmass _ _) (le_trans ?_ (h1.trans_eq h2)) ?_ hd
    · refine mul_le_of_le_one_right (prod_nonneg fun r _ ↦ ?_) (by split_ifs <;> norm_num)
      unfold avoid
      split_ifs
      exacts [le_rfl, hmass0 _ _, point_nonneg _]
    · refine mul_nonneg (prod_nonneg fun r _ ↦ ?_) (by split_ifs <;> norm_num)
      unfold avoid
      split_ifs
      exacts [le_rfl, hmass0 _ _, point_nonneg _]
  rw [hsum, ← sum_subset (subset_univ (N.toFinset.image code)) fun p _ hp ↦
    not_not.mp fun h ↦ hp (hcode p h)]
  refine (sum_le_card_nsmul _ _ _ fun p _ ↦ hterm p).trans ?_
  rw [nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [Set.ncard_eq_toFinset_card']
  exact_mod_cast card_image_le

theorem valid_of_merges (hd : 0 < d) (size : ∀ r, Fintype.card (L r) = 2 * d)
    (degree : ∀ v, {u | CrossAdj G v u}.ncard ≤ d) {r₀ : R} {S : Stage R (Σ r, L r)}
    (merges : Relation.ReflTransGen (Merges (CrossAdj G) r₀) (start d) S) :
    S.Valid (CrossAdj G) r₀ :=
  (exists_good crossAdj_symm (valid_start hd size degree r₀) rfl rfl merges).1

/-- **Merging.** -/
theorem bound_of_merges (hd : 0 < d) (size : ∀ r, Fintype.card (L r) = 2 * d)
    (degree : ∀ v, {u | CrossAdj G v u}.ncard ≤ d) {r₀ : R} {S : Stage R (Σ r, L r)}
    (merges : Relation.ReflTransGen (Merges (CrossAdj G) r₀) (start d) S)
    (components : ∀ C : (rowGraph (CrossAdj G) r₀ S).ConnectedComponent,
      (∀ r ∈ C.supp, r ∈ S.rows.erase r₀) → Fits (CrossAdj G) r₀ S C) :
    2 * d ^ Fintype.card R ≤
      {x : ∀ r, L r | ∀ r s, r ≠ s → ¬ G.Adj ⟨r, x r⟩ ⟨s, x s⟩}.ncard := by
  obtain ⟨hV, hr₀, q, hq0, hqm, hql, hqc⟩ :=
    exists_good crossAdj_symm (valid_start hd size degree r₀) rfl rfl merges
  have h1 := two_le_sum crossAdj_symm hV hq0 hqm hql components
  have h2 : ∑ v, S.mass r₀ v * ((2 : ℝ) ^ (-∑ r ∈ S.rows.erase r₀, S.gain r) *
      count (CrossAdj G) (S.rows.erase r₀) (avoid (CrossAdj G) v q)) ≤
      ∑ v, (start d).mass r₀ v * count (CrossAdj G) ((univ : Finset R).erase r₀)
        (avoid (CrossAdj G) v (start d).mass) := by
    refine sum_le_sum fun v _ ↦ ?_
    rw [hr₀]
    refine mul_le_mul_of_nonneg_left ?_ (hr₀ ▸ hV.mass_nonneg r₀ v)
    refine (mul_le_mul_of_nonneg_left (hqc v) (by positivity)).trans_eq ?_
    rw [← mul_assoc, ← Real.rpow_add two_pos, neg_add_cancel, Real.rpow_zero, one_mul]
    rfl
  have h3 := h1.trans (h2.trans (sum_count_start_le r₀))
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)] at h3
  exact_mod_cast h3

end MergeDense.Internal
