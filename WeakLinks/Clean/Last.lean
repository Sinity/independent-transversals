module

public import WeakLinks.Clean.Pick
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# After the last batch

After the last batch only dropped blocks are open. A point has few neighbours in open blocks, so
independent picks of the open blocks have no conflict with probability at least `exp (-#O)`, by
Lemma A. This gives a lower bound for the weight of the valid selections.
-/

@[expose] public noncomputable section

namespace WeakLinks.Sample

open Finset hiding expect
open Real ProductLaw
open scoped Classical

variable {B V : Type} [Fintype B] [Fintype V] {m : ℕ} {X : Sample B V m} {k K : ℕ} {U η : ℝ}
  {col : B → ℕ} {O : Finset B} {M : V → ℝ}

/-- The cost of an open block after the last batch. -/
def lastCost (k : ℕ) (U : ℝ) : ℝ := U + k * log 3 + log 2 + 1

theorem lastCost_nonneg {k : ℕ} {U : ℝ} (hU : 0 ≤ U) : 0 ≤ lastCost k U := by
  have h3 : 0 ≤ log 3 := log_nonneg (by norm_num)
  have h2 : 0 ≤ log 2 := log_nonneg (by norm_num)
  unfold lastCost
  positivity

/-- So many colours are enough for the last step. -/
def lastBound (k : ℕ) : ℕ := 200 * 9 ^ k * (k + 1) ^ 2

/-- The laws of the last picks. The picks of blocks outside `O` are not used. -/
def lastPick (X : Sample B V m) (O : Finset B) (M : V → ℝ) (β : B) (t : Fin m) : ℝ :=
  1 / m * if β ∈ O then X.density M (β, t) else 1

theorem prob_and_eq {w : B → Fin m → ℝ} (hw : IsLaws w) {c c' : B × Fin m} (h : c.1 ≠ c'.1) :
    prob w (fun x ↦ x c.1 = c.2 ∧ x c'.1 = c'.2) = w c.1 c.2 * w c'.1 c'.2 := by
  have one : ∀ c : B × Fin m, expect w (fun x ↦ if x c.1 = c.2 then (1 : ℝ) else 0) =
      w c.1 c.2 := fun c ↦
    (expect_apply hw c.1 fun t ↦ if t = c.2 then (1 : ℝ) else 0).trans (by simp)
  have dep : ∀ c : B × Fin m,
      DependsOn' (fun x : B → Fin m ↦ if x c.1 = c.2 then (1 : ℝ) else 0) {c.1} :=
    fun c x y hx ↦ by simp only [hx _ (mem_singleton_self _)]
  rw [← one c, ← one c', ← expect_mul hw (dep c) (dep c') (disjoint_singleton.mpr h)]
  refine congrArg (expect w) (funext fun x ↦ ?_)
  by_cases h1 : x c.1 = c.2 <;> by_cases h2 : x c'.1 = c'.2 <;> simp [h1, h2]

theorem Clean.card_block_le (hX : X.Clean k U η) (β : B) :
    #({z | (X.home z).1 = β} : Finset V) ≤ m * k := by
  refine (card_le_card (t := univ.biUnion fun t : Fin m ↦ X.points (β, t)) fun z hz ↦ ?_).trans
    ((card_biUnion_le_card_mul _ _ k fun t _ ↦ hX.card_points_le _).trans_eq (by simp))
  exact mem_biUnion.mpr ⟨(X.home z).2, mem_univ _, mem_filter.mpr ⟨mem_univ _,
    Prod.ext (mem_filter.mp hz).2 rfl⟩⟩

section
variable (h : X.Inv col K O M k K η)
include h

omit [Fintype B] in
theorem Inv.isLaws_lastPick (hη : 0 ≤ η) (hη' : η ≤ 1 / 18) (hm : 0 < m) :
    IsLaws (X.lastPick O M) := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  refine ⟨fun β t ↦ ?_, fun β ↦ ?_⟩
  · refine mul_nonneg (by positivity) ?_
    split_ifs
    exacts [h.density_nonneg hη hη' le_rfl hm _, zero_le_one]
  · simp only [lastPick, ← mul_sum]
    by_cases hβ : β ∈ O
    · have hs := h.mean_pos hη hη' le_rfl hm β
      simp only [ite_eq_left hβ, density, ← sum_div]
      unfold Sample.mean at hs ⊢
      have hs' := ((div_pos_iff_of_pos_right hm').mp hs).ne'
      field_simp
    · simp [hβ, hm'.ne']

theorem Inv.density_le (hX : X.Clean k U η) (hη : 0 ≤ η) (hη' : η ≤ 1 / 18) (hm : 0 < m)
    (c : B × Fin m) : X.density M c ≤ 2 * 3 ^ k := by
  have hM : ∀ p, M p ≤ 3 := fun p ↦ (h.factor_le hX hη hη' le_rfl p).trans
    ((inv_anti₀ (by norm_num) (one_third_le_level hη hη' le_rfl)).trans_eq (by norm_num))
  have h1 : X.mass M c ≤ 3 ^ k := by
    refine (prod_le_prod₀ (fun p _ ↦ h.nonneg p) fun p _ ↦ hM p).trans ?_
    rw [prod_const]
    exact pow_le_pow_right₀ (by norm_num) (hX.card_points_le c)
  have h2 := (abs_le.mp (h.abs_mean_sub_one_le hη le_rfl hm c.1)).1
  have h3 : (0 : ℝ) < 3 ^ k := by positivity
  rw [density, div_le_iff₀ (h.mean_pos hη hη' le_rfl hm c.1)]
  nlinarith

omit [Fintype B] in
/-- A point has few neighbours in open blocks. -/
theorem Inv.card_open_nbrs_le (hlt : ∀ β, col β < K) (hK0 : 0 < K) (p : V) :
    (#{z | X.graph.Adj p z ∧ (X.home z).1 ∈ O} : ℝ) ≤ (2 * k + 2) * m / K := by
  have hK' : (0 : ℝ) < K := Nat.cast_pos.mpr hK0
  have h1 : #{z | X.graph.Adj p z ∧ (X.home z).1 ∈ O} ≤
      ∑ l ∈ range K, #{z ∈ X.nbrs col l p | (X.home z).1 ∈ O} := by
    refine (card_le_card fun z hz ↦ ?_).trans card_biUnion_le
    obtain ⟨h1, h2⟩ := (mem_filter.mp hz).2
    exact mem_biUnion.mpr ⟨col (X.home z).1, mem_range.mpr (hlt _),
      mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ z, h1, rfl⟩, h2⟩⟩
  refine (Nat.cast_le.mpr h1).trans ?_
  rw [Nat.cast_sum]
  refine (sum_le_card_nsmul _ _ _ fun l hl ↦ h.dropped p l (mem_range.mp hl)).trans_eq ?_
  rw [card_range, nsmul_eq_mul]
  field_simp

/-- The number of possible conflicts that involve a given block. -/
theorem Inv.card_conflicts_le (hX : X.Clean k U η) (hlt : ∀ β, col β < K) (hK0 : 0 < K) (β : B) :
    (#{e : V × V | (β = (X.home e.1).1 ∨ β = (X.home e.2).1) ∧ X.graph.Adj e.1 e.2 ∧
      (X.home e.1).1 ∈ O ∧ (X.home e.2).1 ∈ O} : ℝ) ≤
      m * k * (2 * ((2 * k + 2) * m / K)) := by
  let N (p : V) : Finset V := {z | X.graph.Adj p z ∧ (X.home z).1 ∈ O}
  let T : Finset V := {z | (X.home z).1 = β}
  have h1 : #{e : V × V | (β = (X.home e.1).1 ∨ β = (X.home e.2).1) ∧ X.graph.Adj e.1 e.2 ∧
      (X.home e.1).1 ∈ O ∧ (X.home e.2).1 ∈ O} ≤ ∑ p ∈ T, 2 * #(N p) := by
    refine (card_le_card (t := T.biUnion fun p ↦
      (N p).image (fun q ↦ (p, q)) ∪ (N p).image fun q ↦ (q, p)) fun e he ↦ ?_).trans
      (card_biUnion_le.trans (sum_le_sum fun p _ ↦ (card_union_le _ _).trans
        ((add_le_add card_image_le card_image_le).trans_eq (two_mul _).symm)))
    obtain ⟨hβ, h1, h2, h3⟩ := (mem_filter.mp he).2
    rcases hβ with hβ | hβ
    · exact mem_biUnion.mpr ⟨e.1, mem_filter.mpr ⟨mem_univ _, hβ.symm⟩, mem_union_left _
        (mem_image.mpr ⟨e.2, mem_filter.mpr ⟨mem_univ _, h1, h3⟩, rfl⟩)⟩
    · exact mem_biUnion.mpr ⟨e.2, mem_filter.mpr ⟨mem_univ _, hβ.symm⟩, mem_union_right _
        (mem_image.mpr ⟨e.1, mem_filter.mpr ⟨mem_univ _, h1.symm, h2⟩, rfl⟩)⟩
  have h2 : ∀ p ∈ T, ((2 * #(N p) : ℕ) : ℝ) ≤ 2 * ((2 * k + 2) * m / K) := fun p _ ↦ by
    rw [Nat.cast_mul, Nat.cast_two]
    exact mul_le_mul_of_nonneg_left (h.card_open_nbrs_le hlt hK0 p) zero_le_two
  refine (Nat.cast_le.mpr h1).trans ?_
  rw [Nat.cast_sum]
  refine (sum_le_card_nsmul _ _ _ h2).trans ?_
  rw [nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact_mod_cast hX.card_block_le β

/-- The weight of the valid selections, compared with the probability that the last picks have no
conflict. -/
theorem Inv.prob_mul_le_weight (hX : X.Clean k U η) (hη : 0 ≤ η) (hη' : η ≤ 1 / 18) (hm : 0 < m)
    {P : (B → Fin m) → Prop}
    (hP : ∀ x, P x → ∀ p q, X.Selected O x p → X.Selected O x q → ¬X.graph.Adj p q) :
    prob (X.lastPick O M) P * (exp (-U) / (2 * 3 ^ k)) ^ #O ≤ X.weight O M := by
  unfold prob weight
  rw [mul_comm, ← expect_const_mul]
  refine sum_le_sum fun x _ ↦ ?_
  have e : ∏ β, X.lastPick O M β (x β) =
      (∏ β, uniform B m β (x β)) * ∏ β ∈ O, X.density M (β, x β) := by
    simp only [lastPick, uniform, prod_mul_distrib]
    rw [prod_ite_mem, univ_inter]
  rw [e, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun _ _ ↦ by unfold uniform; positivity)
  beta_reduce
  by_cases hx : P x
  · rw [ite_eq_left hx, mul_one]
    by_cases hv : ∃ p, X.Selected O x p ∧ M p = 0
    · obtain ⟨p, ⟨hp, hp'⟩, h0⟩ := hv
      have hmem : p ∈ X.points ((X.home p).1, x (X.home p).1) :=
        mem_filter.mpr ⟨mem_univ p, Prod.ext rfl hp'.symm⟩
      have h1 : X.density M ((X.home p).1, x (X.home p).1) = 0 := by
        rw [density, mass, prod_eq_zero hmem h0, zero_div]
      rw [prod_eq_zero hp h1, zero_mul]
      split_ifs
      exacts [(exp_pos _).le, le_rfl]
    · rw [ite_eq_left ⟨fun p hp h0 ↦ hv ⟨p, hp, h0⟩, hP x hx⟩, ← prod_const, ← prod_mul_distrib,
        exp_sum]
      refine prod_le_prod₀ (fun β _ ↦ mul_nonneg (h.density_nonneg hη hη' le_rfl hm _)
        (by positivity)) fun β _ ↦ ?_
      refine (mul_le_mul_of_nonneg_right (h.density_le hX hη hη' hm _) (by positivity)).trans ?_
      rw [mul_div_cancel₀ _ (by positivity)]
      exact exp_le_exp.mpr (abs_le.mp (hX.abs_u_le _)).1
  · rw [ite_eq_right hx, mul_zero, mul_zero]
    split_ifs
    exacts [(exp_pos _).le, le_rfl]

/-- The lower bound for the weight after the last batch. -/
theorem Inv.exp_le_weight (hX : X.Clean k U η) (hη : 0 ≤ η) (hη' : η ≤ 1 / 18) (hm : 0 < m)
    (hlt : ∀ β, col β < K) (hK : lastBound k ≤ K) (hK0 : 0 < K) :
    exp (-(lastCost k U * #O)) ≤ X.weight O M := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hK' : (0 : ℝ) < K := Nat.cast_pos.mpr hK0
  have hw := h.isLaws_lastPick hη hη' hm
  let W (e : V × V) : Finset B := {(X.home e.1).1, (X.home e.2).1}
  let bad (e : V × V) (x : B → Fin m) : Prop :=
    X.graph.Adj e.1 e.2 ∧ X.Selected O x e.1 ∧ X.Selected O x e.2
  let r : ℝ := exp 1 ^ 2 * (2 * 3 ^ k / m) ^ 2
  have pick_le : ∀ c : B × Fin m, c.1 ∈ O → X.lastPick O M c.1 c.2 ≤ 2 * 3 ^ k / m := fun c hc ↦ by
    rw [lastPick, ite_eq_left hc, one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right (h.density_le hX hη hη' hm c) hm'.le
  have term : ∀ e, exp (1 * #(W e)) * prob (X.lastPick O M) (bad e) ≤
      if X.graph.Adj e.1 e.2 ∧ (X.home e.1).1 ∈ O ∧ (X.home e.2).1 ∈ O then r else 0 := fun e ↦ by
    split_ifs with he
    · refine mul_le_mul ?_ ?_ (prob_nonneg hw _) (by positivity)
      · rw [one_mul, ← exp_natCast_mul, mul_one]
        exact exp_le_exp.mpr (Nat.cast_le.mpr card_le_two)
      · refine (prob_mono hw fun x hx ↦ ⟨hx.2.1.2, hx.2.2.2⟩).trans
          ((prob_and_eq hw (hX.apart _ _ he.1)).trans_le ?_)
        rw [sq]
        exact mul_le_mul (pick_le _ he.2.1) (pick_le _ he.2.2) (hw.nonneg _ _) (by positivity)
    · refine (mul_eq_zero_of_right _ (le_antisymm ?_ (prob_nonneg hw _))).le
      refine (prob_mono hw (Q := fun _ ↦ False) fun x hx ↦
        he ⟨hx.1, hx.2.1.1, hx.2.2.1⟩).trans_eq ?_
      simp [prob, expect]
  have budget : ∀ β, ∑ e with β ∈ W e, exp (1 * #(W e)) * prob (X.lastPick O M) (bad e) ≤
      1 - exp (-1) := fun β ↦ by
    refine (sum_le_sum fun e _ ↦ term e).trans ?_
    rw [← sum_filter, filter_filter, sum_const, nsmul_eq_mul]
    simp only [W, mem_insert, mem_singleton]
    refine (mul_le_mul_of_nonneg_right (h.card_conflicts_le hX hlt hK0 β)
      (by positivity)).trans ?_
    have h1 : m * k * (2 * ((2 * k + 2) * m / K)) * r =
        16 * (k * (k + 1) * (3 ^ k) ^ 2) * exp 1 ^ 2 / K := by
      simp only [r]
      field_simp
      ring
    have h2 : (200 : ℝ) * ((k + 1) ^ 2 * (3 ^ k) ^ 2) ≤ K := by
      refine le_trans (le_of_eq ?_) (Nat.cast_le.mpr hK)
      rw [lastBound, ← pow_mul, mul_comm k 2, pow_mul]
      push_cast
      norm_num
      ring
    have h3 : (k : ℝ) * (k + 1) * (3 ^ k) ^ 2 ≤ (k + 1) ^ 2 * (3 ^ k) ^ 2 :=
      mul_le_mul_of_nonneg_right (by nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
        (by positivity)
    have h4 : exp 1 ^ 2 ≤ 7.4 := by nlinarith [exp_one_lt_d9, exp_pos 1]
    have h5 := mul_le_mul h3 h4 (by positivity) (by positivity)
    have h6 : 0.63 * (K : ℝ) ≤ (1 - exp (-1)) * K :=
      mul_le_mul_of_nonneg_right (by linarith [exp_neg_one_lt_d9]) hK'.le
    have h7 : (0 : ℝ) ≤ (k + 1) ^ 2 * (3 ^ k) ^ 2 := by positivity
    rw [h1, div_le_iff₀ hK']
    linarith
  obtain ⟨hered, hb⟩ := budget_avoid hw bad W (fun e ↦ insert_nonempty _ _) (fun e x y hx ↦ by
    simp only [bad, Selected, hx _ (mem_insert_self _ _),
      hx _ (mem_insert_of_mem (mem_singleton_self _))]) budget
  -- the blocks of `O` are added one by one
  have h1 := prob_sdiff_le hw zero_le_one univ
    (fun T _ ↦ prob_erase_le hw hered zero_le_one hb T) O
  have h2 : 1 ≤ prob (X.lastPick O M) (avoid bad W (univ \ O)) := by
    rw [← prob_true hw]
    exact prob_mono hw fun x _ e he hx ↦
      (mem_sdiff.mp (he (mem_insert_self _ _))).2 hx.2.1.1
  have h3 : exp (-1) ^ #O ≤ prob (X.lastPick O M) (avoid bad W univ) := by
    rw [← exp_natCast_mul, mul_neg, mul_one, exp_neg, inv_le_iff_one_le_mul₀' (exp_pos _)]
    rw [one_mul] at h1
    exact h2.trans h1
  have h4 : exp (-(lastCost k U * #O)) =
      exp (-1) ^ #O * (exp (-U) / (2 * 3 ^ k)) ^ #O := by
    have h5 : exp (k * log 3 + log 2) = 2 * 3 ^ k := by
      rw [exp_add, exp_natCast_mul, exp_log three_pos, exp_log two_pos, mul_comm]
    rw [← h5, ← mul_pow, ← exp_sub, ← exp_add, ← exp_natCast_mul, lastCost]
    congr 1
    ring
  rw [h4]
  exact (mul_le_mul_of_nonneg_right h3 (by positivity)).trans
    (h.prob_mul_le_weight hX hη hη' hm fun x hx p q hp hq hpq ↦
      hx (p, q) (subset_univ _) ⟨hpq, hp, hq⟩)

end

end WeakLinks.Sample
