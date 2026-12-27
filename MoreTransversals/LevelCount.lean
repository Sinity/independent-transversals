module

public import MoreTransversals.LevelSchedule
public import MoreTransversals.PaletteNine
public import MoreTransversals.Assembly

@[expose] public section

/-!
# The start with nested palettes, and the count

With probability at least one half no stage fails and every label has a level below the last one.
Then some member of the family has large scores.
-/

namespace Palette

open Finset Function Transversals Real
open ConstantTen (Closed unmarked mem_unmarked)
open Potential (pot pot_nonneg scored scored_ge ind ind_nonneg sum_ind count_of_start)

noncomputable section

/-- The probability of a level of at least `l`. -/
def surv (d l : ℕ) : ℝ := if l = 0 then 1 else exp (-(rate (l - 1) / d))

theorem surv_succ (d l : ℕ) : surv d (l + 1) = exp (-(rate l / d)) := by simp [surv]

theorem surv_law {d : ℕ} (hd : 1 ≤ d) :
    Law (surv d) (fun l ↦ (rate (l + 1) - rate l) / d) (fun j ↦ later j / d) (2.35 : ℝ)⁻¹ := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  refine ⟨by simp [surv], fun l ↦ ?_, fun l ↦ ?_, fun l ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, by norm_num⟩
  · unfold surv
    split_ifs
    · norm_num
    · exact exp_pos _
  · cases l with
    | zero =>
      rw [surv_succ, surv, if_pos rfl, exp_le_one_iff]
      have := rate_pos 0
      have : 0 ≤ rate 0 / d := by positivity
      linarith
    | succ l =>
      rw [surv_succ, surv_succ, exp_le_exp, neg_le_neg_iff]
      gcongr
      exact rate_mono l
  · rw [surv_succ, show l + 2 = l + 1 + 1 by ring, surv_succ]
    have e : exp (-(rate (l + 1) / d)) =
        exp (-(rate l / d)) * exp (-((rate (l + 1) - rate l) / d)) := by
      rw [← exp_add]; congr 1; ring
    rw [e]
    have h1 := add_one_le_exp (-((rate (l + 1) - rate l) / d))
    have h2 := mul_le_mul_of_nonneg_left h1 (exp_pos (-(rate l / d))).le
    linarith
  · have := later_pos j
    positivity
  · have h1 := div_le_div_of_nonneg_right (later_tail j) hd0.le
    refine le_trans (le_of_eq ?_) h1
    ring

theorem rate_ge (j : ℕ) : 42 * (j : ℝ) ≤ rate j := by
  have h4 : 1 + (j : ℝ) * 0.5 ≤ 1.5 ^ j := by
    have := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 0.5) j
    norm_num at this ⊢
    linarith
  have h1 : (84 : ℝ) ≤ level j / 0.094 := by
    rw [le_div_iff₀ (by norm_num)]
    linarith [level_ge j]
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  rw [rate_eq]
  calc
    _ ≤ (1 + (j : ℝ) * 0.5) * 84 := by linarith
    _ ≤ _ := by gcongr

/-- The score of a level. -/
def score (J l : ℕ) : ℝ := (if l = 0 then 1 else 0) + 1 / 2 * late J (2.35 : ℝ)⁻¹ 0 l

theorem score_eq {J l : ℕ} (hl : l < J) :
    score J l = (1 / 2) ^ (if 0 < l then 1 else 0) * (2.35 : ℝ)⁻¹ ^ (l - (0 + 1)) := by
  rcases Nat.eq_zero_or_pos l with rfl | h
  · simp [score, late]
  · rw [score, if_neg (by omega), late, if_pos ⟨h, hl⟩, if_pos h]
    ring

theorem score_mem (J l : ℕ) : 0 ≤ score J l ∧ score J l ≤ 1 := by
  have h : 0 ≤ late J (2.35 : ℝ)⁻¹ 0 l ∧ late J (2.35 : ℝ)⁻¹ 0 l ≤ 1 := by
    unfold late
    split_ifs
    · exact ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩
    · norm_num
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · have : late J (2.35 : ℝ)⁻¹ 0 0 = 0 := by simp [late]
    rw [score, this]
    norm_num
  · rw [score, if_neg (by omega)]
    constructor <;> linarith [h.1, h.2]

theorem mean_score {d J : ℕ} (hd : 1 ≤ d) (hJ : 0 < J) :
    ∑ l : Fin (J + 1), pr J (surv d) l.val * score J l.val ≤ 7475 / 47 / d := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have L := surv_law hd
  have h1 := sum_late (J := J) L 0
  have e : ∑ l : Fin (J + 1), pr J (surv d) l.val * score J l.val = pr J (surv d) 0 +
      1 / 2 * ∑ l : Fin (J + 1), pr J (surv d) l.val * late J (2.35 : ℝ)⁻¹ 0 l.val := by
    rw [Fin.sum_univ_eq_sum_range (fun l ↦ pr J (surv d) l * score J l),
      Fin.sum_univ_eq_sum_range (fun l ↦ pr J (surv d) l * late J (2.35 : ℝ)⁻¹ 0 l), mul_sum]
    have e1 (l : ℕ) : pr J (surv d) l * score J l = (if l = 0 then pr J (surv d) l else 0) +
        1 / 2 * (pr J (surv d) l * late J (2.35 : ℝ)⁻¹ 0 l) := by
      unfold score
      split_ifs <;> ring
    simp only [e1, sum_add_distrib]
    congr 1
    simp
  have h2 : pr J (surv d) 0 ≤ rate 0 / d := by
    rw [pr, if_pos hJ, surv_succ, surv, if_pos rfl]
    linarith [add_one_le_exp (-(rate 0 / d))]
  have h3 : surv d (0 + 1) * (later 0 / d) ≤ 1 * (later 0 / d) := by
    have := later_pos 0
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have := L.anti 0
    rwa [L.one] at this
  have e2 : rate 0 / d + 1 / 2 * (1 * (later 0 / d)) = 7475 / 47 / d := by
    have a1 : rate 0 = 3950 / 47 := by norm_num [rate, level, share]
    have a2 : later 0 = 150 := by norm_num [later]
    rw [a1, a2]
    ring
  rw [e]
  linarith

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {G : SimpleGraph (ι × κ)} [DecidableRel G.Adj] {d : ℕ} {F : Finset (ι → κ)}
  {Q : (ι → κ) → ℝ} {s : ℝ}

theorem tail_shares (j : ℕ) : share (j + 1) + 2 * share (j + 1) ≤ 2 * share j := by
  have e : share j / 1.5 = 2 / 3 * share j := by ring
  rw [share_succ, e]
  linarith

theorem loss_le (n : ℕ) : (1 : ℝ) ≤ (125331 / 100000) ^ n *
    ((1 / 2 : ℝ) ^ (share 0 * n) * (2.35 : ℝ)⁻¹ ^ (2 * share 0 * n)) := by
  have e0 : share 0 = 0.094 := by norm_num [share]
  have e : (1 / 2 : ℝ) ^ (share 0 * n) * (2.35 : ℝ)⁻¹ ^ (2 * share 0 * n) =
      ((1 / 2 : ℝ) ^ (0.094 : ℝ) * (2.35 : ℝ)⁻¹ ^ (0.188 : ℝ)) ^ n := by
    rw [e0, mul_pow, rpow_mul (by norm_num), rpow_mul (by norm_num), rpow_natCast, rpow_natCast]
    norm_num
  rw [e, ← mul_pow]
  refine one_le_pow₀ ?_
  refine (pow_le_pow_iff_left₀ (by norm_num) (by positivity) (by norm_num : 500 ≠ 0)).1 ?_
  rw [one_pow, mul_pow, mul_pow, ← rpow_natCast ((1 / 2 : ℝ) ^ (0.094 : ℝ)),
    ← rpow_natCast ((2.35 : ℝ)⁻¹ ^ (0.188 : ℝ)), ← rpow_mul (by norm_num),
    ← rpow_mul (by norm_num),
    show (0.094 : ℝ) * ((500 : ℕ) : ℝ) = ((47 : ℕ) : ℝ) by norm_num,
    show (0.188 : ℝ) * ((500 : ℕ) : ℝ) = ((94 : ℕ) : ℝ) by norm_num, rpow_natCast, rpow_natCast,
    show (125331 / 100000 : ℝ) ^ 500 = ((125331 / 100000) ^ 250) ^ 2 by rw [← pow_mul]]
  norm_num

/-- A member with few rows outside the palettes has large scores. -/
theorem scores_ge {J : ℕ} {lv : ι × κ → Fin (J + 1)} (hJ : ∀ v, (lv v).val < J) (h0 : 0 < J)
    {X : ι → κ} (hX : ∀ l < J, (#(unmarked (upTo lv l) X) : ℝ) ≤ share l * Fintype.card ι) :
    (1 : ℝ) ≤ (125331 / 100000) ^ Fintype.card ι * ∏ i, score J (lv (i, X i)).val := by
  refine (loss_le (Fintype.card ι)).trans ?_
  have h1 := levels_le (δ := share) (τ := fun j ↦ 2 * share j) tail_shares (fun j ↦ by have := share_pos j; positivity) hJ (X := X)
    (j := 0) fun l _ hl ↦ hX l hl
  have h2 := hX 0 h0
  have e2 : #(unmarked (upTo lv 0) X) = ∑ i, if 0 < (lv (i, X i)).val then 1 else 0 := by
    rw [← card_filter]
    congr 1
    ext i
    simp only [mem_unmarked, mem_upTo, not_le, mem_filter, mem_univ, true_and]
  rw [prod_congr rfl fun i _ ↦ score_eq (hJ (i, X i)), prod_mul_distrib, prod_pow_eq_pow_sum,
    prod_pow_eq_pow_sum, ← e2, ← rpow_natCast (1 / 2 : ℝ), ← rpow_natCast (2.35 : ℝ)⁻¹]
  gcongr ?_ * (?_ * ?_)
  · exact rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) h2
  · exact rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) h1

open scoped Classical in
/-- **The start.** Some member of the family has a small potential, for every `s`. -/
theorem start (h : Closed G d F) (hN : 5000 ≤ Fintype.card ι) (hF : F.Nonempty)
    (hQ : ∀ τ, 0 ≤ Q τ) (hs : 0 ≤ s) :
    ∃ Y ∈ F, pot Q s univ Y ≤ 2 * (125331 / 100000) ^ Fintype.card ι *
      ((1 + s * (7475 / 47 / d)) ^ Fintype.card ι * ∑ τ, Q τ) := by
  have hd := h.d_pos
  have L := surv_law h.pos
  obtain ⟨X₀, hX₀, hmin⟩ := exists_min_image F (pot Q s univ) hF
  refine ⟨X₀, hX₀, ?_⟩
  set a := pot Q s univ X₀
  set n := Fintype.card ι
  have ha0 : 0 ≤ a := pot_nonneg hQ hs
  let ord : ι × κ → ℕ := fun v ↦ Fintype.equivFin (ι × κ) v
  have ho : Injective ord := fun a b e ↦ (Fintype.equivFin (ι × κ)).injective (Fin.ext e)
  -- so many levels that the last one is rare
  obtain ⟨m, hm⟩ : ∃ m : ℕ, Fintype.card (ι × κ) * surv d (m + 1) ≤ 1 / 6 := by
    set c : ℝ := ((Fintype.card (ι × κ) : ℕ) : ℝ)
    have hc : 0 ≤ c := Nat.cast_nonneg _
    obtain ⟨m, hm⟩ := exists_nat_ge (d * (6 * c))
    refine ⟨m, ?_⟩
    have h1 : 6 * c ≤ rate m / d := by
      rw [le_div_iff₀ hd]
      have := rate_ge m
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith
    have h2 := add_one_le_exp (rate m / d)
    rw [surv_succ, exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
    linarith
  obtain ⟨J, hJe⟩ : ∃ J, J = m + 1 := ⟨_, rfl⟩
  rw [← hJe] at hm
  have hJ0 : 0 < J := by omega
  let bad (lv : ι × κ → Fin (J + 1)) : Prop :=
    (∃ v, (lv v).val = J) ∨ ∃ j < J, Fails G ord share (fun j ↦ 2 * share j) lv j
  have hbad : ∑ lv, law (surv d) lv * (if bad lv then 1 else 0) ≤ 1 / 2 := by
    have h1 (lv : ι × κ → Fin (J + 1)) : law (surv d) lv * (if bad lv then (1 : ℝ) else 0) ≤
        law (surv d) lv * (if ∃ v, (lv v).val = J then 1 else 0) + ∑ j ∈ range J,
          law (surv d) lv *
            (if Fails G ord share (fun j ↦ 2 * share j) lv j then 1 else 0) := by
      rw [← mul_sum, ← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (law_nonneg L lv)
      have p1 : (0 : ℝ) ≤ if ∃ v, (lv v).val = J then 1 else 0 := by split_ifs <;> norm_num
      have p2 (j : ℕ) : (0 : ℝ) ≤
          if Fails G ord share (fun j ↦ 2 * share j) lv j then 1 else 0 := by
        split_ifs <;> norm_num
      by_cases hb : bad lv
      · rw [if_pos hb]
        rcases hb with hb | ⟨j, hj, hb⟩
        · rw [if_pos hb]
          linarith [sum_nonneg fun j (_ : j ∈ range J) ↦ p2 j]
        · have := single_le_sum (fun j _ ↦ p2 j) (mem_range.2 hj)
          rw [if_pos hb] at this
          linarith
      · rw [if_neg hb]
        exact add_nonneg p1 (sum_nonneg fun j _ ↦ p2 j)
    refine (sum_le_sum fun lv _ ↦ h1 lv).trans ?_
    rw [sum_add_distrib, sum_comm]
    have h2 := never_le (V := ι × κ) (J := J) L
    have h3 : ∑ j ∈ range J, ∑ lv : ι × κ → Fin (J + 1), law (surv d) lv *
        (if Fails G ord share (fun j ↦ 2 * share j) lv j then 1 else 0) ≤
        ∑ j ∈ range J, (1 / 4 : ℝ) ^ (j + 1) := by
      refine sum_le_sum fun j hj ↦ ?_
      refine le_trans ?_ (exp_expo_le hN j)
      exact fails_le h (by norm_num) L (mem_range.1 hj) (surv_succ d j) (share_pos j)
        (by linarith [share_le j]) (later_pos j) (rate'_pos j) (gap_ge' j) (cost_nonneg j)
        (theta_nonneg j) ho
    have h4 (J : ℕ) : ∑ j ∈ range J, (1 / 4 : ℝ) ^ (j + 1) = 1 / 3 - 1 / 3 * (1 / 4) ^ J := by
      induction J with
      | zero => norm_num
      | succ J ih => rw [sum_range_succ, ih, pow_succ]; ring
    rw [h4] at h3
    have h5 : (0 : ℝ) ≤ 1 / 3 * (1 / 4) ^ J := by positivity
    linarith
  -- the mean of the scored sum
  let S (lv : ι × κ → Fin (J + 1)) : ℝ := scored Q s fun v ↦ score J (lv v).val
  have hS (lv) : 0 ≤ S lv := Potential.scored_nonneg hQ hs fun v ↦ (score_mem J _).1
  have good (lv : ι × κ → Fin (J + 1)) (hb : ¬ bad lv) :
      a ≤ (125331 / 100000) ^ n * S lv := by
    have hb1 (v) : (lv v).val < J := by
      have := (lv v).isLt
      have : (lv v).val ≠ J := fun e ↦ hb (.inl ⟨v, e⟩)
      omega
    obtain ⟨X, hX, hX'⟩ := descend h hF ord (δ := share) (τ := fun j ↦ 2 * share j) tail_shares
      (fun j ↦ by have := share_pos j; positivity) hb1 fun j hj hf ↦ hb (.inr ⟨j, hj, hf⟩)
    have h1 := scores_ge hb1 hJ0 hX'
    have h2 := scored_ge hQ hs (w := fun v ↦ score J (lv v).val) (fun v ↦ score_mem J _) X
    have h3 : 0 ≤ ∏ i, score J (lv (i, X i)).val := prod_nonneg fun i _ ↦ (score_mem J _).1
    calc
      a ≤ pot Q s univ X * 1 := by rw [mul_one]; exact hmin X hX
      _ ≤ pot Q s univ X * ((125331 / 100000) ^ n * ∏ i, score J (lv (i, X i)).val) :=
        mul_le_mul_of_nonneg_left h1 (pot_nonneg hQ hs)
      _ = (125331 / 100000) ^ n * (pot Q s univ X * ∏ i, score J (lv (i, X i)).val) := by ring
      _ ≤ _ := by gcongr
  have low : a / 2 ≤ (125331 / 100000) ^ n * ∑ lv, law (surv d) lv * S lv := by
    have h1 (lv : ι × κ → Fin (J + 1)) :
        law (surv d) lv * a - law (surv d) lv * (if bad lv then 1 else 0) * a ≤
          (125331 / 100000) ^ n * (law (surv d) lv * S lv) := by
      have p := law_nonneg L lv
      split_ifs with hb
      · have := hS lv
        have : 0 ≤ (125331 / 100000) ^ n * (law (surv d) lv * S lv) := by positivity
        linarith
      · have := mul_le_mul_of_nonneg_left (good lv hb) p
        linarith
    have h2 := sum_le_sum fun lv (_ : lv ∈ univ) ↦ h1 lv
    rw [sum_sub_distrib, ← sum_mul, ← sum_mul, sum_law L, one_mul, ← mul_sum] at h2
    have h3 := mul_le_mul_of_nonneg_right hbad ha0
    linarith
  have mean : ∑ lv, law (surv d) lv * S lv ≤
      (1 + s * (7475 / 47 / d)) ^ n * ∑ τ, Q τ := by
    have h1 (τ : ι → κ) : ∑ lv : ι × κ → Fin (J + 1), law (surv d) lv *
        ∏ i, (1 + s * score J (lv (i, τ i)).val) ≤ (1 + s * (7475 / 47 / d)) ^ n := by
      have inj : Set.InjOn (fun i ↦ (i, τ i)) ((univ : Finset ι) : Set ι) :=
        fun _ _ _ _ e ↦ (Prod.mk.inj e).1
      have h2 := mean_prod (J := J) L (univ.image fun i ↦ (i, τ i)) fun l ↦ 1 + s * score J l
      simp only [prod_image inj] at h2
      rw [h2, card_image_of_injOn inj, card_univ]
      have h3 : ∑ l : Fin (J + 1), pr J (surv d) l.val * (1 + s * score J l.val) =
          1 + s * ∑ l : Fin (J + 1), pr J (surv d) l.val * score J l.val := by
        have e1 (l : Fin (J + 1)) : pr J (surv d) l.val * (1 + s * score J l.val) =
            pr J (surv d) l.val + s * (pr J (surv d) l.val * score J l.val) := by ring
        simp only [e1]
        rw [sum_add_distrib, sum_pr L, ← mul_sum]
      have h4 : 0 ≤ ∑ l : Fin (J + 1), pr J (surv d) l.val * score J l.val :=
        sum_nonneg fun l _ ↦ mul_nonneg (pr_nonneg L _) (score_mem J _).1
      rw [h3]
      have := mean_score h.pos hJ0
      gcongr
    calc
      _ = ∑ τ, Q τ * ∑ lv : ι × κ → Fin (J + 1), law (surv d) lv *
          ∏ i, (1 + s * score J (lv (i, τ i)).val) := by
        simp only [S, scored, mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun τ _ ↦ sum_congr rfl fun lv _ ↦ by ring
      _ ≤ ∑ τ, Q τ * (1 + s * (7475 / 47 / d)) ^ n :=
        sum_le_sum fun τ _ ↦ mul_le_mul_of_nonneg_left (h1 τ) (hQ τ)
      _ = _ := by rw [← sum_mul, mul_comm]
  have fin := mul_le_mul_of_nonneg_left mean
    (by positivity : (0 : ℝ) ≤ (125331 / 100000) ^ n)
  linarith

/-- Under the rule for three helpers the base is `d / 6.5`, up to the factor two. -/
theorem count_levels (h : Closed G d F) (hN : 5000 ≤ Fintype.card ι) (hF : F.Nonempty)
    (three : ∀ X, ∀ s : ℝ, 0 ≤ s → 4 * Fintype.card ι * d * pot (ind F) s univ X ≤
      (5 * d + 37 / 3 * s) * ∑ i, pot (ind F) s (univ.erase i) X) :
    (d : ℝ) ^ Fintype.card ι ≤ 2 * (6.5 ^ Fintype.card ι * #F) := by
  have hd := h.d_pos
  refine count_of_start h (by omega) (t := 1 / 624) (c := 248451 / 100000)
    (M := 125331 / 100000 * (1 + 7475 / 47 / 624)) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) three (by norm_num) ?_ (by norm_num)
  obtain ⟨X, hX, h1⟩ := start h hN hF ind_nonneg (by positivity : (0 : ℝ) ≤ d * (1 / 624))
  refine ⟨X, hX, h1.trans (le_of_eq ?_)⟩
  have e : (d * (1 / 624) * (7475 / 47 / d) : ℝ) = 7475 / 47 / 624 := by field_simp
  rw [e, sum_ind, mul_pow]
  ring

end

end Palette
