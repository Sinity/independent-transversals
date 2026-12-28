import Helpers.Schedule
import MoreTransversals.Count

/-!
# The start

For every law `Q` some member of a nonempty closed family has a small potential.
-/

namespace Helpers

open Finset Function Real Filter
open Palette (law law_nonneg sum_law never_le mean_prod sum_pr sum_late)
open ConstantTen (Closed copies power mem_power card_power)
open Potential (pot agr pot_nonneg scored scored_ge)
open scoped Topology

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {G : SimpleGraph (ι × κ)} [DecidableRel G.Adj] {d : ℕ} {F : Finset (ι → κ)}
  {Q : (ι → κ) → ℝ} {s : ℝ}

noncomputable section

/-- The score of a level. -/
def score (J l : ℕ) : ℝ := (if l = 0 then 1 else 0) + Palette.late J (1.0201 : ℝ)⁻¹ 0 l

theorem score_eq {J l : ℕ} (hl : l < J) : score J l = (1.0201 : ℝ)⁻¹ ^ (l - (0 + 1)) := by
  rcases Nat.eq_zero_or_pos l with rfl | h
  · simp [score, Palette.late]
  · rw [score, if_neg (by omega), Palette.late, if_pos ⟨h, hl⟩, zero_add]

theorem score_mem (J l : ℕ) : 0 ≤ score J l ∧ score J l ≤ 1 := by
  unfold score Palette.late
  have h1 : (0 : ℝ) ≤ (1.0201 : ℝ)⁻¹ ^ (l - (0 + 1)) := by positivity
  have h2 : (1.0201 : ℝ)⁻¹ ^ (l - (0 + 1)) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  by_cases hl : l = 0
  · simp [hl]
  · rw [if_neg hl, zero_add]
    split_ifs
    · exact ⟨h1, h2⟩
    · norm_num

/-- The mean of the score, times `d`. -/
def meanZ : ℝ := 2199223 / 33500

theorem mean_score {J : ℕ} (hd : 1 ≤ d) (hJ : 0 < J) :
    ∑ l : Fin (J + 1), Palette.pr J (surv d) l.val * score J l.val ≤ meanZ / d := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have L := surv_law hd
  have h1 := sum_late (J := J) L 0
  have e : ∑ l : Fin (J + 1), Palette.pr J (surv d) l.val * score J l.val = Palette.pr J (surv d) 0 +
      ∑ l : Fin (J + 1), Palette.pr J (surv d) l.val * Palette.late J (1.0201 : ℝ)⁻¹ 0 l.val := by
    rw [Fin.sum_univ_eq_sum_range (fun l ↦ Palette.pr J (surv d) l * score J l),
      Fin.sum_univ_eq_sum_range (fun l ↦ Palette.pr J (surv d) l * Palette.late J (1.0201 : ℝ)⁻¹ 0 l)]
    simp only [score, mul_add, sum_add_distrib]
    congr 1
    simp
  have h2 : Palette.pr J (surv d) 0 ≤ dead 0 / d := by
    rw [Palette.pr, if_pos hJ, surv_succ, surv, if_pos rfl]
    linarith [add_one_le_exp (-(dead 0 / d))]
  have h3 : surv d (0 + 1) * (later 0 / d) ≤ 1 * (later 0 / d) := by
    have := later_pos 0
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have := L.anti 0
    rwa [L.one] at this
  have e2 : dead 0 / d + 1 * (later 0 / d) = meanZ / d := by
    rw [dead_eq, later_eq, meanZ]
    field_simp
    norm_num
  rw [e]
  linarith

/-- The start loses the factor `1.01 ^ 18` in every row. -/
theorem scores_ge {J : ℕ} {lv : ι × κ → Fin (J + 1)} (hJ : ∀ v, (lv v).val < J)
    {X : ι → κ} (hX : ∀ j < J, #(word X ∩ lateSet lv j) ≤ ⌊share j * Fintype.card ι⌋₊) :
    (1 : ℝ) ≤ ((1.01 : ℝ) ^ 18) ^ Fintype.card ι * ∏ i, score J (lv (i, X i)).val := by
  have h1 := levels_sum (δ := share) (τ := tail) (n := Fintype.card ι) (Nat.cast_nonneg _)
    share_tail tail_nonneg hJ (j := 0) (A := word X) fun i _ hi ↦
      (Nat.cast_le.2 (hX i hi)).trans (Nat.floor_le (by have := share_pos i; positivity))
  have e0 : tail 0 = 9 := by norm_num [tail, share]
  rw [e0, word, sum_image fun a _ b _ e ↦ (Prod.mk.inj e).1] at h1
  have h2 : ∑ i, ((lv (i, X i)).val - (0 + 1)) ≤ 9 * Fintype.card ι := by exact_mod_cast h1
  rw [prod_congr rfl fun i _ ↦ score_eq (hJ (i, X i)), prod_pow_eq_pow_sum, inv_pow,
    ← div_eq_mul_inv, one_le_div (by positivity)]
  calc
    _ ≤ (1.0201 : ℝ) ^ (9 * Fintype.card ι) := pow_le_pow_right₀ (by norm_num) h2
    _ = _ := by
      rw [pow_mul]
      congr 1
      norm_num

/-- The bound for the failures at one deadline. -/
def miss (d : ℕ) (n : ℝ) : ℝ := exp (n * -((1 / 8000) ^ 2 / (4 * d))) + exp (n * -(1 / 4000))

theorem slow {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * exp (n * -c)) atTop (𝓝 0) := by
  have t1 : Tendsto (fun x : ℝ ↦ x * exp (-x)) atTop (𝓝 0) := by
    simpa using tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have t2 : Tendsto (fun n : ℕ ↦ 1 / c * ((n * c : ℝ) * exp (-(n * c : ℝ)))) atTop
      (𝓝 (1 / c * 0)) :=
    (t1.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hc)).const_mul _
  rw [mul_zero] at t2
  refine t2.congr fun n ↦ ?_
  rw [mul_neg]
  field_simp

/-- For many rows the failures and the last level are rare. -/
theorem large (d : ℕ) (hd : 1 ≤ d) : ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N,
    n * (2 * d : ℝ) * surv d n + n * miss d n ≤ 1 / 2 := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have t2 := (slow one_pos).const_mul (2 * d : ℝ)
  have t3 := (slow (c := (1 / 8000) ^ 2 / (4 * d)) (by positivity)).add
    (slow (c := 1 / 4000) (by norm_num))
  have t4 := tendsto_pow_const_div_const_pow_of_one_lt 2 (by norm_num : (1 : ℝ) < 1.01)
  have ev := ((t2.add t3).eventually (gt_mem_nhds (by norm_num : 2 * d * 0 + (0 + 0) < (1 / 2 : ℝ)))).and
    ((t4.eventually (gt_mem_nhds one_pos)).and (eventually_ge_atTop (d + 1)))
  obtain ⟨N, hN⟩ := eventually_atTop.1 ev
  refine ⟨N + 1, by omega, fun n hn ↦ ?_⟩
  obtain ⟨h1, h2, h3⟩ := hN n (by omega)
  have hn1 : 1 ≤ n := by omega
  have hnd : (d : ℝ) ≤ n := by exact_mod_cast (by omega : d ≤ n)
  have h4 : surv d n ≤ exp (n * -1) := by
    rw [mul_neg_one]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [surv_succ, exp_le_exp, neg_le_neg_iff, le_div_iff₀ hd0]
    rw [div_lt_one (by positivity), pow_succ (1.01 : ℝ)] at h2
    have h6 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have h7 : ((m + 1 : ℕ) : ℝ) * d ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := by
      rw [sq]; exact mul_le_mul_of_nonneg_left hnd (by positivity)
    rw [dead_eq]
    norm_num at h2 h7 ⊢
    have h5 : (0 : ℝ) < (101 / 100) ^ m := by positivity
    linarith
  have h5 : n * (2 * d : ℝ) * surv d n ≤ 2 * d * (n * exp (n * -1)) := by
    have := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ n * (2 * d))
    linarith
  unfold miss
  linarith

open scoped Classical in
/-- **The start, up to a factor two.** -/
theorem start_large (h : Closed G d F) (hF : F.Nonempty) (hQ : ∀ τ, 0 ≤ Q τ) (hs : 0 ≤ s)
    (hN1 : 1 ≤ Fintype.card ι) (hN : Fintype.card ι * (2 * d : ℝ) * surv d (Fintype.card ι) +
      Fintype.card ι * miss d (Fintype.card ι) ≤ 1 / 2) :
    ∃ Y ∈ F, pot Q s univ Y ≤ 2 * ((((1.01 : ℝ) ^ 18) ^ Fintype.card ι) *
      ((1 + s * (meanZ / d)) ^ Fintype.card ι * ∑ τ, Q τ)) := by
  have hd := h.d_pos
  have L := surv_law h.pos
  obtain ⟨X₀, hX₀, hmin⟩ := exists_min_image F (pot Q s univ) hF
  refine ⟨X₀, hX₀, ?_⟩
  set a := pot Q s univ X₀
  obtain ⟨J, hJ⟩ : ∃ J, J = Fintype.card ι := ⟨_, rfl⟩
  have hJ0 : 0 < J := by omega
  set E : ℝ := ((1.01 : ℝ) ^ 18) ^ Fintype.card ι with hE
  have hE0 : 0 < E := by positivity
  have ha0 : 0 ≤ a := pot_nonneg hQ hs
  let fail (j : ℕ) (lv : ι × κ → Fin (J + 1)) : Prop := (∀ v, (lv v).val < J) ∧ ∃ I A,
    Event G (lateSet lv) (fun i ↦ ⌊share i * Fintype.card ι⌋₊) J j I A
  let bad (lv : ι × κ → Fin (J + 1)) : Prop := (∃ v, (lv v).val = J) ∨ ∃ j < J, fail j lv
  have hbad : ∑ lv, law (surv d) lv * (if bad lv then 1 else 0) ≤ 1 / 2 := by
    have h1 (lv : ι × κ → Fin (J + 1)) : law (surv d) lv * (if bad lv then (1 : ℝ) else 0) ≤
        law (surv d) lv * (if ∃ v, (lv v).val = J then 1 else 0) + ∑ j ∈ range J,
          law (surv d) lv * (if fail j lv then 1 else 0) := by
      rw [← mul_sum, ← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (law_nonneg L lv)
      have p1 : (0 : ℝ) ≤ if ∃ v, (lv v).val = J then 1 else 0 := by split_ifs <;> norm_num
      have p2 (j : ℕ) : (0 : ℝ) ≤ if fail j lv then 1 else 0 := by split_ifs <;> norm_num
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
        (if fail j lv then 1 else 0) ≤
        ∑ _j ∈ range J, miss d (Fintype.card ι) := by
      refine sum_le_sum fun j hj ↦ ?_
      refine (fail_le h (by norm_num) L (mem_range.1 hj) (α := 1 / 8000) (surv_succ d j)
        (dead_pos j) (share_pos j) (later_pos j) (boost_nonneg j) (by norm_num) share_tail
        tail_nonneg (fun j ↦ (share_pos j).le) (log_boost j)).trans ?_
      unfold miss
      gcongr
      exact rateOf_le j
    rw [sum_const, card_range, nsmul_eq_mul] at h3
    rw [Fintype.card_prod, h.size] at h2
    push_cast at h2
    have hc : miss d (Fintype.card ι) = miss d J := by rw [hJ]
    rw [hc] at h3
    rw [← hJ] at hN h2
    linarith
  let S (lv : ι × κ → Fin (J + 1)) : ℝ := scored Q s fun v ↦ score J (lv v).val
  have hS (lv) : 0 ≤ S lv := Potential.scored_nonneg hQ hs fun v ↦ (score_mem J _).1
  have good (lv : ι × κ → Fin (J + 1)) (hb : ¬ bad lv) : a ≤ E * S lv := by
    have hb1 (v) : (lv v).val < J := by
      have := (lv v).isLt
      have : (lv v).val ≠ J := fun e ↦ hb (.inl ⟨v, e⟩)
      omega
    obtain ⟨X, hX, hX'⟩ := all_quotas (late := lateSet lv)
      (q := fun i ↦ ⌊share i * Fintype.card ι⌋₊) (J := J) h hF
      (fun j i hij v hv ↦ mem_lateSet.2 (hij.trans (mem_lateSet.1 hv)))
      fun j hj I A hA ↦ hb (.inr ⟨j, hj, hb1, I, A, hA⟩)
    have h1 := scores_ge hb1 hX'
    have h2 := scored_ge hQ hs (w := fun v ↦ score J (lv v).val) (fun v ↦ score_mem J _) X
    calc
      a ≤ pot Q s univ X * 1 := by rw [mul_one]; exact hmin X hX
      _ ≤ pot Q s univ X * (E * ∏ i, score J (lv (i, X i)).val) :=
        mul_le_mul_of_nonneg_left h1 (pot_nonneg hQ hs)
      _ = E * (pot Q s univ X * ∏ i, score J (lv (i, X i)).val) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 hE0.le
  have low : a / 2 ≤ E * ∑ lv, law (surv d) lv * S lv := by
    have h1 (lv : ι × κ → Fin (J + 1)) :
        law (surv d) lv * a - law (surv d) lv * (if bad lv then 1 else 0) * a ≤
          E * (law (surv d) lv * S lv) := by
      have p := law_nonneg L lv
      split_ifs with hb
      · have := hS lv
        have : 0 ≤ E * (law (surv d) lv * S lv) := by positivity
        linarith
      · have := mul_le_mul_of_nonneg_left (good lv hb) p
        linarith
    have h2 := sum_le_sum fun lv (_ : lv ∈ univ) ↦ h1 lv
    rw [sum_sub_distrib, ← sum_mul, ← sum_mul, sum_law L, one_mul, ← mul_sum] at h2
    have h3 := mul_le_mul_of_nonneg_right hbad ha0
    linarith
  have mean : ∑ lv, law (surv d) lv * S lv ≤
      (1 + s * (meanZ / d)) ^ Fintype.card ι * ∑ τ, Q τ := by
    have h1 (τ : ι → κ) : ∑ lv : ι × κ → Fin (J + 1), law (surv d) lv *
        ∏ i, (1 + s * score J (lv (i, τ i)).val) ≤ (1 + s * (meanZ / d)) ^ Fintype.card ι := by
      have inj : Set.InjOn (fun i ↦ (i, τ i)) ((univ : Finset ι) : Set ι) :=
        fun _ _ _ _ e ↦ (Prod.mk.inj e).1
      have h2 := mean_prod (J := J) L (univ.image fun i ↦ (i, τ i)) fun l ↦ 1 + s * score J l
      simp only [prod_image inj] at h2
      rw [h2, card_image_of_injOn inj, card_univ]
      have h3 : ∑ l : Fin (J + 1), Palette.pr J (surv d) l.val * (1 + s * score J l.val) =
          1 + s * ∑ l : Fin (J + 1), Palette.pr J (surv d) l.val * score J l.val := by
        have e1 (l : Fin (J + 1)) : Palette.pr J (surv d) l.val * (1 + s * score J l.val) =
            Palette.pr J (surv d) l.val + s * (Palette.pr J (surv d) l.val * score J l.val) := by ring
        simp only [e1]
        rw [sum_add_distrib, sum_pr L, ← mul_sum]
      have h4 : 0 ≤ ∑ l : Fin (J + 1), Palette.pr J (surv d) l.val * score J l.val :=
        sum_nonneg fun l _ ↦ mul_nonneg (Palette.pr_nonneg L _) (score_mem J _).1
      rw [h3]
      have := mean_score h.pos hJ0
      gcongr
    calc
      _ = ∑ τ, Q τ * ∑ lv : ι × κ → Fin (J + 1), law (surv d) lv *
          ∏ i, (1 + s * score J (lv (i, τ i)).val) := by
        simp only [S, scored, mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun τ _ ↦ sum_congr rfl fun lv _ ↦ by ring
      _ ≤ ∑ τ, Q τ * (1 + s * (meanZ / d)) ^ Fintype.card ι :=
        sum_le_sum fun τ _ ↦ mul_le_mul_of_nonneg_left (h1 τ) (hQ τ)
      _ = _ := by rw [← sum_mul, mul_comm]
  have fin := mul_le_mul_of_nonneg_left mean hE0.le
  linarith

/-- The potential of a word on many copies, for the product law. -/
theorem pot_power (t : ℕ) (X : Fin t × ι → κ) :
    pot (fun τ : Fin t × ι → κ ↦ ∏ k, Q fun i ↦ τ (k, i)) s univ X =
      ∏ k, pot Q s univ fun i ↦ X (k, i) := by
  simp only [pot]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ,
    ← (Equiv.curry (Fin t) ι κ).sum_comp]
  refine sum_congr rfl fun τ _ ↦ ?_
  rw [prod_mul_distrib]
  congr 1
  rw [agr, Fintype.prod_prod_type]
  rfl

theorem sum_power (t : ℕ) :
    ∑ τ : Fin t × ι → κ, ∏ k, Q (fun i ↦ τ (k, i)) = (∑ τ, Q τ) ^ t := by
  have h := Finset.prod_univ_sum (fun _ : Fin t ↦ (univ : Finset (ι → κ))) fun _ τ ↦ Q τ
  rw [prod_const, card_univ, Fintype.card_fin, Fintype.piFinset_univ,
    ← (Equiv.curry (Fin t) ι κ).sum_comp] at h
  exact h.symm

/-- **The start.** Some member of every nonempty closed family has a small potential, for every
nonnegative weight and every parameter. -/
theorem start (h : Closed G d F) (hF : F.Nonempty) (hQ : ∀ τ, 0 ≤ Q τ) (hs : 0 ≤ s) :
    ∃ Y ∈ F, pot Q s univ Y ≤
      ((1.01 : ℝ) ^ 18 * (1 + s * (meanZ / d))) ^ Fintype.card ι * ∑ τ, Q τ := by
  have hd := h.d_pos
  obtain ⟨X₀, hX₀, hmin⟩ := exists_min_image F (pot Q s univ) hF
  refine ⟨X₀, hX₀, ?_⟩
  have hB : 0 < (1.01 : ℝ) ^ 18 * (1 + s * (meanZ / d)) := by unfold meanZ; positivity
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with hn | hn
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.1 hn
    simp [pot, agr]
  rcases (sum_nonneg fun τ (_ : τ ∈ univ) ↦ hQ τ).eq_or_lt with hq | hq
  · have h0 : ∀ τ, Q τ = 0 := fun τ ↦
      (sum_eq_zero_iff_of_nonneg fun τ _ ↦ hQ τ).1 hq.symm τ (mem_univ τ)
    simp [pot, h0]
  obtain ⟨N, hN1, hN⟩ := large d h.pos
  refine MoreTransversals.le_of_pow_le (c := 2) (pot_nonneg hQ hs) (by positivity) (N + 1)
    fun t ht ↦ ?_
  have e : Fintype.card (Fin t × ι) = Fintype.card ι * t := by
    rw [Fintype.card_prod, Fintype.card_fin, mul_comm]
  have hc : N ≤ Fintype.card (Fin t × ι) := by rw [e]; nlinarith
  obtain ⟨Y, hY, h1⟩ := start_large (Q := fun τ : Fin t × ι → κ ↦ ∏ k, Q fun i ↦ τ (k, i))
    (h.power t) (by rw [← card_pos, card_power]; exact pow_pos hF.card_pos t)
    (fun τ ↦ prod_nonneg fun k _ ↦ hQ _) hs (hN1.trans hc) (hN _ hc)
  have h2 : pot Q s univ X₀ ^ t ≤ ∏ k, pot Q s univ fun i ↦ Y (k, i) := by
    have := prod_le_prod₀ (s := (univ : Finset (Fin t))) (f := fun _ ↦ pot Q s univ X₀)
      (g := fun k ↦ pot Q s univ fun i ↦ Y (k, i)) (fun _ _ ↦ pot_nonneg hQ hs)
      fun k _ ↦ hmin _ (mem_power.1 hY k)
    simpa using this
  rw [pot_power, sum_power, e] at h1
  refine h2.trans (h1.trans (le_of_eq ?_))
  generalize (1.01 : ℝ) ^ 18 = e₁
  rw [mul_pow _ (∑ τ, Q τ), ← pow_mul, mul_pow e₁]
  ring

end

end Helpers
