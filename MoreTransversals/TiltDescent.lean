module

public import MoreTransversals.Tilt
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

/-!
# From the local bound to a count

If the derivative is not positive at every member of least value, then the least value does not
increase. For the potential this gives an inequality between two values of `s`. Letting the larger
one tend to infinity counts the family.
-/

namespace Potential

open Finset Function Filter Topology
open ConstantTen (Closed)

/-- The least of finitely many differentiable functions does not increase on `[a, b]` if the
derivative of every function that is least at a point is at most `0` there. -/
theorem least_antitone {α : Type*} {A : Finset α} {f f' : α → ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ x ∈ A, ∀ s ∈ Set.Icc a b, HasDerivAt (f x) (f' x s) s)
    (hmin : ∀ s ∈ Set.Icc a b, ∀ x ∈ A, (∀ y ∈ A, f x s ≤ f y s) → f' x s ≤ 0)
    {x : α} (hx : x ∈ A) : ∃ y ∈ A, f y b ≤ f x a := by
  have hA : A.Nonempty := ⟨x, hx⟩
  let m : ℝ → ℝ := fun s ↦ A.inf' hA fun y ↦ f y s
  have hm : ContinuousOn m (Set.Icc a b) :=
    ContinuousOn.finset_inf'_apply hA fun y hy s hs ↦ (hd y hy s hs).continuousAt.continuousWithinAt
  have key := image_le_of_liminf_slope_right_le_deriv_boundary hm (B := fun _ ↦ m a)
    (B' := fun _ ↦ 0) le_rfl continuousOn_const (fun s _ ↦ hasDerivWithinAt_const _ _ _)
    (fun s hs r hr ↦ by
      have hs' : s ∈ Set.Icc a b := Set.Ico_subset_Icc_self hs
      obtain ⟨y, hy, hys⟩ := exists_mem_eq_inf' hA fun y ↦ f y s
      have h0 : f' y s ≤ 0 := hmin s hs' y hy fun z hz ↦ by
        rw [← hys]
        exact inf'_le (fun y ↦ f y s) hz
      have h1 := (hasDerivWithinAt_iff_tendsto_slope' (s := Set.Ioi s) (by simp)).1
        (hd y hy s hs').hasDerivWithinAt
      have h2 := h1.eventually (gt_mem_nhds (h0.trans_lt hr))
      refine ((h2.and self_mem_nhdsWithin).mono fun z hz ↦ ?_).frequently
      refine lt_of_le_of_lt ?_ hz.1
      have hz' : 0 < z - s := sub_pos.2 hz.2
      rw [slope_def_field, slope_def_field]
      refine div_le_div_of_nonneg_right ?_ hz'.le
      have h3 : m z ≤ f y z := inf'_le (fun y ↦ f y z) hy
      have h4 : m s = f y s := hys
      linarith)
    (Set.right_mem_Icc.2 hab)
  obtain ⟨y, hy, hyb⟩ := exists_mem_eq_inf' hA fun y ↦ f y b
  refine ⟨y, hy, ?_⟩
  rw [← hyb]
  exact key.trans (inf'_le (fun y ↦ f y a) hx)

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {Q : (ι → κ) → ℝ} {F : Finset (ι → κ)} {X : ι → κ}

/-- The derivative of the potential in `s`. -/
def slope' (Q : (ι → κ) → ℝ) (X : ι → κ) (s : ℝ) : ℝ :=
  ∑ τ, Q τ * ∑ i, agr s (univ.erase i) X τ * if X i = τ i then 1 else 0

theorem hasDerivAt_pot (s : ℝ) :
    HasDerivAt (fun s ↦ pot Q s univ X) (slope' Q X s) s := by
  unfold pot slope' agr
  refine HasDerivAt.fun_sum fun τ _ ↦ HasDerivAt.const_mul _ ?_
  have := HasDerivAt.fun_finsetProd (u := univ) (x := s)
    (f := fun i s ↦ if X i = τ i then 1 + s else 1)
    (f' := fun i ↦ if X i = τ i then 1 else 0) fun i _ ↦ by
      split_ifs
      · simpa using (hasDerivAt_id s).const_add 1
      · exact hasDerivAt_const s 1
  simpa only [smul_eq_mul] using this

theorem mul_slope' (s : ℝ) : s * slope' Q X s =
    Fintype.card ι * pot Q s univ X - ∑ i, pot Q s (univ.erase i) X := by
  have e : (Fintype.card ι : ℝ) * pot Q s univ X = ∑ _i : ι, pot Q s univ X := by simp
  rw [e, ← sum_sub_distrib]
  simp only [slope', pot, ← sum_sub_distrib, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun τ _ ↦ ?_
  rw [agr_univ i]
  split_ifs <;> ring

/-- If `k V' P ≤ n V P'` at every member of least potential, then the least value of
`V ^ k / P ^ n` does not increase. -/
theorem least_ratio {k : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ Fintype.card ι) (hQ : ∀ τ, 0 ≤ Q τ)
    {P P' : ℝ → ℝ} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hP : ∀ s ∈ Set.Icc a b, 0 < P s) (hP' : ∀ s ∈ Set.Icc a b, HasDerivAt P (P' s) s)
    (H : ∀ s ∈ Set.Icc a b, ∀ X ∈ F, (∀ Y ∈ F, pot Q s univ X ≤ pot Q s univ Y) →
      k * (Fintype.card ι * pot Q s univ X - ∑ i, pot Q s (univ.erase i) X) * P s ≤
        Fintype.card ι * pot Q s univ X * (s * P' s))
    (hX : X ∈ F) : ∃ Y ∈ F, pot Q b univ Y ^ k * P a ^ Fintype.card ι ≤
      pot Q a univ X ^ k * P b ^ Fintype.card ι := by
  set n := Fintype.card ι
  obtain ⟨Y, hY, h1⟩ := least_antitone (A := F) (a := a) (b := b)
    (f := fun X s ↦ pot Q s univ X ^ k / P s ^ n)
    (f' := fun X s ↦ ((k * pot Q s univ X ^ (k - 1) * slope' Q X s) * P s ^ n -
      pot Q s univ X ^ k * (n * P s ^ (n - 1) * P' s)) / (P s ^ n) ^ 2) hab
    (fun X _ s hs ↦ ((hasDerivAt_pot s).fun_pow k).fun_div ((hP' s hs).fun_pow n)
      (pow_pos (hP s hs) n).ne')
    (fun s hs X hX hmin ↦ by
      have hs0 : 0 < s := ha.trans_le hs.1
      have p := hP s hs
      have hv (Y : ι → κ) : 0 ≤ pot Q s univ Y := pot_nonneg hQ hs0.le
      have h1 := H s hs X hX fun Y hY ↦ by
        have := (div_le_div_iff_of_pos_right (pow_pos p n)).1 (hmin Y hY)
        exact (pow_le_pow_iff_left₀ (hv X) (hv Y) (by omega)).1 this
      rw [← mul_slope'] at h1
      have h2 : k * slope' Q X s * P s ≤ n * pot Q s univ X * P' s := by
        refine le_of_mul_le_mul_left ?_ hs0
        linarith
      refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
      have e1 : pot Q s univ X ^ k = pot Q s univ X ^ (k - 1) * pot Q s univ X := by
        rw [← pow_succ]; congr 1; omega
      have e2 : P s ^ n = P s ^ (n - 1) * P s := by
        rw [← pow_succ]; congr 1; omega
      have h3 := mul_le_mul_of_nonneg_left h2
        (mul_nonneg (pow_nonneg (hv X) (k - 1)) (pow_nonneg p.le (n - 1)))
      rw [e1, e2]
      linarith) hX
  refine ⟨Y, hY, ?_⟩
  have pa := pow_pos (hP a (Set.left_mem_Icc.2 hab)) n
  have pb := pow_pos (hP b (Set.right_mem_Icc.2 hab)) n
  exact (div_le_div_iff₀ pb pa).1 h1

variable {G : SimpleGraph (ι × κ)} [DecidableRel G.Adj] {d : ℕ}

/-- For every weight `Q`, the least value of `V ^ 3 / (s (d + s) (2 d + s)) ^ n` over a closed
family does not increase in `s`. -/
theorem least_three (h : Closed G d F) (hn : 1 ≤ Fintype.card ι) (hQ : ∀ τ, 0 ≤ Q τ)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hX : X ∈ F) :
    ∃ Y ∈ F, pot Q b univ Y ^ 3 * (a * (d + a) * (2 * d + a)) ^ Fintype.card ι ≤
      pot Q a univ X ^ 3 * (b * (d + b) * (2 * d + b)) ^ Fintype.card ι := by
  have hd := h.d_pos
  refine least_ratio (P := fun s ↦ s * (d + s) * (2 * d + s))
    (P' := fun s ↦ (1 * (d + s) + s * 1) * (2 * d + s) + s * (d + s) * 1) (by norm_num) hn hQ
    ha hab (fun s hs ↦ ?_) (fun s _ ↦ ?_) (fun s hs X hX hmin ↦ ?_) hX
  · have : 0 < s := ha.trans_le hs.1
    positivity
  · exact ((hasDerivAt_id' s).mul ((hasDerivAt_id' s).const_add _)).mul
      ((hasDerivAt_id' s).const_add _)
  · have hs : 0 < s := ha.trans_le hs.1
    have h1 := mul_le_mul_of_nonneg_left (local_bound h hX hQ hs.le hmin hs) hs.le
    push_cast
    linarith

/-- An explicit count for every closed family: `|F| ^ 3` is at least
`((2 d + 1) (4 d + 1) / 27) ^ n`. -/
theorem count_three (h : Closed G d F) (hF : F.Nonempty) :
    ((2 * d + 1) * (4 * d + 1)) ^ Fintype.card ι ≤ 27 ^ Fintype.card ι * #F ^ 3 := by
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with hn | hn
  · simp [hn, hF.card_pos, Nat.one_le_iff_ne_zero, hF.ne_empty]
  obtain ⟨X, hX⟩ := hF
  set n := Fintype.card ι
  have hd := h.d_pos
  let Q : (ι → κ) → ℝ := fun τ ↦ if τ ∈ F then 1 else 0
  have hQ (τ) : 0 ≤ Q τ := by simp only [Q]; split_ifs <;> norm_num
  have up (s : ℝ) (hs : 0 ≤ s) (Y : ι → κ) : pot Q s univ Y ≤ #F * (1 + s) ^ n := by
    have h1 (τ : ι → κ) : agr s univ Y τ ≤ (1 + s) ^ n := by
      calc
        _ ≤ ∏ _i : ι, (1 + s) := by
          unfold agr
          gcongr with i
          split_ifs <;> linarith
        _ = _ := by simp [n]
    calc
      _ ≤ ∑ τ, Q τ * (1 + s) ^ n := sum_le_sum fun τ _ ↦ mul_le_mul_of_nonneg_left (h1 τ) (hQ τ)
      _ = _ := by rw [← sum_mul]; simp [Q]
  have low (s : ℝ) (hs : 0 ≤ s) (Y : ι → κ) (hY : Y ∈ F) : s ^ n ≤ pot Q s univ Y := by
    have h1 : Q Y * agr s univ Y Y ≤ pot Q s univ Y :=
      single_le_sum (f := fun τ ↦ Q τ * agr s univ Y τ)
        (fun τ _ ↦ mul_nonneg (hQ τ) (agr_nonneg hs)) (mem_univ Y)
    have h2 : Q Y * agr s univ Y Y = (1 + s) ^ n := by simp [Q, hY, agr, n]
    rw [h2] at h1
    exact (pow_le_pow_left₀ hs (by linarith) n).trans h1
  -- the inequality between `1 / 2` and `b`
  set p : ℝ := 1 / 2 * (d + 1 / 2) * (2 * d + 1 / 2)
  set c : ℝ := (#F * (1 + 1 / 2) ^ n) ^ 3
  have step (b : ℝ) (hb : 1 / 2 ≤ b) : p ^ n ≤ c * ((d / b + 1) * (2 * d / b + 1)) ^ n := by
    have hb0 : 0 < b := by linarith
    obtain ⟨Y, hY, h1⟩ := least_three h hn hQ (by norm_num : (0 : ℝ) < 1 / 2) hb hX
    have h2 : (b ^ n) ^ 3 * p ^ n ≤ c * (b * (d + b) * (2 * d + b)) ^ n := by
      calc
        _ ≤ pot Q b univ Y ^ 3 * p ^ n := by
          gcongr
          exact low b hb0.le Y hY
        _ ≤ _ := h1
        _ ≤ _ := by
          have := up (1 / 2) (by norm_num) X
          have h0 : 0 ≤ pot Q (1 / 2) univ X := pot_nonneg hQ (by norm_num)
          have := pow_le_pow_left₀ h0 this 3
          exact mul_le_mul_of_nonneg_right this (by positivity)
    have e : (b * (d + b) * (2 * d + b)) ^ n =
        (b ^ n) ^ 3 * ((d / b + 1) * (2 * d / b + 1)) ^ n := by
      rw [← pow_mul, mul_comm n 3, pow_mul, ← mul_pow]
      congr 1
      field_simp
    rw [e] at h2
    refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < (b ^ n) ^ 3)
    linarith
  have lim : Tendsto (fun b : ℝ ↦ c * ((d / b + 1) * (2 * d / b + 1)) ^ n) atTop (𝓝 c) := by
    have t (x : ℝ) : Tendsto (fun b : ℝ ↦ x / b + 1) atTop (𝓝 1) := by
      simpa using (tendsto_id.const_div_atTop x).add_const 1
    simpa using (((t d).mul (t (2 * d))).pow n).const_mul c
  have fin : p ^ n ≤ c := ge_of_tendsto lim (eventually_atTop.2 ⟨1 / 2, step⟩)
  have e1 : ((2 * d + 1 : ℝ) * (4 * d + 1)) ^ n = 8 ^ n * p ^ n := by
    rw [← mul_pow]; congr 1; simp only [p]; ring
  have e2 : (27 : ℝ) ^ n * #F ^ 3 = 8 ^ n * c := by
    simp only [c]
    rw [mul_pow, ← pow_mul, mul_comm n 3, pow_mul, ← mul_assoc, mul_comm (8 ^ n : ℝ), mul_assoc,
      ← mul_pow, mul_comm]
    norm_num
  have : ((2 * d + 1 : ℝ) * (4 * d + 1)) ^ n ≤ 27 ^ n * #F ^ 3 := by
    rw [e1, e2]
    gcongr
  exact_mod_cast this

end Potential
