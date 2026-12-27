module

public import MoreTransversals.TiltPair
public import MoreTransversals.TiltDescent

@[expose] public section

/-!
# The bound with two helpers

The deficits of all labels are charged to their blockers. This gives a lower bound for the mean of
the potentials without one row, with a parameter `q`. Three choices of `q` cover all `s`.
-/

namespace Potential

open Finset Function
open ConstantTen (bl mem_bl bl_eq_empty deg Closed)

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {Q : (ι → κ) → ℝ} {X : ι → κ} {G : SimpleGraph (ι × κ)} [DecidableRel G.Adj] {d : ℕ}
  {F : Finset (ι → κ)}

omit [DecidableEq κ] in
/-- Each old label blocks labels of mass at most one. -/
theorem sum_blockers_le (h : Closed G d F) {c : ι → ℝ} (hc : ∀ j, 0 ≤ c j) :
    ∑ u, ∑ j ∈ bl G X u, c j ≤ d * ∑ j, c j := by
  have e (u : ι × κ) : ∑ j ∈ bl G X u, c j = ∑ j, if j ∈ bl G X u then c j else 0 := by
    rw [sum_ite_mem, univ_inter]
  simp only [e]
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun j _ ↦ ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have : (#{u | j ∈ bl G X u} : ℝ) ≤ d := by exact_mod_cast h.blocked_le X j
  exact mul_le_mul_of_nonneg_right this (hc j)

theorem normal_bound (h : Closed G d F) (hX : X ∈ F) (hQ : ∀ τ, 0 ≤ Q τ) {t : ℝ} (ht : 0 < t)
    (hv : pot Q (d * t) univ X = 1) (hmin : ∀ Y ∈ F, 1 ≤ pot Q (d * t) univ Y)
    {q A c β f₀ : ℝ} (hA : A = 1 / (1 + t)) (hc0 : 0 < c) (hβ : β = (1 + q) * (2 + t) / 2)
    (hq0 : 0 ≤ q) (hqc : q ≤ c) (hc2 : c ≤ 1 / 2) (hcA : c ≤ A) (hf₀ : 0 ≤ f₀) (hf₁ : f₀ ≤ 1)
    (s1 : q * (2 - f₀) ≤ β * A * (1 - f₀)) (s2 : q * (f₀ + t) ≤ β * c * f₀) :
    Fintype.card ι * (1 + β * A) ≤
      (2 + t + β) * ∑ i, pot Q (d * t) (univ.erase i) X := by
  have hd := h.d_pos
  have hs : 0 ≤ d * t := by positivity
  have hA0 : 0 < A := by rw [hA]; positivity
  have hA1 : A * (1 + t) = 1 := by rw [hA]; field_simp
  have hβ0 : 0 < β := by rw [hβ]; positivity
  have hl0 : 0 < β * A := by positivity
  have hq2 : q ≤ 1 / 2 := hqc.trans hc2
  set l := β * A with hl
  -- the two ways to write `l`
  have hlA : A * (1 + q) ≤ l := by
    have : 1 + q ≤ β := by rw [hβ]; nlinarith
    rw [hl, mul_comm β]
    gcongr
  let f : ι → ℝ := fun i ↦ fm G d X i
  let x : ι → ℝ := fun i ↦ ex G d X i
  let g : ι → ℝ := fun i ↦ hm G d X i
  let r : ι → ℝ := fun i ↦ pot Q (d * t) (univ.erase i) X
  let b : ι → ℝ := fun i ↦ A * max (f i - 1 + c * g i) 0
  have f0 (i) : 0 ≤ f i := fm_nonneg h i
  have f2 (i) : f i ≤ 2 := fm_le h i
  have x0 (i) : 0 ≤ x i := ex_nonneg i
  have x1 (i) : x i ≤ 1 := ex_le h i
  have g0 (i) : 0 ≤ g i := hm_nonneg h i
  have g2 (i) : g i ≤ 2 - f i := hm_le h i
  have bx (i) : A * x i ≤ b i := by
    refine mul_le_mul_of_nonneg_left (max_le_max ?_ le_rfl) hA0.le
    have := mul_nonneg hc0.le (g0 i)
    linarith
  have b2 (i) : b i ≤ A * ((1 + x i) / 2) := by
    refine mul_le_mul_of_nonneg_left (max_le ?_ (by linarith [x0 i])) hA0.le
    have h1 : c * g i ≤ 1 / 2 * (2 - f i) :=
      (mul_le_mul_of_nonneg_left (g2 i) hc0.le).trans
        (mul_le_mul_of_nonneg_right hc2 (by linarith [f2 i]))
    have h2 : f i - 1 ≤ x i := le_max_left _ _
    linarith
  have bA (i) : b i ≤ A := (b2 i).trans (by nlinarith [x1 i])
  -- the charge for one blocker, with `l` added
  let C : ι → ℝ := fun j ↦ 1 - b j - A * q * x j + l
  have C1 (j) : 1 ≤ C j := by
    have h1 : A * q * x j ≤ A * q := mul_le_of_le_one_right (by positivity) (x1 j)
    simp only [C]
    linarith [bA j]
  have W0 (u : ι × κ) : 0 ≤ pot Q (d * t) univ (update X u.1 u.2) := pot_nonneg hQ hs
  have single {u : ι × κ} {j : ι} (hj : bl G X u = {j}) :
      b j ≤ pot Q (d * t) univ (update X u.1 u.2) := by
    have := single_pair h hX hQ ht hmin hj hc0.le hc2 (hA ▸ hcA)
    rw [← hA] at this
    exact this
  have one (u : ι × κ) : 1 - pot Q (d * t) univ (update X u.1 u.2) - A * q * cr G d X u ≤
      ∑ j ∈ bl G X u, C j - l + if bl G X u = ∅ then l else 0 := by
    rcases Nat.lt_or_ge #(bl G X u) 3 with hb | hb
    · interval_cases hcard : #(bl G X u)
      · have h0 := card_eq_zero.1 hcard
        have h1 := hmin _ (h.move X hX u h0)
        have h2 : cr G d X u = 0 := by simp [cr, h0]
        rw [h0, h2, if_pos rfl, sum_empty]
        linarith
      · obtain ⟨j, hj⟩ := card_eq_one.1 hcard
        rw [cr_single hj, hj, if_neg (singleton_ne_empty j), sum_singleton]
        have := single hj
        simp only [C, x]
        linarith
      · obtain ⟨j, k, hjk, hu⟩ := card_eq_two.1 hcard
        have h2 : cr G d X u = 0 := by simp [cr, hcard]
        have hne : bl G X u ≠ ∅ := by simp [hu]
        have h3 := two_scalar (S := x j + x k) ht hA hq0 hq2 (by linarith [x1 j, x1 k]) (W0 u)
          fun hS ↦ fork_pair h hX hQ ht hmin hjk hu hS
        rw [← hβ, ← hl] at h3
        rw [h2, if_neg hne, hu, sum_pair hjk]
        simp only [C]
        linarith [b2 j, b2 k]
    · have hne : bl G X u ≠ ∅ := by rintro e; simp [e] at hb
      have hne1 : #(bl G X u) ≠ 1 := by omega
      have h2 : cr G d X u = 0 := by simp [cr, hne1]
      have hb' : (3 : ℝ) ≤ #(bl G X u) := by exact_mod_cast hb
      have C2 (j) : 1 - A * (1 + q) + l ≤ C j := by
        have h1 : A * q * x j ≤ A * q := mul_le_of_le_one_right (by positivity) (x1 j)
        simp only [C]
        linarith [bA j]
      have h3 : #(bl G X u) * (1 - A * (1 + q) + l) ≤ ∑ j ∈ bl G X u, C j := by
        rw [← nsmul_eq_mul, ← sum_const]
        exact sum_le_sum fun j _ ↦ C2 j
      have h4 : 3 * (1 - A * (1 + q) + l) ≤ #(bl G X u) * (1 - A * (1 + q) + l) :=
        mul_le_mul_of_nonneg_right hb' (by linarith)
      have h5 : A * (1 + q) ≤ 3 / 2 := by
        have : A ≤ 1 := by nlinarith
        nlinarith
      rw [h2, if_neg hne]
      linarith [W0 u]
  -- the sum over all labels
  have two := sum_le_sum fun u (_ : u ∈ univ) ↦ one u
  have t1 := sum_blockers_le (X := X) h fun j ↦ zero_le_one.trans (C1 j)
  have t2 : ∑ u : ι × κ, (if bl G X u = ∅ then l else 0) = d * (l * ∑ i, f i) := by
    rw [Fintype.sum_prod_type, mul_sum, mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    change (free G X i : ℝ) * l = d * (l * (free G X i / d))
    field_simp
  have t3 : ∑ u : ι × κ, (1 - pot Q (d * t) univ (update X u.1 u.2)) =
      d * ∑ i, (2 - (2 + t) * r i) := by
    rw [Fintype.sum_prod_type, mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [sum_sub_distrib, sum_pot_update_univ, sum_const, card_univ, nsmul_eq_mul, h.size]
    push_cast
    ring
  have t4 : ∑ u : ι × κ, A * q * cr G d X u = d * (A * q * ∑ i, g i) := by
    rw [← mul_sum, Fintype.sum_prod_type, mul_sum, mul_sum, mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    change A * q * _ = d * (A * q * ((∑ a, cr G d X (i, a)) / d))
    field_simp
  have t5 : ∑ _u : ι × κ, l = d * (2 * l * Fintype.card ι) := by
    rw [sum_const, card_univ, Fintype.card_prod, h.size, nsmul_eq_mul]
    push_cast
    ring
  rw [sum_sub_distrib, sum_add_distrib, t3, t4, t2,
    sum_sub_distrib (fun u ↦ ∑ j ∈ bl G X u, C j), t5] at two
  have three : ∑ i, (2 - (2 + t) * r i) - A * q * ∑ i, g i ≤
      ∑ j, C j - 2 * l * Fintype.card ι + l * ∑ i, f i := by
    refine le_of_mul_le_mul_left ?_ hd
    linarith
  -- one row
  have row (i : ι) : l ≤ b i + β * r i + A * q * x i - A * q * g i - l * (f i - 1) := by
    refine row_scalar ht hA hc0 hβ hq0 hqc hc2 hcA hf₀ hf₁ s1 s2 (f0 i) (f2 i) (g0 i) ?_ ?_
    · have h1 := row_le h hX hQ hs (by rw [hv]; exact hmin) i
      rw [hv, mul_one] at h1
      have e : (free G X i : ℝ) = d * f i := by
        change _ = d * ((free G X i : ℝ) / d)
        field_simp
      rw [e] at h1
      refine le_of_mul_le_mul_left ?_ hd
      linarith
    · have h1 (a : κ) : (if bl G X (i, a) = ∅ then (1 : ℝ) else 0) + A * cr G d X (i, a) ≤
          pot Q (d * t) univ (update X i a) := by
        by_cases h0 : bl G X (i, a) = ∅
        · have h2 : cr G d X (i, a) = 0 := by simp [cr, h0]
          rw [if_pos h0, h2, mul_zero, add_zero]
          exact hmin _ (h.move X hX (i, a) h0)
        · rw [if_neg h0, zero_add]
          by_cases h2 : #(bl G X (i, a)) = 1
          · obtain ⟨k, hk⟩ := card_eq_one.1 h2
            rw [cr_single hk]
            exact (bx k).trans (single hk)
          · rw [cr, if_neg h2, mul_zero]
            exact W0 (i, a)
      have h2 := sum_le_sum fun a (_ : a ∈ univ) ↦ h1 a
      rw [sum_add_distrib, sum_boole, ← mul_sum, sum_pot_update_univ, h.size] at h2
      have e1 : (#{a | bl G X (i, a) = ∅} : ℝ) = d * f i := by
        change (free G X i : ℝ) = d * ((free G X i : ℝ) / d)
        field_simp
      have e2 : ∑ a, cr G d X (i, a) = d * g i := by
        change _ = d * ((∑ a, cr G d X (i, a)) / d)
        field_simp
      rw [e1, e2] at h2
      push_cast at h2
      refine le_of_mul_le_mul_left ?_ hd
      linarith
  have four := sum_le_sum fun i (_ : i ∈ univ) ↦ row i
  simp only [C, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ,
    nsmul_eq_mul, mul_one] at three four
  linarith

/-- The bound for every nonnegative weight `Q`. -/
theorem pair_bound (h : Closed G d F) (hX : X ∈ F) (hQ : ∀ τ, 0 ≤ Q τ) {t : ℝ} (ht : 0 < t)
    (hmin : ∀ Y ∈ F, pot Q (d * t) univ X ≤ pot Q (d * t) univ Y)
    {q A c β f₀ : ℝ} (hA : A = 1 / (1 + t)) (hc0 : 0 < c) (hβ : β = (1 + q) * (2 + t) / 2)
    (hq0 : 0 ≤ q) (hqc : q ≤ c) (hc2 : c ≤ 1 / 2) (hcA : c ≤ A) (hf₀ : 0 ≤ f₀) (hf₁ : f₀ ≤ 1)
    (s1 : q * (2 - f₀) ≤ β * A * (1 - f₀)) (s2 : q * (f₀ + t) ≤ β * c * f₀) :
    Fintype.card ι * (1 + β * A) * pot Q (d * t) univ X ≤
      (2 + t + β) * ∑ i, pot Q (d * t) (univ.erase i) X := by
  have hd := h.d_pos
  have hs : 0 ≤ d * t := by positivity
  have hβ0 : 0 < β := by rw [hβ]; positivity
  rcases (pot_nonneg (X := X) (S := univ) hQ hs).eq_or_lt with hv | hv
  · rw [← hv, mul_zero]
    exact mul_nonneg (by positivity) (sum_nonneg fun i _ ↦ pot_nonneg hQ hs)
  · set v := pot Q (d * t) univ X
    have e (S : Finset ι) (Y : ι → κ) : pot (fun τ ↦ Q τ / v) (d * t) S Y =
        pot Q (d * t) S Y / v := by
      simp only [pot, sum_div]
      exact sum_congr rfl fun _ _ ↦ by ring
    have h1 := normal_bound (Q := fun τ ↦ Q τ / v) h hX (fun τ ↦ div_nonneg (hQ τ) hv.le) ht
      (by rw [e]; exact div_self hv.ne')
      (fun Y hY ↦ by rw [e, one_le_div hv]; exact hmin Y hY)
      hA hc0 hβ hq0 hqc hc2 hcA hf₀ hf₁ s1 s2
    simp only [e] at h1
    rw [← sum_div, mul_div_assoc', le_div_iff₀ hv] at h1
    exact h1

section ranges

variable (h : Closed G d F) (hX : X ∈ F) (hQ : ∀ τ, 0 ≤ Q τ) {s : ℝ} (hs : 0 < s)
  (hmin : ∀ Y ∈ F, pot Q s univ X ≤ pot Q s univ Y)
include h hX hQ hs hmin

/-- The range `s ≤ 2 d / 7`. -/
theorem bound_low (hs' : 7 * s ≤ 2 * d) :
    Fintype.card ι * (d * (10 * d + 7 * s)) * pot Q s univ X ≤
      7 * (2 * d + s) * (d + s) * ∑ i, pot Q s (univ.erase i) X := by
  have hd := h.d_pos
  obtain ⟨t, rfl⟩ : ∃ t, s = d * t := ⟨s / d, by field_simp⟩
  have ht : 0 < t := pos_of_mul_pos_right hs hd.le
  have ht' : 7 * t ≤ 2 := by
    refine le_of_mul_le_mul_left ?_ hd
    linarith
  have key := pair_bound h hX hQ ht hmin (q := 1 / 2) (A := 1 / (1 + t)) (c := 1 / 2)
    (β := (1 + 1 / 2) * (2 + t) / 2) (f₀ := 2 / 5) rfl (by norm_num) rfl (by norm_num) le_rfl
    le_rfl ((div_le_div_iff₀ (by norm_num) (by linarith)).2 (by linarith)) (by norm_num)
    (by norm_num)
    (by
      rw [show (1 + 1 / 2) * (2 + t) / 2 * (1 / (1 + t)) * (1 - 2 / 5) =
        9 / 20 * (2 + t) / (1 + t) by field_simp; ring, le_div_iff₀ (by linarith)]
      linarith)
    (by linarith)
  have e1 : (1 + (1 + 1 / 2) * (2 + t) / 2 * (1 / (1 + t))) * (4 * (1 + t)) = 10 + 7 * t := by
    field_simp
    ring
  have h1 := mul_le_mul_of_nonneg_left key (by positivity : (0 : ℝ) ≤ d ^ 2 * (4 * (1 + t)))
  calc
    _ = d ^ 2 * (4 * (1 + t)) * (Fintype.card ι *
        (1 + (1 + 1 / 2) * (2 + t) / 2 * (1 / (1 + t))) * pot Q (d * t) univ X) := by
      rw [show (d : ℝ) * (10 * d + 7 * (d * t)) = d ^ 2 * (10 + 7 * t) by ring, ← e1]
      ring
    _ ≤ _ := h1
    _ = _ := by ring

/-- The range `s ≤ d`. -/
theorem bound_mid (hs' : s ≤ d) :
    Fintype.card ι * (d * (7 * d + 5 * s)) * pot Q s univ X ≤
      5 * (2 * d + s) * (d + s) * ∑ i, pot Q s (univ.erase i) X := by
  have hd := h.d_pos
  obtain ⟨t, rfl⟩ : ∃ t, s = d * t := ⟨s / d, by field_simp⟩
  have ht : 0 < t := pos_of_mul_pos_right hs hd.le
  have ht' : t ≤ 1 := by
    refine le_of_mul_le_mul_left ?_ hd
    linarith
  have key := pair_bound h hX hQ ht hmin (q := 1 / 3) (A := 1 / (1 + t)) (c := 1 / 2)
    (β := (1 + 1 / 3) * (2 + t) / 2) (f₀ := 1 / 2) rfl (by norm_num) rfl (by norm_num)
    (by norm_num) le_rfl ((div_le_div_iff₀ (by norm_num) (by linarith)).2 (by linarith))
    (by norm_num) (by norm_num)
    (by
      rw [show (1 + 1 / 3) * (2 + t) / 2 * (1 / (1 + t)) * (1 - 1 / 2) =
        1 / 3 * (2 + t) / (1 + t) by field_simp; ring, le_div_iff₀ (by linarith)]
      linarith)
    (by linarith)
  have e1 : (1 + (1 + 1 / 3) * (2 + t) / 2 * (1 / (1 + t))) * (3 * (1 + t)) = 7 + 5 * t := by
    field_simp
    ring
  have h1 := mul_le_mul_of_nonneg_left key (by positivity : (0 : ℝ) ≤ d ^ 2 * (3 * (1 + t)))
  calc
    _ = d ^ 2 * (3 * (1 + t)) * (Fintype.card ι *
        (1 + (1 + 1 / 3) * (2 + t) / 2 * (1 / (1 + t))) * pot Q (d * t) univ X) := by
      rw [show (d : ℝ) * (7 * d + 5 * (d * t)) = d ^ 2 * (7 + 5 * t) by ring, ← e1]
      ring
    _ ≤ _ := h1
    _ = _ := by ring

/-- The range `d ≤ s`. -/
theorem bound_high (hs' : d ≤ s) :
    Fintype.card ι * (3 * d * (d + s)) * pot Q s univ X ≤
      (2 * d + s) * (2 * d + 3 * s) * ∑ i, pot Q s (univ.erase i) X := by
  have hd := h.d_pos
  obtain ⟨t, rfl⟩ : ∃ t, s = d * t := ⟨s / d, by field_simp⟩
  have ht : 0 < t := pos_of_mul_pos_right hs hd.le
  have ht' : 1 ≤ t := by
    refine le_of_mul_le_mul_left ?_ hd
    linarith
  set β := (1 + 1 / (1 + 2 * t)) * (2 + t) / 2 with hβ
  have eβ : β = (1 + t) * (2 + t) / (1 + 2 * t) := by
    rw [hβ]
    field_simp
    ring
  have key := pair_bound h hX hQ ht hmin (q := 1 / (1 + 2 * t)) (A := 1 / (1 + t))
    (c := 1 / (1 + t)) (β := β) (f₀ := t / (1 + t)) rfl (by positivity) hβ (by positivity)
    (one_div_le_one_div_of_le (by linarith) (by linarith))
    (one_div_le_one_div_of_le (by norm_num) (by linarith)) le_rfl (by positivity)
    ((div_le_one (by linarith)).2 (by linarith))
    (by
      rw [eβ]
      refine le_of_eq ?_
      field_simp
      ring)
    (by
      rw [eβ]
      refine le_of_eq ?_
      field_simp
      ring)
  have e1 : (1 + β * (1 / (1 + t))) * (1 + 2 * t) = 3 * (1 + t) := by
    rw [eβ]
    field_simp
    ring
  have e2 : (2 + t + β) * (1 + 2 * t) = (2 + t) * (2 + 3 * t) := by
    rw [eβ]
    field_simp
    ring
  have h1 := mul_le_mul_of_nonneg_left key (by positivity : (0 : ℝ) ≤ d ^ 2 * (1 + 2 * t))
  calc
    _ = d ^ 2 * (1 + 2 * t) * (Fintype.card ι *
        (1 + β * (1 / (1 + t))) * pot Q (d * t) univ X) := by
      rw [show 3 * (d : ℝ) * (d + d * t) = d ^ 2 * (3 * (1 + t)) by ring, ← e1]
      ring
    _ ≤ _ := h1
    _ = d ^ 2 * ((2 + t + β) * (1 + 2 * t)) * ∑ i, pot Q (d * t) (univ.erase i) X := by ring
    _ = _ := by rw [e2]; ring

end ranges

section steps

variable (h : Closed G d F) (hn : 1 ≤ Fintype.card ι) (hQ : ∀ τ, 0 ≤ Q τ) {a b : ℝ}
  (ha : 0 < a) (hab : a ≤ b) (hX : X ∈ F)
include h hn hQ ha hab hX

/-- One step in the range `s ≤ 2 d / 7`. -/
theorem least_low (hb : 7 * b ≤ 2 * d) :
    ∃ Y ∈ F, pot Q b univ Y ^ 7 *
        (a ^ 2 * (2 * d + a) ^ 2 * (d + a) ^ 3) ^ Fintype.card ι ≤
      pot Q a univ X ^ 7 * (b ^ 2 * (2 * d + b) ^ 2 * (d + b) ^ 3) ^ Fintype.card ι := by
  have hd := h.d_pos
  refine least_ratio (P := fun s ↦ s ^ 2 * (2 * d + s) ^ 2 * (d + s) ^ 3)
    (P' := fun s ↦ s * (2 * d + s) * (d + s) ^ 2 *
      (2 * (2 * d + s) * (d + s) + 2 * s * (d + s) + 3 * s * (2 * d + s))) (by norm_num) hn hQ
    ha hab (fun s hs ↦ ?_) (fun s _ ↦ ?_) (fun s hs X hX hmin ↦ ?_) hX
  · have : 0 < s := ha.trans_le hs.1
    positivity
  · convert (((hasDerivAt_id' s).fun_pow 2).fun_mul
      (((hasDerivAt_id' s).const_add (2 * (d : ℝ))).fun_pow 2)).fun_mul
      (((hasDerivAt_id' s).const_add (d : ℝ)).fun_pow 3) using 1
    norm_num
    ring
  · have hs0 : 0 < s := ha.trans_le hs.1
    have h1 := bound_low h hX hQ hs0 hmin (by linarith [hs.2])
    have h2 := mul_le_mul_of_nonneg_left h1
      (by positivity : 0 ≤ s ^ 2 * (2 * d + s) * (d + s) ^ 2)
    push_cast
    linarith

/-- One step in the range `s ≤ d`. -/
theorem least_mid (hb : b ≤ d) :
    ∃ Y ∈ F, pot Q b univ Y ^ 10 *
        (a ^ 3 * (2 * d + a) ^ 3 * (d + a) ^ 4) ^ Fintype.card ι ≤
      pot Q a univ X ^ 10 * (b ^ 3 * (2 * d + b) ^ 3 * (d + b) ^ 4) ^ Fintype.card ι := by
  have hd := h.d_pos
  refine least_ratio (P := fun s ↦ s ^ 3 * (2 * d + s) ^ 3 * (d + s) ^ 4)
    (P' := fun s ↦ s ^ 2 * (2 * d + s) ^ 2 * (d + s) ^ 3 *
      (3 * (2 * d + s) * (d + s) + 3 * s * (d + s) + 4 * s * (2 * d + s))) (by norm_num) hn hQ
    ha hab (fun s hs ↦ ?_) (fun s _ ↦ ?_) (fun s hs X hX hmin ↦ ?_) hX
  · have : 0 < s := ha.trans_le hs.1
    positivity
  · convert (((hasDerivAt_id' s).fun_pow 3).fun_mul
      (((hasDerivAt_id' s).const_add (2 * (d : ℝ))).fun_pow 3)).fun_mul
      (((hasDerivAt_id' s).const_add (d : ℝ)).fun_pow 4) using 1
    norm_num
    ring
  · have hs0 : 0 < s := ha.trans_le hs.1
    have h1 := bound_mid h hX hQ hs0 hmin (hs.2.trans hb)
    have h2 := mul_le_mul_of_nonneg_left h1
      (by positivity : 0 ≤ 2 * (s ^ 3 * (2 * d + s) ^ 2 * (d + s) ^ 3))
    push_cast
    linarith

/-- One step in the range `d ≤ s`. -/
theorem least_high (ha' : d ≤ a) :
    ∃ Y ∈ F, pot Q b univ Y ^ 8 *
        (a ^ 2 * (2 * d + a) ^ 3 * (2 * d + 3 * a) ^ 3) ^ Fintype.card ι ≤
      pot Q a univ X ^ 8 * (b ^ 2 * (2 * d + b) ^ 3 * (2 * d + 3 * b) ^ 3) ^ Fintype.card ι := by
  have hd := h.d_pos
  refine least_ratio (P := fun s ↦ s ^ 2 * (2 * d + s) ^ 3 * (2 * d + 3 * s) ^ 3)
    (P' := fun s ↦ s * (2 * d + s) ^ 2 * (2 * d + 3 * s) ^ 2 *
      (2 * (2 * d + s) * (2 * d + 3 * s) + 3 * s * (2 * d + 3 * s) + 9 * s * (2 * d + s)))
    (by norm_num) hn hQ ha hab (fun s hs ↦ ?_) (fun s _ ↦ ?_) (fun s hs X hX hmin ↦ ?_) hX
  · have : 0 < s := ha.trans_le hs.1
    positivity
  · convert (((hasDerivAt_id' s).fun_pow 2).fun_mul
      (((hasDerivAt_id' s).const_add (2 * (d : ℝ))).fun_pow 3)).fun_mul
      ((((hasDerivAt_id' s).const_mul 3).const_add (2 * (d : ℝ))).fun_pow 3) using 1
    norm_num
    ring
  · have hs0 : 0 < s := ha.trans_le hs.1
    have h1 := bound_high h hX hQ hs0 hmin (ha'.trans hs.1)
    have h2 := mul_le_mul_of_nonneg_left h1
      (by positivity : 0 ≤ 8 * (s ^ 2 * (2 * d + s) ^ 2 * (2 * d + 3 * s) ^ 2))
    push_cast
    linarith

end steps

end Potential
