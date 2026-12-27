import Activity.Coeff
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic

/-!
# Descent of normalized coefficients with a cap on the number of coordinates

For nonnegative `u` with sum at most one on `n` coordinates and subset weights losing at least a
factor `L` with every insertion,
`n (j+1) c_{j+1} ≤ (n-j) L c_j`. It is the coefficient bound for a finite cap. The coupling
there is replaced by an induction on the coordinates.
-/

open Finset NTCoeff
namespace Neutral

variable {ι : Type*} [DecidableEq ι]

/-- Elementary symmetric sums. -/
noncomputable def esum (s : Finset ι) (u : ι → ℝ) (j : ℕ) : ℝ := coeff s u (fun _ => 1) j

theorem coeff_zero (s : Finset ι) (u : ι → ℝ) (W : Finset ι → ℝ) : coeff s u W 0 = W ∅ := by
  simp [coeff]

theorem coeff_empty_succ (u : ι → ℝ) (W : Finset ι → ℝ) (j : ℕ) : coeff ∅ u W (j+1) = 0 := by
  rw [coeff, powersetCard_eq_empty.mpr (by simp), sum_empty]

theorem coeff_insert {s : Finset ι} {i : ι} (hi : i ∉ s) (u : ι → ℝ) (W : Finset ι → ℝ) (j : ℕ) :
    coeff (insert i s) u W (j+1) =
      coeff s u W (j+1) + u i * coeff s u (fun A => W (insert i A)) j := by
  have hd : Disjoint (powersetCard (j+1) s) ((powersetCard j s).image (insert i)) := by
    rw [disjoint_left]
    intro A hA hA'
    obtain ⟨B, -, rfl⟩ := mem_image.mp hA'
    exact hi ((mem_powersetCard.mp hA).1 (mem_insert_self i B))
  rw [coeff, powersetCard_succ_insert hi, sum_union hd, sum_image]
  · rw [coeff, coeff, mul_sum]
    congr 1
    refine sum_congr rfl fun A hA => ?_
    rw [prod_insert fun h => hi ((mem_powersetCard.mp hA).1 h), mul_assoc]
  · intro A hA B hB h
    have h' := congrArg (fun C => C.erase i) h
    simpa [erase_insert fun h => hi ((mem_powersetCard.mp hA).1 h),
      erase_insert fun h => hi ((mem_powersetCard.mp hB).1 h)] using h'

theorem coeff_mono {s : Finset ι} {u : ι → ℝ} (hu : ∀ i ∈ s, 0 ≤ u i) {W W' : Finset ι → ℝ}
    (h : ∀ A ⊆ s, W A ≤ W' A) (j : ℕ) : coeff s u W j ≤ coeff s u W' j :=
  sum_le_sum fun A hA => mul_le_mul_of_nonneg_left (h A (mem_powersetCard.mp hA).1)
    (prod_nonneg fun i hi => hu i ((mem_powersetCard.mp hA).1 hi))

theorem esum_pos {s : Finset ι} {u : ι → ℝ} (hu : ∀ i ∈ s, 0 < u i) {j : ℕ} (hj : j ≤ #s) :
    0 < esum s u j := by
  refine sum_pos (fun A hA => mul_pos (prod_pos fun i hi => hu i ((mem_powersetCard.mp hA).1 hi))
    one_pos) ?_
  exact powersetCard_nonempty.mpr hj

/-- Averages of a decreasing weight decrease with the size of the sample. -/
theorem average_descent {s : Finset ι} {u : ι → ℝ} (hu : ∀ i ∈ s, 0 < u i) :
    (∀ j, esum s u (j+2) * esum s u j ≤ esum s u (j+1) ^ 2) ∧
    ∀ W : Finset ι → ℝ, (∀ A ⊆ s, 0 ≤ W A) →
      (∀ A ⊆ s, ∀ i ∈ s, i ∉ A → W (insert i A) ≤ W A) →
      ∀ j, coeff s u W (j+1) * esum s u j ≤ esum s u (j+1) * coeff s u W j := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun j => ?_, fun W _ _ j => ?_⟩
    · rw [esum, coeff_empty_succ, zero_mul]; positivity
    · simp [esum, coeff_empty_succ]
  | insert i s hi ih =>
    have hus : ∀ k ∈ s, 0 < u k := fun k hk => hu k (mem_insert_of_mem hk)
    have hb : 0 < u i := hu i (mem_insert_self i s)
    obtain ⟨lc, av⟩ := ih hus
    have e0 (j : ℕ) : 0 ≤ esum s u j := coeff_nonneg (fun k hk => (hus k hk).le)
      (fun _ _ => zero_le_one) j
    have es (j : ℕ) : esum (insert i s) u (j+1) = esum s u (j+1) + u i * esum s u j :=
      coeff_insert hi u _ j
    have ez (t : Finset ι) : esum t u 0 = 1 := coeff_zero t u _
    have vanish (j : ℕ) (h : esum s u j = 0) : esum s u (j+1) = 0 := by
      have : #s < j := by
        by_contra hj
        exact (esum_pos hus (not_lt.mp hj)).ne' h
      rw [esum, coeff, powersetCard_eq_empty.mpr (by omega), sum_empty]
    -- three-step log-concavity
    have lc3 (j : ℕ) : esum s u (j+3) * esum s u j ≤ esum s u (j+2) * esum s u (j+1) := by
      rcases (e0 (j+1)).eq_or_lt with h | h
      · rw [vanish _ (vanish _ h.symm), zero_mul]
        exact mul_nonneg (e0 _) (e0 _)
      rcases (e0 (j+2)).eq_or_lt with h' | h'
      · rw [vanish _ h'.symm, zero_mul]
        exact mul_nonneg (e0 _) (e0 _)
      have h1 := lc j
      have h2 := lc (j+1)
      have := mul_le_mul h2 h1 (mul_nonneg (e0 _) (e0 _)) (by positivity)
      refine le_of_mul_le_mul_right ?_ (mul_pos h' h)
      nlinarith
    refine ⟨fun j => ?_, fun W hW hd j => ?_⟩
    · rcases j with _ | j
      · rw [es, es, ez, ez]
        have h1 := lc 0
        rw [ez] at h1
        nlinarith [mul_nonneg hb.le (e0 1), sq_nonneg (u i)]
      · rw [es, es, es]
        have h1 := lc (j+1)
        have h2 := lc j
        have h3 := lc3 j
        nlinarith [mul_le_mul_of_nonneg_left h3 hb.le,
          mul_le_mul_of_nonneg_left h2 (sq_nonneg (u i))]
    · have hW1 : ∀ A ⊆ s, 0 ≤ W A := fun A hA => hW A (hA.trans (subset_insert i s))
      have hW2 : ∀ A ⊆ s, 0 ≤ W (insert i A) := fun A hA => hW _ (insert_subset_insert i hA)
      have hd1 : ∀ A ⊆ s, ∀ k ∈ s, k ∉ A → W (insert k A) ≤ W A := fun A hA k hk hkA =>
        hd A (hA.trans (subset_insert i s)) k (mem_insert_of_mem hk) hkA
      have hd2 : ∀ A ⊆ s, ∀ k ∈ s, k ∉ A → W (insert i (insert k A)) ≤ W (insert i A) := by
        intro A hA k hk hkA
        rw [insert_comm]
        refine hd _ (insert_subset_insert i hA) k (mem_insert_of_mem hk) fun h => ?_
        rcases mem_insert.mp h with rfl | h
        exacts [hi hk, hkA h]
      have a1 := av W hW1 hd1
      have a2 := av (fun A => W (insert i A)) hW2 hd2
      have hle (j : ℕ) : coeff s u (fun A => W (insert i A)) j ≤ coeff s u W j :=
        coeff_mono (fun k hk => (hus k hk).le) (fun A hA => hd A (hA.trans (subset_insert i s)) i
          (mem_insert_self i s) fun h => hi (hA h)) j
      have c0 (j : ℕ) : 0 ≤ coeff s u W j := coeff_nonneg (fun k hk => (hus k hk).le) hW1 j
      have d0 (j : ℕ) : 0 ≤ coeff s u (fun A => W (insert i A)) j :=
        coeff_nonneg (fun k hk => (hus k hk).le) hW2 j
      rcases j with _ | j
      · rw [coeff_insert hi, es, ez, ez, coeff_zero]
        have h1 := a1 0
        have h2 := hle 0
        rw [ez, coeff_zero] at h1
        rw [coeff_zero, coeff_zero] at h2
        rw [coeff_zero]
        nlinarith [mul_le_mul_of_nonneg_left h2 hb.le]
      · rw [coeff_insert hi, coeff_insert hi, es, es]
        set c := coeff s u W
        set d := coeff s u (fun A => W (insert i A))
        -- the mixed term
        have mix : c (j+2) * esum s u j + d (j+1) * esum s u (j+1) ≤
            esum s u (j+2) * d j + esum s u (j+1) * c (j+1) := by
          rcases (e0 (j+1)).eq_or_lt with h | h
          · have hz : c (j+2) = 0 := by
              have : #s < j+1 := by
                by_contra hj
                exact (esum_pos hus (not_lt.mp hj)).ne h
              change coeff s u W (j+2) = 0
              rw [coeff, powersetCard_eq_empty.mpr (by omega), sum_empty]
            rw [← h, hz, vanish _ h.symm]; simp
          have h1 : c (j+2) * esum s u (j+1) ≤ esum s u (j+2) * c (j+1) := a1 (j+1)
          have h2 : d (j+1) * esum s u j ≤ esum s u (j+1) * d j := a2 j
          have h3 : 0 ≤ c (j+1) - d (j+1) := sub_nonneg.mpr (hle (j+1))
          have h4 := lc j
          refine le_of_mul_le_mul_right ?_ h
          have k1 := mul_le_mul_of_nonneg_right h1 (e0 j)
          have k2 := mul_le_mul_of_nonneg_left h2 (e0 (j+2))
          have k3 := mul_le_mul_of_nonneg_right h4 h3
          nlinarith
        have h1 : c (j+2) * esum s u (j+1) ≤ esum s u (j+2) * c (j+1) := a1 (j+1)
        have h2 : d (j+1) * esum s u j ≤ esum s u (j+1) * d j := a2 j
        nlinarith [mul_le_mul_of_nonneg_left mix hb.le,
          mul_le_mul_of_nonneg_left h2 (sq_nonneg (u i))]

theorem esum_split {s : Finset ι} (u : ι → ℝ) {i : ι} (hi : i ∈ s) (j : ℕ) :
    esum s u (j+1) = esum (s.erase i) u (j+1) + u i * esum (s.erase i) u j := by
  conv_lhs => rw [← insert_erase hi]
  exact coeff_insert (notMem_erase i s) u _ j

omit [DecidableEq ι] in
theorem esum_nonneg {s : Finset ι} {u : ι → ℝ} (hu : ∀ i ∈ s, 0 ≤ u i) (j : ℕ) :
    0 ≤ esum s u j := coeff_nonneg hu (fun _ _ => zero_le_one) j

/-- Every set of size `j+1` has `j+1` distinguished points. -/
theorem esum_pointed (s : Finset ι) (u : ι → ℝ) (j : ℕ) :
    ((j:ℝ)+1) * esum s u (j+1) = ∑ i ∈ s, u i * esum (s.erase i) u j := by
  rw [esum, coeff, pointed]
  simp only [esum, coeff, mul_one, mul_sum]
  rw [sum_comm' (t' := s) (s' := fun i => (s.erase i).powersetCard j)]
  · refine sum_congr rfl fun i _ => sum_congr rfl fun A hA => ?_
    rw [prod_insert fun h => notMem_erase i s ((mem_powersetCard.mp hA).1 h)]
  · intro A i
    simp only [mem_powersetCard, mem_sdiff, subset_erase]
    tauto

/-- Newton's inequality against the first symmetric sum, by Chebyshev's sum inequality. -/
theorem newton {s : Finset ι} {u : ι → ℝ} (hu : ∀ i ∈ s, 0 ≤ u i) (j : ℕ) :
    (#s : ℝ) * (((j:ℝ)+1) * esum s u (j+1)) ≤ ((#s : ℝ) - j) * ((∑ i ∈ s, u i) * esum s u j) := by
  rcases j with _ | j
  · rw [esum_pointed]
    simp only [esum, coeff_zero, mul_one, Nat.cast_zero, sub_zero, le_refl]
  have hmon : MonovaryOn (fun i => u i * esum (s.erase i) u j) u (s : Set ι) := by
    intro i hi k hk hik
    have hne : i ≠ k := by rintro rfl; exact lt_irrefl _ hik
    have hi' : i ∈ s.erase k := mem_erase.mpr ⟨hne, hi⟩
    have hk' : k ∈ s.erase i := mem_erase.mpr ⟨hne.symm, hk⟩
    have hu' : ∀ l ∈ (s.erase i).erase k, 0 ≤ u l := fun l hl =>
      hu l (mem_of_mem_erase (mem_of_mem_erase hl))
    simp only
    rcases j with _ | j
    · simp only [esum, coeff_zero, mul_one]; exact hik.le
    · rw [esum_split u hk', esum_split u hi', erase_right_comm (a := k) (b := i)]
      nlinarith [mul_le_mul_of_nonneg_right hik.le (esum_nonneg hu' (j+1))]
  have hC := hmon.sum_mul_sum_le_card_mul_sum
  have h1 := esum_pointed s u j
  have h2 : (((j+1 : ℕ):ℝ)+1) * esum s u (j+1+1) = (∑ i ∈ s, u i) * esum s u (j+1) -
      ∑ i ∈ s, u i * esum (s.erase i) u j * u i := by
    rw [esum_pointed, sum_mul, ← sum_sub_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [esum_split u hi]; ring
  rw [h2]
  rw [← h1] at hC
  push_cast
  linarith

/-- **Capped contraction.** At most `q` coordinates carry mass. No positivity of the masses and
no nonzero coefficient is required. -/
theorem capped_contraction {s : Finset ι} {u : ι → ℝ} {W : Finset ι → ℝ} {L : ℝ} {q : ℕ}
    (hq : #s ≤ q) (hu : ∀ i ∈ s, 0 < u i) (hm : ∑ i ∈ s, u i ≤ 1) (hw : ∀ A ⊆ s, 0 ≤ W A)
    (hL : 0 < L) (hd : ∀ A ⊆ s, ∀ i ∈ s, i ∉ A → W (insert i A) ≤ L * W A)
    {j : ℕ} (hj : j < q) :
    (q:ℝ) * (((j:ℝ)+1) * coeff s u W (j+1)) ≤ ((q:ℝ) - j) * (L * coeff s u W j) := by
  have hj' : (j:ℝ) < q := by exact_mod_cast hj
  have hq' : (#s:ℝ) ≤ q := by exact_mod_cast hq
  have c0 (j : ℕ) : 0 ≤ coeff s u W j := coeff_nonneg (fun k hk => (hu k hk).le) hw j
  rcases Nat.lt_or_ge j #s with hs | hs
  · have scale (j : ℕ) : coeff s u (fun A => W A / L^#A) j = coeff s u W j / L^j := by
      rw [coeff, coeff, sum_div]
      refine sum_congr rfl fun A hA => ?_
      rw [(mem_powersetCard.mp hA).2, mul_div_assoc]
    have h := (average_descent hu).2 (fun A => W A / L^#A)
      (fun A hA => div_nonneg (hw A hA) (pow_pos hL _).le) (fun A hA i hi hiA => by
        rw [card_insert_of_notMem hiA, pow_succ, div_le_div_iff₀ (by positivity) (by positivity)]
        have := mul_le_mul_of_nonneg_right (hd A hA i hi hiA) (pow_pos hL #A).le
        linarith) j
    rw [scale, scale, pow_succ] at h
    have h1 : coeff s u W (j+1) * esum s u j ≤ esum s u (j+1) * (L * coeff s u W j) := by
      have hp := pow_pos hL j
      have := mul_le_mul_of_nonneg_right h (mul_pos hp hL).le
      have e1 : coeff s u W (j+1) / (L^j*L) * esum s u j * (L^j*L) =
          coeff s u W (j+1) * esum s u j := by field_simp
      have e2 : esum s u (j+1) * (coeff s u W j / L^j) * (L^j*L) =
          esum s u (j+1) * (L * coeff s u W j) := by field_simp
      rwa [e1, e2] at this
    have he := esum_pos hu hs.le
    have hn := newton (fun i hi => (hu i hi).le) (s := s) j
    have hs0 : (0:ℝ) < #s := by exact_mod_cast (Nat.zero_le j).trans_lt hs
    have hsj : (0:ℝ) ≤ #s - j := by
      have : (j:ℝ) < #s := by exact_mod_cast hs
      linarith
    have hn' : (#s:ℝ) * (((j:ℝ)+1) * esum s u (j+1)) ≤ ((#s:ℝ) - j) * esum s u j :=
      hn.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left he.le hm) hsj)
    have hB : 0 ≤ L * coeff s u W j := mul_nonneg hL.le (c0 j)
    -- first with the actual number of coordinates
    have main : (#s:ℝ) * (((j:ℝ)+1) * coeff s u W (j+1)) ≤ ((#s:ℝ) - j) * (L * coeff s u W j) := by
      refine le_of_mul_le_mul_right ?_ he
      have k1 := mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ #s * ((j:ℝ)+1) by positivity)
      have k2 := mul_le_mul_of_nonneg_right hn' hB
      linarith
    refine le_of_mul_le_mul_left ?_ hs0
    have k1 := mul_le_mul_of_nonneg_left main (show (0:ℝ) ≤ q by positivity)
    have k2 := mul_le_mul_of_nonneg_right (show (q:ℝ) * (#s - j) ≤ #s * (q - j) by nlinarith) hB
    linarith
  · have : coeff s u W (j+1) = 0 := by
      rw [coeff, powersetCard_eq_empty.mpr (by omega), sum_empty]
    rw [this, mul_zero, mul_zero]
    exact mul_nonneg (by linarith) (mul_nonneg hL.le (c0 j))

end Neutral
