import Words

/-!
# One block in one round

`pl` is the law (10) of the choice of a block, normalised. `pl_row` is (11). `pl_step` says that the
potential of a block does not increase in the mean, if the block is rejected with probability at
most `p`. `pl_pin` is the probability of one particular choice.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Thick
open Finset Function
open scoped Classical
noncomputable section
namespace Sys
variable {R L : Type*} [Fintype R] [Fintype L] (S : Sys R L)

/-- law of the choice of a block -/
def pl (A : Finset R) (w : R → L) (c : R → L → ℝ) (Bl I : Finset R) (φ : (R → L) → ℝ)
    (y : R → L) : ℝ :=
  S.wt y * S.num A w c Bl I φ y / S.E (S.num A w c Bl I φ)

/-- mean of `φ h` given the filled rows and the labels of `z` on `T`, relative to that of `φ` -/
def rat (A : Finset R) (w : R → L) (Bl : Finset R) (φ h : (R → L) → ℝ) (T : Finset R)
    (z : R → L) : ℝ :=
  S.M (A ∩ Bl ∪ T) (fun y => φ y * h y) ((A ∩ Bl).piecewise w z) / S.M (A ∩ Bl) φ w

variable {S} {A : Finset R} {w : R → L} {c : R → L → ℝ} {Bl I : Finset R} {φ : (R → L) → ℝ}

lemma pl_mean (F : (R → L) → ℝ) : ∑ y, S.pl A w c Bl I φ y * F y
    = S.E (fun y => S.num A w c Bl I φ y * F y) / S.E (S.num A w c Bl I φ) := by
  unfold pl E
  rw [sum_div]
  exact sum_congr rfl fun y _ => by ring

lemma pl_nonneg (c0 : ∀ r x, 0 ≤ c r x) (φ0 : ∀ y, 0 ≤ φ y) (y : R → L) :
    0 ≤ S.pl A w c Bl I φ y :=
  div_nonneg (mul_nonneg (S.wt0 y) (num_nonneg c0 φ0 I y)) (S.E0 fun y => num_nonneg c0 φ0 I y)

lemma pl_sum (h : S.E (S.num A w c Bl I φ) ≠ 0) : ∑ y, S.pl A w c Bl I φ y = 1 := by
  have := pl_mean (S := S) (A := A) (w := w) (c := c) (Bl := Bl) (I := I) (φ := φ) fun _ => 1
  simp only [mul_one] at this
  rw [this]
  exact div_self h

/-- the choices that occur are alive and have positive density -/
lemma pl_ne {y : R → L} (h : S.pl A w c Bl I φ y ≠ 0) :
    (∀ r ∈ I, c r (y r) ≠ 0) ∧ S.M (A ∩ Bl ∪ I) φ ((A ∩ Bl).piecewise w y) ≠ 0 := by
  have h1 : S.num A w c Bl I φ y ≠ 0 := fun h' => h (by unfold pl; rw [h']; simp)
  exact ⟨prod_ne_zero_iff.1 (left_ne_zero_of_mul h1), right_ne_zero_of_mul h1⟩

/-! ### Estimates. `ε` is the relative error of the sums. -/

section
variable {e ε : ℝ} (c0 : ∀ r x, 0 ≤ c r x) (e0 : 0 ≤ e) (φ0 : ∀ y, 0 ≤ φ y)
  (t1 : S.Tested A w c Bl (fun _ => 1) e) (tφ : S.Tested A w c Bl φ e)
  (hI : I ⊆ Bl) (hA : Disjoint I A) (m0 : 0 < S.M (A ∩ Bl) φ w)
  (hδ : (1 + e) ^ I.card - 1 ≤ ε * S.M (A ∩ Bl) φ w) (ε0 : 0 ≤ ε) (ε1 : ε ≤ 1 / 4)
include c0 e0 φ0 t1 tφ hI hA m0 hδ ε0 ε1

lemma Z_bounds : (1 - ε) * S.M (A ∩ Bl) φ w ≤ S.E (S.num A w c Bl I φ) ∧
    S.E (S.num A w c Bl I φ) ≤ (1 + ε) * S.M (A ∩ Bl) φ w ∧ 0 < S.E (S.num A w c Bl I φ) := by
  have h := abs_le.1 (num_mean c0 e0 t1 tφ hI hA)
  have h1 : (1 - ε) * S.M (A ∩ Bl) φ w ≤ S.E (S.num A w c Bl I φ) := by linarith [h.1]
  refine ⟨h1, by linarith [h.2], lt_of_lt_of_le ?_ h1⟩
  exact mul_pos (by linarith) m0

/-- (11): the probability that the label `z r` is chosen -/
lemma pl_row {r : R} (hr : r ∈ I) {z : R → L} (hz : c r (z r) ≠ 0) :
    ∑ y, S.pl A w c Bl I φ y * ind (y r = z r)
      ≤ S.α r (z r) * c r (z r) * ((S.rat A w Bl φ (fun _ => 1) {r} z + ε) * (1 + 2 * ε)) := by
  obtain ⟨z1, z2, z3⟩ := Z_bounds c0 e0 φ0 t1 tφ hI hA m0 hδ ε0 ε1
  have hrA : r ∉ A := disjoint_left.1 hA hr
  have hu : Usable A w c {r} z := fun i hi => by
    rw [mem_singleton.1 hi]; exact ⟨fun h => absurd h hrA, fun _ => hz⟩
  have h := (abs_le.1 (fill_pin c0 e0 t1 tφ hI hA (singleton_subset_iff.2 (hI hr)) hu)).2
  have s1 : ({r} : Finset R) ∩ I = {r} := by simpa using hr
  have s2 : A ∩ Bl ∪ I ∪ {r} = A ∩ Bl ∪ I := by
    ext i; simp only [mem_union, mem_singleton]
    constructor
    · rintro (h | rfl)
      · exact h
      · exact Or.inr hr
    · exact Or.inl
  rw [s1, s2, prod_singleton] at h
  simp only [mem_singleton, forall_eq] at h
  have e1 : S.E (fun y => ind (y r = z r) * ((∏ r ∈ I, c r (y r))
      * S.M (A ∩ Bl ∪ I) φ ((A ∩ Bl ∪ I).piecewise ((A ∩ Bl).piecewise w y) z)))
      = S.E (fun y => S.num A w c Bl I φ y * ind (y r = z r)) := by
    congr 1; funext y
    rw [mul_comm]
    unfold num
    congr 2
    exact S.M_congr _ _ fun i hi => piecewise_eq_of_mem _ _ _ hi
  rw [e1] at h
  rw [pl_mean, div_le_iff₀ z3]
  have a0 : 0 ≤ S.α r (z r) * c r (z r) := mul_nonneg (S.α0 _ _) (c0 _ _)
  set m := S.M (A ∩ Bl) φ w
  set mT := S.M (A ∩ Bl ∪ {r}) φ ((A ∩ Bl).piecewise w z)
  have hr' : S.rat A w Bl φ (fun _ => 1) {r} z = mT / m := by
    unfold rat; simp only [mul_one]; rfl
  rw [hr']
  have mT0 : 0 ≤ mT := S.M_nonneg φ0 _ _
  have h1 : S.E (fun y => S.num A w c Bl I φ y * ind (y r = z r))
      ≤ S.α r (z r) * c r (z r) * (mT + ε * m) := by
    have := mul_le_mul_of_nonneg_left hδ a0
    linarith
  refine h1.trans ?_
  rw [mul_assoc (S.α r (z r) * c r (z r))]
  refine mul_le_mul_of_nonneg_left ?_ a0
  have h2 : mT + ε * m = (mT / m + ε) * m := by field_simp
  rw [h2, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have : (1 + 2 * ε) * ((1 - ε) * m) ≤ (1 + 2 * ε) * S.E (S.num A w c Bl I φ) :=
    mul_le_mul_of_nonneg_left z1 (by linarith)
  nlinarith [mul_nonneg ε0 m0.le, mul_nonneg (mul_nonneg ε0 (by linarith : 0 ≤ 1 / 2 - ε)) m0.le]

/-- **One block in one round.** `J y` is the event that the choice `y` is rejected. -/
theorem pl_step {h : (R → L) → ℝ} {H K K' η₁ ξ ξ' p : ℝ} {k : ℕ} (h0 : ∀ y, 0 ≤ h y)
    (hH : ∀ y, h y ≤ H) (hK : ∀ y, φ y ≤ K) (hη : 0 < η₁) (hm : η₁ ≤ S.M (A ∩ Bl) φ w)
    (hK' : K ≤ K' * η₁) (K1 : 1 ≤ K')
    (th : S.Tested A w c Bl (fun y => φ y * h y) e) {T : Finset R} (hT : T ⊆ Bl)
    (hk : T.card ≤ k) {z : R → L} (hz : Usable A w c T z) (J : (R → L) → Prop)
    (hJ : ∑ y, S.pl A w c Bl I φ y * ind (J y) ≤ p) {κ₁ κ₂ : R → ℝ} (κ0 : ∀ r, 0 ≤ κ₁ r)
    (κ20 : ∀ r, 0 ≤ κ₂ r) (κc : ∀ r ∈ T ∩ I, S.α r (z r) * c r (z r) ≤ κ₁ r)
    (κ3 : ∀ r, κ₂ r ≤ 3 * κ₁ r) (ξ0 : 0 ≤ ξ') (ξ1 : ξ ≤ 1)
    (hξ : ξ' * (2 * K' + 1) + ε * (2 * (H * K') + 2) + p * 3 ^ k * (H * K' + 1) ≤ ξ) :
    ∑ y, S.pl A w c Bl I φ y * (if J y then (S.rat A w Bl φ h T z + ξ) * ∏ r ∈ T \ A, κ₂ r
        else ind (∀ r ∈ T ∩ I, y r = z r) * (S.M (A ∩ Bl ∪ I ∪ T) (fun y => φ y * h y)
            ((A ∩ Bl ∪ I).piecewise ((A ∩ Bl).piecewise w y) z)
          / S.M (A ∩ Bl ∪ I) φ ((A ∩ Bl).piecewise w y) + ξ') * ∏ r ∈ (T \ A) \ I, κ₁ r)
      ≤ (S.rat A w Bl φ h T z + ξ) * ∏ r ∈ T \ A, κ₁ r := by
  obtain ⟨z1, z2, z3⟩ := Z_bounds c0 e0 φ0 t1 tφ hI hA m0 hδ ε0 ε1
  set m := S.M (A ∩ Bl) φ w
  set Z := S.E (S.num A w c Bl I φ)
  have m0' : ∀ y, 0 ≤ φ y * h y := fun y => mul_nonneg (φ0 y) (h0 y)
  have H0 : 0 ≤ H := (h0 w).trans (hH w)
  have K0 : 0 ≤ K := (φ0 w).trans (hK w)
  have p0 : 0 ≤ p := le_trans (sum_nonneg fun y _ =>
    mul_nonneg (pl_nonneg c0 φ0 y) (ind_nonneg _)) hJ
  have hKm : K ≤ K' * m := hK'.trans (mul_le_mul_of_nonneg_left hm (by linarith))
  -- the ratio
  set mT := S.M (A ∩ Bl ∪ T) (fun y => φ y * h y) ((A ∩ Bl).piecewise w z) with hmT
  have mT0 : 0 ≤ mT := S.M_nonneg m0' _ _
  have mT1 : mT ≤ H * K' * m := by
    refine (S.E_le_of fun y => ?_ : mT ≤ H * K).trans ?_
    · rw [mul_comm H]
      exact mul_le_mul (hK _) (hH _) (h0 _) K0
    · rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hKm H0
  have rr : S.rat A w Bl φ h T z = mT / m := rfl
  rw [rr]
  have r0 : 0 ≤ mT / m := div_nonneg mT0 m0.le
  have r1 : mT / m ≤ H * K' := (div_le_iff₀ m0).2 mT1
  have ξ00 : 0 ≤ ξ := le_trans (by positivity) hξ
  -- products
  have P1 : ∏ r ∈ T \ A, κ₁ r = (∏ r ∈ T ∩ I, κ₁ r) * ∏ r ∈ (T \ A) \ I, κ₁ r := by
    rw [← prod_inter_mul_prod_sdiff (T \ A) I]
    congr 2
    ext r; simp only [mem_inter, mem_sdiff]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, disjoint_left.1 hA h.2⟩, h.2⟩⟩
  have q0 : 0 ≤ ∏ r ∈ (T \ A) \ I, κ₁ r := prod_nonneg fun r _ => κ0 r
  have P0 : 0 ≤ ∏ r ∈ T \ A, κ₁ r := prod_nonneg fun r _ => κ0 r
  have P2 : ∏ r ∈ T \ A, κ₂ r ≤ 3 ^ k * ∏ r ∈ T \ A, κ₁ r := by
    refine (prod_le_prod₀ (fun r _ => κ20 r) fun r _ => κ3 r).trans ?_
    rw [prod_mul_distrib, prod_const]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num)
      ((card_le_card sdiff_subset).trans hk)) P0
  have P3 : ∏ r ∈ T ∩ I, S.α r (z r) * c r (z r) ≤ ∏ r ∈ T ∩ I, κ₁ r :=
    prod_le_prod₀ (fun r _ => mul_nonneg (S.α0 _ _) (c0 _ _)) κc
  -- the block is not rejected
  have main := ob_main c0 e0 φ0 h0 t1 tφ th hI hA hT hz ξ0
  set mI := S.M (A ∩ Bl ∪ T ∩ I) φ ((A ∩ Bl).piecewise w z)
  have mI0 : 0 ≤ mI := S.M_nonneg φ0 _ _
  have mI1 : mI ≤ K' * m := (S.E_le_of fun y => hK _ : mI ≤ K).trans hKm
  set δ := (1 + e) ^ I.card - 1
  have δ0 : 0 ≤ δ := sub_nonneg.2 (one_le_pow₀ (by linarith))
  let G : (R → L) → ℝ := fun y => ind (∀ r ∈ T ∩ I, y r = z r)
    * (S.M (A ∩ Bl ∪ I ∪ T) (fun y => φ y * h y)
            ((A ∩ Bl ∪ I).piecewise ((A ∩ Bl).piecewise w y) z)
          / S.M (A ∩ Bl ∪ I) φ ((A ∩ Bl).piecewise w y) + ξ')
  have G0 : ∀ y, 0 ≤ G y := fun y => mul_nonneg (ind_nonneg _)
    (add_nonneg (div_nonneg (S.M_nonneg m0' _ _) (S.M_nonneg φ0 _ _)) ξ0)
  have b1 : ∑ y, S.pl A w c Bl I φ y * G y
      ≤ (∏ r ∈ T ∩ I, κ₁ r) * (mT / m + ε * (2 * (H * K') + 2) + ξ' * (2 * K' + 1)) := by
    rw [pl_mean, div_le_iff₀ z3]
    refine main.trans ?_
    have i1 : mT + δ + ξ' * (mI + δ)
        ≤ (mT / m + ε * (2 * (H * K') + 2) + ξ' * (2 * K' + 1)) * ((1 - ε) * m) := by
      have e1 : mT = mT / m * m := by field_simp
      set t := mT / m
      have hKK : 0 ≤ H * K' := by positivity
      have a1 : t + ε ≤ (t + ε * (2 * (H * K') + 2)) * (1 - ε) := by
        have : t * ε ≤ H * K' * ε := mul_le_mul_of_nonneg_right r1 ε0
        nlinarith [mul_nonneg ε0 hKK, mul_nonneg (mul_nonneg ε0 hKK) (by linarith : 0 ≤ 1 / 4 - ε),
          mul_nonneg ε0 (by linarith : 0 ≤ 1 / 4 - ε)]
      have a2 : K' + ε ≤ (2 * K' + 1) * (1 - ε) := by nlinarith
      have a3 : mT + δ ≤ (t + ε * (2 * (H * K') + 2)) * ((1 - ε) * m) := by
        have := mul_le_mul_of_nonneg_right a1 m0.le
        rw [e1]; linarith
      have a4 : mI + δ ≤ (2 * K' + 1) * ((1 - ε) * m) := by
        have := mul_le_mul_of_nonneg_right a2 m0.le
        linarith
      have := mul_le_mul_of_nonneg_left a4 ξ0
      linarith
    have i0 : 0 ≤ mT + δ + ξ' * (mI + δ) := by positivity
    have c1 : 0 ≤ ∏ r ∈ T ∩ I, κ₁ r := prod_nonneg fun r _ => κ0 r
    calc _ ≤ (∏ r ∈ T ∩ I, κ₁ r) * (mT + δ + ξ' * (mI + δ)) :=
          mul_le_mul_of_nonneg_right P3 i0
      _ ≤ (∏ r ∈ T ∩ I, κ₁ r) * ((mT / m + ε * (2 * (H * K') + 2) + ξ' * (2 * K' + 1))
            * ((1 - ε) * m)) := mul_le_mul_of_nonneg_left i1 c1
      _ ≤ (∏ r ∈ T ∩ I, κ₁ r) * ((mT / m + ε * (2 * (H * K') + 2) + ξ' * (2 * K' + 1)) * Z) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left z1 (by positivity)) c1
      _ = _ := by ring
  calc _ ≤ ∑ y, (S.pl A w c Bl I φ y * ind (J y) * ((mT / m + ξ) * ∏ r ∈ T \ A, κ₂ r)
          + S.pl A w c Bl I φ y * G y * ∏ r ∈ (T \ A) \ I, κ₁ r) := by
        refine sum_le_sum fun y _ => ?_
        have pl0 := pl_nonneg (S := S) (A := A) (w := w) (Bl := Bl) (I := I) c0 φ0 y
        by_cases hy : J y
        · rw [ite_eq_left hy, ind_true hy, mul_one]
          linarith [mul_nonneg (mul_nonneg pl0 (G0 y)) q0]
        · rw [ite_eq_right hy, ind_false hy, mul_zero, zero_mul, zero_add]
          exact le_of_eq (mul_assoc _ _ _).symm
    _ = (∑ y, S.pl A w c Bl I φ y * ind (J y)) * ((mT / m + ξ) * ∏ r ∈ T \ A, κ₂ r)
          + (∑ y, S.pl A w c Bl I φ y * G y) * ∏ r ∈ (T \ A) \ I, κ₁ r := by
        rw [sum_add_distrib, sum_mul, sum_mul]
    _ ≤ p * ((H * K' + 1) * (3 ^ k * ∏ r ∈ T \ A, κ₁ r))
          + (∏ r ∈ T ∩ I, κ₁ r) * (mT / m + ε * (2 * (H * K') + 2) + ξ' * (2 * K' + 1))
            * ∏ r ∈ (T \ A) \ I, κ₁ r := by
        refine add_le_add (mul_le_mul hJ (mul_le_mul (by linarith) P2
          (prod_nonneg fun r _ => κ20 r) (by positivity)) (mul_nonneg (by positivity)
          (prod_nonneg fun r _ => κ20 r)) p0) (mul_le_mul_of_nonneg_right b1 q0)
    _ = (mT / m + (ξ' * (2 * K' + 1) + ε * (2 * (H * K') + 2) + p * 3 ^ k * (H * K' + 1)))
          * ∏ r ∈ T \ A, κ₁ r := by rw [P1]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) P0

/-- probability of one choice -/
lemma pl_pin (y : R → L) : ∑ y', S.pl A w c Bl I φ y' * ind (∀ r ∈ I, y' r = y r)
    = (∏ r ∈ I, S.α r (y r) * c r (y r)) * S.M (A ∩ Bl ∪ I) φ ((A ∩ Bl).piecewise w y)
      / S.E (S.num A w c Bl I φ) := by
  rw [pl_mean]
  congr 1
  have d : Dep I (S.num A w c Bl I φ) := fun u u' h => by
    unfold num
    congr 1
    · exact prod_congr rfl fun r hr => by rw [h r hr]
    · refine S.M_congr _ _ fun r hr => ?_
      by_cases h1 : r ∈ A ∩ Bl
      · rw [piecewise_eq_of_mem _ _ _ h1, piecewise_eq_of_mem _ _ _ h1]
      · rw [piecewise_eq_of_notMem _ _ _ h1, piecewise_eq_of_notMem _ _ _ h1,
          h r ((mem_union.1 hr).resolve_left h1)]
  have e1 : S.E (fun u => S.num A w c Bl I φ u * ind (∀ r ∈ I, u r = y r))
      = S.E fun u => if ∀ r ∈ I, u r = y r then S.num A w c Bl I φ u else 0 := by
    congr 1; funext u
    by_cases h : ∀ r ∈ I, u r = y r
    · rw [ind_true h, ite_eq_left h, mul_one]
    · rw [ind_false h, ite_eq_right h, mul_zero]
  have e2 : S.M I (S.num A w c Bl I φ) y = S.num A w c Bl I φ y := by
    unfold M
    rw [← S.E_const (S.num A w c Bl I φ y)]
    congr 1; funext u
    exact d _ _ fun r hr => piecewise_eq_of_mem _ _ _ hr
  rw [e1, S.E_pin, e2, prod_mul_distrib]
  unfold num; ring

end

end Sys
end
end Thick
