import Core

/-!
# Rare words

(24) of the paper, in one step. Among all sets `W` of words choose one that maximises
`E[F 1_W] - η ∑_(A ⊆ Bl) P(z_A has an extension in W)`. Then every partial word has density `0` or at
least `η` with respect to `F 1_W`, and at most the mass `2^k η` is lost.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Thick
open Finset Function Sys
open scoped Classical
noncomputable section
namespace Sys
variable {R L : Type*} [Fintype R] [Fintype L] (S : Sys R L)

lemma E_pin' (T : Finset R) (y : R → L) (F : (R → L) → ℝ) :
    S.E (fun z => ind (∀ i ∈ T, z i = y i) * F z) = (∏ i ∈ T, S.α i (y i)) * S.M T F y := by
  rw [← S.E_pin]
  congr 1; funext z
  by_cases h : ∀ i ∈ T, z i = y i
  · rw [ind_true h, one_mul, ite_eq_left h]
  · rw [ind_false h, zero_mul, ite_eq_right h]

/-- partial words that can be extended in `W` -/
def ext (W : Finset (R → L)) (A : Finset R) : ℝ :=
  S.E fun z => ind (∃ y ∈ W, ∀ r ∈ A, y r = z r)

/-- a set without partial words of small density -/
lemma good_set (αp : ∀ r t, 0 < S.α r t) (Bl : Finset R) {F : (R → L) → ℝ} (F0 : ∀ y, 0 ≤ F y)
    {η : ℝ} (η0 : 0 < η) : ∃ W : Finset (R → L),
      (∀ y y' : R → L, (∀ r ∈ Bl, y r = y' r) → y ∈ W → y' ∈ W) ∧
      (∀ A ⊆ Bl, ∀ z, S.M A (fun y => ind (y ∈ W) * F y) z = 0 ∨
        η ≤ S.M A (fun y => ind (y ∈ W) * F y) z) ∧
      S.E F - 2 ^ Bl.card * η ≤ S.E fun y => ind (y ∈ W) * F y := by
  let 𝒲 : Finset (Finset (R → L)) := univ.filter fun W =>
    ∀ y y' : R → L, (∀ r ∈ Bl, y r = y' r) → y ∈ W → y' ∈ W
  let Φ : Finset (R → L) → ℝ := fun W =>
    S.E (fun y => ind (y ∈ W) * F y) - η * ∑ A ∈ Bl.powerset, S.ext W A
  obtain ⟨W, hW, hmax⟩ := 𝒲.exists_max_image Φ
    ⟨univ, mem_filter.2 ⟨mem_univ _, fun _ _ _ _ => mem_univ _⟩⟩
  have hWd := (mem_filter.1 hW).2
  refine ⟨W, hWd, fun A hA z => ?_, ?_⟩
  · by_contra h
    push Not at h
    obtain ⟨h1, h2⟩ := h
    let W' : Finset (R → L) := W.filter fun y => ¬ ∀ r ∈ A, y r = z r
    have hW' : W' ∈ 𝒲 := by
      refine mem_filter.2 ⟨mem_univ _, fun y y' h hy => ?_⟩
      have hy' := mem_filter.1 hy
      refine mem_filter.2 ⟨hWd y y' h hy'.1, fun h3 => hy'.2 fun r hr => ?_⟩
      rw [h r (hA hr)]; exact h3 r hr
    have mW' : ∀ y, y ∈ W' ↔ y ∈ W ∧ ¬ ∀ r ∈ A, y r = z r := fun y => mem_filter
    have hle := hmax W' hW'
    have pA : 0 < ∏ i ∈ A, S.α i (z i) := prod_pos fun i _ => αp _ _
    have e1 : S.E (fun y => ind (y ∈ W') * F y) = S.E (fun y => ind (y ∈ W) * F y)
        - (∏ i ∈ A, S.α i (z i)) * S.M A (fun y => ind (y ∈ W) * F y) z := by
      rw [← S.E_pin', ← S.E_sub]
      congr 1; funext y
      by_cases h3 : ∀ r ∈ A, y r = z r
      · rw [ind_true h3, ind_false (fun h => ((mW' y).1 h).2 h3)]; ring
      · rw [ind_false h3, ind_congr (show y ∈ W' ↔ y ∈ W from
          ⟨fun h => ((mW' y).1 h).1, fun h => (mW' y).2 ⟨h, h3⟩⟩)]; ring
    have e2 : ∀ B, S.ext W' B ≤ S.ext W B := fun B => S.E_mono fun y =>
      ind_mono fun ⟨y', h3, h4⟩ => ⟨y', (mem_filter.1 h3).1, h4⟩
    have e3 : S.ext W' A = S.ext W A - ∏ i ∈ A, S.α i (z i) := by
      have h5 := S.E_pin' A z fun _ => 1
      rw [M_const, mul_one] at h5
      rw [← h5]
      unfold ext
      rw [← S.E_sub]
      congr 1; funext y
      by_cases h3 : ∀ r ∈ A, y r = z r
      · have h6 : ∃ y' ∈ W, ∀ r ∈ A, y' r = y r := by
          by_contra h7
          push Not at h7
          refine h1 ?_
          unfold M
          rw [← S.E_const 0]
          congr 1; funext u
          beta_reduce
          rw [ind_false, zero_mul]
          intro hu
          obtain ⟨r, hr, h8⟩ := h7 _ hu
          exact h8 (by rw [piecewise_eq_of_mem _ _ _ hr, h3 r hr])
        rw [ind_true h3, ind_true h6, ind_false]
        · ring
        · rintro ⟨y', h7, h8⟩
          exact (mem_filter.1 h7).2 fun r hr => (h8 r hr).trans (h3 r hr)
      · rw [ind_false h3, ind_congr (show (∃ y' ∈ W', ∀ r ∈ A, y' r = y r)
          ↔ ∃ y' ∈ W, ∀ r ∈ A, y' r = y r from
          ⟨fun ⟨y', h7, h8⟩ => ⟨y', (mem_filter.1 h7).1, h8⟩, fun ⟨y', h7, h8⟩ =>
            ⟨y', mem_filter.2 ⟨h7, fun h9 => h3 fun r hr => (h8 r hr).symm.trans (h9 r hr)⟩, h8⟩⟩)]
        ring
    have e4 : ∑ B ∈ Bl.powerset, S.ext W' B
        ≤ ∑ B ∈ Bl.powerset, S.ext W B - ∏ i ∈ A, S.α i (z i) := by
      have hA' := mem_powerset.2 hA
      rw [← add_sum_erase _ _ hA', ← add_sum_erase _ _ hA', e3]
      have := sum_le_sum fun B (_ : B ∈ Bl.powerset.erase A) => e2 B
      linarith
    have h5 := mul_le_mul_of_nonneg_left e4 η0.le
    have h6 := mul_lt_mul_of_pos_left h2 pA
    simp only [Φ] at hle
    rw [e1] at hle
    linarith
  · have h1 := hmax univ (mem_filter.2 ⟨mem_univ _, fun _ _ _ _ => mem_univ _⟩)
    have e1 : S.E (fun y => ind (y ∈ (univ : Finset (R → L))) * F y) = S.E F := by
      congr 1; funext y; rw [ind_true (mem_univ _), one_mul]
    have e2 : ∑ A ∈ Bl.powerset, S.ext univ A ≤ 2 ^ Bl.card := by
      refine (sum_le_sum fun A _ => S.E_le_of fun z => ind_le_one _).trans (le_of_eq ?_)
      rw [sum_const, card_powerset, nsmul_eq_mul, mul_one]; push_cast; rfl
    have e3 : 0 ≤ ∑ A ∈ Bl.powerset, S.ext W A := sum_nonneg fun A _ => S.E0 fun z => ind_nonneg _
    simp only [Φ] at h1
    rw [e1] at h1
    have h2 := mul_le_mul_of_nonneg_left e2 η0.le
    have h3 := mul_nonneg η0.le e3
    linarith

/-- **Rare words.** The two modes of a block. -/
theorem split (αp : ∀ r t, 0 < S.α r t) {Bl : Finset R} {k : ℕ} (hk : Bl.card ≤ k)
    {F : (R → L) → ℝ} {M₁ η₀ η : ℝ} (F0 : ∀ y, 0 ≤ F y) (FM : ∀ y, F y ≤ M₁) (F1 : S.E F = 1)
    (Fη : ∀ y, F y = 0 ∨ η₀ ≤ F y) (Fd : Dep Bl F) (M1 : 1 ≤ M₁) (η00 : 0 < η₀) (η01 : η₀ ≤ 1)
    (η0 : 0 < η) (hη : 2 ^ (k + 1) * η ≤ 1 / 2) :
    ∃ (f : Bool → (R → L) → ℝ) (p : Bool → ℝ), (∀ b, 0 ≤ p b) ∧ p true + p false = 1 ∧
      (∀ b y, 0 ≤ f b y) ∧ (∀ b y, f b y ≤ M₁ / η) ∧ (∀ b, S.E (f b) = 1) ∧
      (∀ b y, f b y = 0 ∨ η * η₀ ≤ f b y) ∧ (∀ b, Dep Bl (f b)) ∧
      (∀ B ⊆ Bl, ∀ z, S.M B (f true) z = 0 ∨ η ≤ S.M B (f true) z) ∧
      (∀ y, p true * f true y + p false * f false y = F y) ∧ p false ≤ 2 ^ (k + 1) * η := by
  obtain ⟨W, hWd, hW, hm⟩ := S.good_set αp Bl F0 η0
  rw [F1] at hm
  set P := S.E (fun y => ind (y ∈ W) * F y) with hP
  have hk2 : (2 : ℝ) ^ Bl.card ≤ 2 ^ k := pow_le_pow_right₀ one_le_two hk
  have k2 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
  have a1 : 1 - 2 ^ k * η ≤ P := by
    have := mul_le_mul_of_nonneg_right hk2 η0.le
    linarith
  rw [pow_succ] at hη
  have ηk : η ≤ 2 ^ k * η := le_mul_of_one_le_left η0.le k2
  have η2 : η ≤ 1 / 4 := by linarith
  have P1 : P ≤ 1 := by
    rw [← F1]; exact S.E_mono fun y => mul_le_of_le_one_left (F0 y) (ind_le_one _)
  have P0 : 3 / 4 ≤ P := by linarith
  set p₁ := (1 - η) * P with hp1
  have p11 : p₁ ≤ 1 - η := mul_le_of_le_one_right (by linarith) P1
  have p10 : 1 / 2 ≤ p₁ := by rw [hp1]; nlinarith
  have p10' : 0 < p₁ := by linarith
  have p21 : η ≤ 1 - p₁ := by linarith
  have p20 : 0 < 1 - p₁ := by linarith
  have p2 : 1 - p₁ ≤ 2 ^ (k + 1) * η := by
    rw [hp1, pow_succ]; nlinarith
  let g : (R → L) → ℝ := fun y => ind (y ∈ W) * F y
  have g0 : ∀ y, 0 ≤ g y := fun y => mul_nonneg (ind_nonneg _) (F0 y)
  have gF : ∀ y, g y ≤ F y := fun y => mul_le_of_le_one_left (F0 y) (ind_le_one _)
  have gd : Dep Bl g := fun y y' h => by
    change ind _ * F y = ind _ * F y'
    rw [Fd y y' h, ind_congr ⟨hWd y y' h, hWd y' y fun r hr => (h r hr).symm⟩]
  have q1 : 1 ≤ (1 - η) / p₁ := by rw [le_div_iff₀ p10']; linarith
  have q0 : 0 ≤ (1 - η) / p₁ := by linarith
  refine ⟨fun b => if b = true then fun y => (1 - η) / p₁ * g y
      else fun y => (F y - (1 - η) * g y) * (1 / (1 - p₁)),
    fun b => if b = true then p₁ else 1 - p₁, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (_ | _) <;> simp <;> linarith
  · simp
  · rintro (_ | _) y
    · simp only [Bool.false_eq_true, ite_false]
      have := mul_nonneg η0.le (g0 y)
      have := gF y
      refine mul_nonneg (by linarith) (by positivity)
    · simp only [ite_true]; exact mul_nonneg q0 (g0 y)
  · rintro (_ | _) y
    · simp only [Bool.false_eq_true, ite_false]
      have h1 : F y - (1 - η) * g y ≤ M₁ := by
        have := mul_nonneg (by linarith : 0 ≤ 1 - η) (g0 y)
        linarith [FM y]
      have h2 : 1 / (1 - p₁) ≤ 1 / η := one_div_le_one_div_of_le η0 p21
      calc _ ≤ M₁ * (1 / η) := mul_le_mul h1 h2 (by positivity) (by linarith)
        _ = _ := by ring
    · simp only [ite_true]
      have h1 : (1 - η) / p₁ ≤ 1 / η := by
        rw [div_le_div_iff₀ p10' η0]; nlinarith
      calc _ ≤ 1 / η * M₁ := mul_le_mul h1 ((gF y).trans (FM y)) (g0 y) (by positivity)
        _ = _ := by ring
  · rintro (_ | _)
    · simp only [Bool.false_eq_true, ite_false]
      rw [S.E_mul_const, S.E_sub, S.E_smul, F1]
      change (1 - (1 - η) * P) * (1 / (1 - p₁)) = 1
      rw [mul_one_div, div_self p20.ne']
    · simp only [ite_true]
      rw [S.E_smul]
      change (1 - η) / p₁ * P = 1
      rw [div_mul_eq_mul_div, div_self p10'.ne']
  · rintro (_ | _) y
    · simp only [Bool.false_eq_true, ite_false]
      rcases Fη y with h | h
      · left
        have : g y = 0 := le_antisymm ((gF y).trans h.le) (g0 y)
        rw [h, this]; ring
      · right
        have h1 : 1 ≤ 1 / (1 - p₁) := by rw [le_div_iff₀ p20]; linarith
        have h2 : η * η₀ ≤ F y - (1 - η) * g y := by
          have h3 := mul_le_mul_of_nonneg_left (gF y) (by linarith : 0 ≤ 1 - η)
          have h4 := mul_le_mul_of_nonneg_left h η0.le
          linarith
        have h5 : 0 ≤ η * η₀ := by positivity
        exact h2.trans (le_mul_of_one_le_right (h5.trans h2) h1)
    · simp only [ite_true]
      by_cases hy : y ∈ W
      · have e : g y = F y := by change ind _ * _ = _; rw [ind_true hy, one_mul]
        rw [e]
        rcases Fη y with h | h
        · left; rw [h, mul_zero]
        · right
          have h2 : η * η₀ ≤ F y := (mul_le_of_le_one_left η00.le (by linarith)).trans h
          exact h2.trans (le_mul_of_one_le_left (F0 y) q1)
      · left
        have e : g y = 0 := by change ind _ * _ = _; rw [ind_false hy, zero_mul]
        rw [e, mul_zero]
  · rintro (_ | _) y y' h
    · simp only [Bool.false_eq_true, ite_false]; rw [Fd y y' h, gd y y' h]
    · simp only [ite_true]; rw [gd y y' h]
  · intro B hB z
    simp only [ite_true]
    have e : S.M B (fun y => (1 - η) / p₁ * g y) z = (1 - η) / p₁ * S.M B g z := S.E_smul _ _
    rw [e]
    rcases hW B hB z with h | h
    · left; change S.M B g z = 0 at h; rw [h, mul_zero]
    · right; change η ≤ S.M B g z at h
      exact h.trans (le_mul_of_one_le_left (η0.le.trans h) q1)
  · intro y
    simp only [ite_true, Bool.false_eq_true, ite_false]
    field_simp
    ring
  · simpa using p2

end Sys
end
end Thick
