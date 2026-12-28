import CacMove

/-!
# Lemma 6.4 of the paper with the choice of a bijection

`u` and `v` are the labels of the two rows next to the window. Birkhoff's theorem writes their joint
law as a mixture of bijections.
-/

namespace Cactus
open Finset
noncomputable section

variable {J T : Type*} [Fintype J] [Fintype T] [DecidableEq J] [DecidableEq T]

/-- laws for the window: conditions (20) of the paper -/
def Fam (hT : T → Finset L) (Q : L → (T → L) → ℝ) : Prop :=
  IsKer Q ∧ ∀ k, Adm hT k → Ne k → (∀ a, qf (Kr k) (Q a) ≤ 1) ∧ qf (Kr k) (fun w => ∑ a, Q a w) ≤ 8

theorem exists_theta {κ : L → (J → L) → ℝ} (hκ : IsKer κ) {u v : L → (J → L) → L}
    (hu : ∀ x, ∑ a, ∑ z, (if u a z = x then κ a z else 0) = 1)
    (hv : ∀ x, ∑ a, ∑ z, (if v a z = x then κ a z else 0) = 1)
    {M : L → L → Bool} (hM : ∀ a z, κ a z ≠ 0 → M (u a z) (v a z) = false)
    {hT : T → Finset L} {G : L → L → (T → L) → Prop}
    (F : ∀ σ : Equiv.Perm L, (∀ a, M a (σ a) = false) →
      ∃ Q : L → (T → L) → ℝ, Fam hT Q ∧ ∀ a w, Q a w ≠ 0 → G a (σ a) w) :
    ∃ θ : L → (J → L) → (T → L) → ℝ, (∀ a x w, 0 ≤ θ a x w) ∧ (∀ a x, ∑ w, θ a x w = 1) ∧
      (∀ a z w, κ a z ≠ 0 → θ a z w ≠ 0 → G (u a z) (v a z) w) ∧
      (∀ k, Adm hT k → Ne k → ∀ a x b y, bf (Kr k) (θ a x) (θ b y) ≤ 1) ∧
      ∀ k, Adm hT k → Ne k → qf (Kr k) (fun w => ∑ a, ∑ x, κ a x * θ a x w) ≤ 8 := by
  -- the joint law of the two rows
  set m : Matrix L L ℝ := fun x y => ∑ a, ∑ z, (if u a z = x ∧ v a z = y then κ a z else 0) with hm
  have m0 : ∀ x y, 0 ≤ m x y := fun x y => sum_nonneg fun a _ => sum_nonneg fun z _ => by
    split_ifs; exacts [hκ.nn _ _, le_rfl]
  have mds : m ∈ doublyStochastic ℝ L := by
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨m0, fun x => ?_, fun y => ?_⟩
    · rw [← hu x, hm]
      rw [sum_comm]
      refine sum_congr rfl fun a _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun z _ => ?_
      by_cases e : u a z = x <;> simp [e]
    · rw [← hv y, hm]
      rw [sum_comm]
      refine sum_congr rfl fun a _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun z _ => ?_
      by_cases e : v a z = y <;> simp [e]
  obtain ⟨c, c0, c1, hc⟩ := exists_eq_sum_perm_of_mem_doublyStochastic mds
  have mc : ∀ x y, m x y = ∑ σ : Equiv.Perm L, if σ x = y then c σ else 0 := by
    intro x y
    rw [← hc, Matrix.sum_apply]
    refine sum_congr rfl fun σ _ => ?_
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, eq_comm]
  have avoid : ∀ σ, c σ ≠ 0 → ∀ a, M a (σ a) = false := by
    intro σ hσ a
    by_contra hne
    have z0 : m a (σ a) = 0 := by
      rw [hm]
      refine sum_eq_zero fun b _ => sum_eq_zero fun z _ => ?_
      by_cases e : u b z = a ∧ v b z = σ a
      · rw [ite_eq_left e]
        by_contra h
        have := hM b z h
        rw [e.1, e.2] at this
        exact hne this
      · rw [ite_eq_right e]
    rw [mc] at z0
    have := (sum_eq_zero_iff_of_nonneg fun τ _ => by split_ifs; exacts [c0 τ, le_rfl]).1 z0 σ
      (mem_univ σ)
    rw [ite_eq_left rfl] at this
    exact hσ this
  obtain ⟨σ₀, hσ₀⟩ : ∃ σ, c σ ≠ 0 := by
    by_contra h
    push Not at h
    rw [sum_eq_zero fun σ _ => h σ] at c1
    exact zero_ne_one c1
  obtain ⟨Q₀, F₀, _⟩ := F σ₀ (avoid σ₀ hσ₀)
  have ex : ∀ σ, ∃ Q : L → (T → L) → ℝ, Fam hT Q ∧ (c σ ≠ 0 → ∀ a w, Q a w ≠ 0 → G a (σ a) w) := by
    intro σ
    by_cases h : c σ = 0
    · exact ⟨Q₀, F₀, fun h' => absurd h h'⟩
    · obtain ⟨Q, h1, h2⟩ := F σ (avoid σ h)
      exact ⟨Q, h1, fun _ => h2⟩
  choose Q hQ hG using ex
  -- coefficients of the mixture
  set C : L → L → Equiv.Perm L → ℝ := fun x y σ =>
    if m x y = 0 then (if σ = σ₀ then 1 else 0) else (if σ x = y then c σ else 0) / m x y with hC
  have C0 : ∀ x y σ, 0 ≤ C x y σ := by
    intro x y σ
    rw [hC]; beta_reduce
    split_ifs
    exacts [zero_le_one, le_rfl, div_nonneg (c0 σ) (m0 x y), by simp]
  have C1 : ∀ x y, ∑ σ, C x y σ = 1 := by
    intro x y
    rw [hC]; beta_reduce
    by_cases h : m x y = 0
    · simp [h]
    · simp only [h, ite_false]
      rw [← sum_div, ← mc, div_self h]
  have mC : ∀ x y σ, m x y * C x y σ = if σ x = y then c σ else 0 := by
    intro x y σ
    rw [hC]; beta_reduce
    by_cases h : m x y = 0
    · have h' := h
      rw [mc] at h'
      have := (sum_eq_zero_iff_of_nonneg fun τ _ => by split_ifs; exacts [c0 τ, le_rfl]).1 h' σ
        (mem_univ σ)
      rw [this, h, zero_mul]
    · simp only [h, ite_false]
      field_simp
  have bd : ∀ k, Adm hT k → Ne k → ∀ σ x τ y, bf (Kr k) (Q σ x) (Q τ y) ≤ 1 :=
    fun k hk ne σ x τ y => bf_le_of_diag (cp_Kr hk.nn) (((hQ σ).2 k hk ne).1 x)
      (((hQ τ).2 k hk ne).1 y)
  refine ⟨fun a z w => ∑ σ, C (u a z) (v a z) σ * Q σ (u a z) w,
    fun a x w => sum_nonneg fun σ _ => mul_nonneg (C0 _ _ _) ((hQ σ).1.nn _ _), fun a x => ?_,
    fun a z w h1 h2 => ?_, fun k hk ne a x b y => ?_, fun k hk ne => ?_⟩
  · rw [sum_comm, ← C1 (u a x) (v a x)]
    exact sum_congr rfl fun σ _ => by rw [← mul_sum, (hQ σ).1.one, mul_one]
  · obtain ⟨σ, _, hσ⟩ := exists_ne_zero_of_sum_ne_zero h2
    have hC1 := left_ne_zero_of_mul hσ
    have hQ1 := right_ne_zero_of_mul hσ
    have hmp : m (u a z) (v a z) ≠ 0 := by
      have : 0 < m (u a z) (v a z) := by
        have hp : 0 < κ a z := lt_of_le_of_ne (hκ.nn a z) (Ne.symm h1)
        rw [hm]
        refine sum_pos' (fun b _ => sum_nonneg fun z' _ => ?_) ⟨a, mem_univ a,
          sum_pos' (fun z' _ => ?_) ⟨z, mem_univ z, by simp [hp]⟩⟩
        · split_ifs; exacts [hκ.nn _ _, le_rfl]
        · split_ifs; exacts [hκ.nn _ _, le_rfl]
      exact this.ne'
    have h3 := mC (u a z) (v a z) σ
    by_cases e : σ (u a z) = v a z
    · rw [ite_eq_left e] at h3
      have := hG σ (by rw [← h3]; exact mul_ne_zero hmp hC1) _ _ hQ1
      rwa [e] at this
    · rw [ite_eq_right e] at h3
      exact absurd h3 (mul_ne_zero hmp hC1)
  · refine (bf_sum_le (cp_Kr hk.nn) (C0 _ _) (C0 _ _) fun σ τ => bd k hk ne σ _ τ _).trans ?_
    rw [C1, C1, one_mul]
  · have e : (fun w => ∑ a, ∑ x, κ a x * ∑ σ, C (u a x) (v a x) σ * Q σ (u a x) w)
        = fun w => ∑ σ, c σ * ∑ x, Q σ x w := by
      funext w
      have e1 : ∀ a z, κ a z * ∑ σ, C (u a z) (v a z) σ * Q σ (u a z) w
          = ∑ x, ∑ y, (if u a z = x ∧ v a z = y then κ a z else 0) * ∑ σ, C x y σ * Q σ x w := by
        intro a z
        rw [sum_eq_single (u a z) (fun x _ hx => sum_eq_zero fun y _ => by simp [Ne.symm hx])
          (fun h => absurd (mem_univ _) h), sum_eq_single (v a z)
          (fun y _ hy => by simp [Ne.symm hy]) (fun h => absurd (mem_univ _) h)]
        simp
      calc ∑ a, ∑ z, κ a z * ∑ σ, C (u a z) (v a z) σ * Q σ (u a z) w
          = ∑ x, ∑ y, m x y * ∑ σ, C x y σ * Q σ x w := by
            simp only [e1, hm, sum_mul]
            rw [sum_congr rfl fun a _ => sum_comm, sum_comm]
            refine sum_congr rfl fun x _ => ?_
            rw [sum_congr rfl fun a _ => sum_comm, sum_comm]
        _ = ∑ x, ∑ σ, ∑ y, (if σ x = y then c σ else 0) * Q σ x w := by
            refine sum_congr rfl fun x _ => ?_
            rw [sum_comm]
            refine sum_congr rfl fun y _ => ?_
            rw [mul_sum]
            exact sum_congr rfl fun σ _ => by rw [← mC, mul_assoc]
        _ = _ := by
            rw [sum_comm]
            refine sum_congr rfl fun σ _ => ?_
            rw [mul_sum]
            exact sum_congr rfl fun x _ => by simp
    rw [e]
    refine bf_mix_le univ univ (cp_Kr hk.nn) (fun σ _ => c0 σ) (fun σ _ => c0 σ) c1 c1
      fun σ _ τ _ => bf_le_of_diag (cp_Kr hk.nn) ((hQ σ).2 k hk ne).2 ((hQ τ).2 k hk ne).2

end
end Cactus
