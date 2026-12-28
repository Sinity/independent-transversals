import CacWeight
import Mathlib.Data.Fin.Tuple.Sort

/-!
# The two descriptions of the weights agree

`Wt.weight` is the part of Lemma 6.5 of the paper that is needed: a function that satisfies the
inequalities is at most a convex combination of `1` and the functions `W_A`.
-/

namespace Cactus
open Finset
noncomputable section

lemma Weight.low {H : Finset L} {w w' : L → ℝ} (h0 : ∀ a, 0 ≤ w a) (hle : ∀ a, w a ≤ w' a)
    (h : Weight H w') : Weight H w := by
  obtain ⟨-, c, hc, h⟩ := h
  exact ⟨h0, c, hc, fun a => (hle a).trans (h a)⟩

lemma Weight.mix {H : Finset L} (w w' : L → ℝ) (t : ℝ) (t0 : 0 ≤ t) (t1 : t ≤ 1)
    (h : Weight H w) (h' : Weight H w') : Weight H fun a => t * w a + (1 - t) * w' a := by
  obtain ⟨h0, c, hc, h⟩ := h
  obtain ⟨h0', c', hc', h'⟩ := h'
  refine ⟨fun a => add_nonneg (mul_nonneg t0 (h0 a)) (mul_nonneg (by linarith) (h0' a)),
    t • c + (1 - t) • c', convex_convexHull ℝ _ hc hc' t0 (by linarith) (by ring), fun a => ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (h a) t0) (mul_le_mul_of_nonneg_left (h' a) (by linarith))

lemma Weight.one (H : Finset L) : Weight H fun _ => 1 :=
  ⟨fun _ => zero_le_one, fun _ => 1, subset_convexHull ℝ _ (Set.mem_insert _ _), fun _ => le_rfl⟩

lemma Weight.WA {H A : Finset L} (hA : A ⊆ H) (hn : A.Nonempty) (hc : A.card ≤ 2) :
    Weight H (WA A) :=
  ⟨fun a => by unfold Cactus.WA; split_ifs <;> norm_num, Cactus.WA A,
    subset_convexHull ℝ _ (Set.mem_insert_of_mem _ ⟨A, hA, hn, hc, rfl⟩), fun _ => le_rfl⟩

/-- four numbers in `[0,1]` with sum 2 are a mixture of indicators of pairs -/
lemma hull_univ {g : L → ℝ} (g1 : ∀ a, g a ≤ 1) (g0 : ∀ a, 0 ≤ g a) (gs : ∑ a, g a = 2) {σ : ℝ}
    (s0 : 0 ≤ σ) (s1 : σ ≤ 1) :
    (fun a => 1 - σ / 3 + 2 / 3 * (σ * g a)) ∈ convexHull ℝ (gens univ) := by
  set π : Equiv.Perm L := Tuple.sort g with hπ
  have m : Monotone (g ∘ π) := Tuple.monotone_sort g
  have m01 : g (π 0) ≤ g (π 1) := m (by decide)
  have m12 : g (π 1) ≤ g (π 2) := m (by decide)
  have m23 : g (π 2) ≤ g (π 3) := m (by decide)
  have s : g (π 0) + g (π 1) + g (π 2) + g (π 3) = 2 := by
    rw [← gs, ← Equiv.sum_comp π, Fin.sum_univ_four]
  set t := 1 - g (π 3) with ht
  have t0 : 0 ≤ t := by linarith [g1 (π 3)]
  set z : Fin 5 → L → ℝ := ![fun _ => 1, WA {π 3, π 2}, WA {π 3, π 1}, WA {π 3, π 0}, WA {π 2, π 1}]
    with hz
  set c : Fin 5 → ℝ := ![1 - σ, σ * (g (π 2) - t), σ * (g (π 1) - t), σ * g (π 0), σ * t] with hc
  have pr : ∀ i j : L, WA {π i, π j} ∈ gens univ := fun i j =>
    Set.mem_insert_of_mem _ ⟨_, subset_univ _, insert_nonempty _ _, card_le_two, rfl⟩
  have mem : ∑ i ∈ univ, c i • z i ∈ convexHull ℝ (gens univ) := by
    refine (convex_convexHull ℝ _).sum_mem (fun i _ => ?_) ?_ fun i _ => subset_convexHull ℝ _ ?_
    · fin_cases i
      · exact sub_nonneg.2 s1
      · exact mul_nonneg s0 (by linarith)
      · exact mul_nonneg s0 (by linarith)
      · exact mul_nonneg s0 (g0 _)
      · exact mul_nonneg s0 t0
    · simp only [Fin.sum_univ_five, hc]
      simp only [Matrix.cons_val]
      linear_combination σ * s
    · fin_cases i
      exacts [Set.mem_insert _ _, pr _ _, pr _ _, pr _ _, pr _ _]
  convert mem using 1
  funext a
  obtain ⟨i, rfl⟩ := π.surjective a
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_five, hc, hz]
  simp only [Matrix.cons_val, WA, mem_insert, mem_singleton, π.injective.eq_iff]
  fin_cases i <;> simp <;>
    first
    | linear_combination (-2 / 3 : ℝ) * σ * s
    | linear_combination (-4 / 3 : ℝ) * σ * s

/-- the inequalities describe the class `𝒲(H)` -/
theorem Wt.weight {H : Finset L} {w : L → ℝ} (h : Wt H w) : Weight H w := by
  rcases Nat.lt_or_ge H.card 4 with hc | hc
  · refine Wt.extreme (P := Weight H) (by omega) (fun w w' h0 hle => Weight.low h0 hle)
      (fun w w' t t0 t1 h h' => Weight.mix w w' t t0 t1 h h') (Weight.one H)
      (fun A hA hn hA2 => Weight.WA hA ?_ (by omega)) h
    rw [← card_pos] at hn ⊢; omega
  obtain rfl : H = univ := eq_univ_of_card H (le_antisymm (card_le_univ H) (by simpa using hc))
  obtain ⟨h0, σ, β, s0, s1, b, -, s, le⟩ := h
  rcases s0.eq_or_lt with e | sp
  · refine Weight.low h0 (fun a => ?_) (Weight.one _)
    have := le a; have := (b a).2; rw [← e] at *; linarith
  set γ : L → ℝ := fun a => β a / σ with hγ
  have e : ∀ a, β a = σ * γ a := fun a => by rw [hγ]; field_simp
  have γ0 : ∀ a, 0 ≤ γ a := fun a => div_nonneg (b a).1 s0
  have γ1 : ∀ a, γ a ≤ 1 := fun a => (div_le_one sp).2 (b a).2
  have γs : ∑ a, γ a ≤ 2 := by
    rw [hγ, ← sum_div, div_le_iff₀ sp]; exact s
  set θ : ℝ := (2 - ∑ a, γ a) / (4 - ∑ a, γ a) with hθ
  have θ0 : 0 ≤ θ := div_nonneg (by linarith) (by linarith)
  have θ1 : θ ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  refine ⟨h0, _, hull_univ (g := fun a => γ a + θ * (1 - γ a)) (fun a => ?_) (fun a => ?_) ?_ s0 s1,
    fun a => (le a).trans ?_⟩
  · have := mul_le_mul_of_nonneg_right θ1 (sub_nonneg.2 (γ1 a)); linarith
  · exact add_nonneg (γ0 a) (mul_nonneg θ0 (sub_nonneg.2 (γ1 a)))
  · rw [sum_add_distrib, ← mul_sum, sum_sub_distrib]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have : (4 : ℝ) - ∑ a, γ a ≠ 0 := by linarith
    rw [hθ]; push_cast; field_simp; ring
  · rw [e a]
    have := mul_nonneg s0 (mul_nonneg θ0 (sub_nonneg.2 (γ1 a)))
    linarith

end
end Cactus
