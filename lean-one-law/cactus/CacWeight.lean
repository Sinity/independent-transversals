import Mathlib

/-!
# Weights on a row of four labels

`Wt H w` is the class 𝒲(H) of the paper in the coordinates of the proof of Lemma 6.5 there: `σ` is
the total weight of the functions `W_A` in the convex combination and `β a` that of the `W_A` with
`a ∈ A`. `wt_of_convexHull` shows that it contains the class defined by convex combinations.
-/

namespace Cactus
open Finset
noncomputable section

abbrev L := Fin 4

/-- nonnegative functions on a row that are at most a mixture of `1` and the weights
"4/3 on `A`, 2/3 off `A`", `A ⊆ H`, `|A| ≤ 2` -/
def Wt (H : Finset L) (w : L → ℝ) : Prop :=
  (∀ a, 0 ≤ w a) ∧ ∃ (σ : ℝ) (β : L → ℝ), 0 ≤ σ ∧ σ ≤ 1 ∧ (∀ a, 0 ≤ β a ∧ β a ≤ σ) ∧
    (∀ a, a ∉ H → β a = 0) ∧ ∑ a, β a ≤ 2 * σ ∧ ∀ a, w a ≤ 1 - σ / 3 + 2 / 3 * β a

lemma Wt.nonneg {H : Finset L} {w : L → ℝ} (h : Wt H w) (a : L) : 0 ≤ w a := h.1 a

lemma Wt.mono {H H' : Finset L} {w : L → ℝ} (h : Wt H w) (hH : H ⊆ H') : Wt H' w := by
  obtain ⟨h0, σ, β, s0, s1, b, z, s, le⟩ := h
  exact ⟨h0, σ, β, s0, s1, b, fun a ha => z a fun h => ha (hH h), s, le⟩

lemma Wt.anti {H : Finset L} {w w' : L → ℝ} (h : Wt H w) (h0 : ∀ a, 0 ≤ w' a)
    (hle : ∀ a, w' a ≤ w a) : Wt H w' := by
  obtain ⟨_, σ, β, s0, s1, b, z, s, le⟩ := h
  exact ⟨h0, σ, β, s0, s1, b, z, s, fun a => (hle a).trans (le a)⟩

lemma Wt.of_le_one (H : Finset L) {w : L → ℝ} (h0 : ∀ a, 0 ≤ w a) (h1 : ∀ a, w a ≤ 1) :
    Wt H w :=
  ⟨h0, 0, fun _ => 0, le_rfl, zero_le_one, fun _ => ⟨le_rfl, le_rfl⟩, fun _ _ => rfl, by simp,
    fun a => by simpa using h1 a⟩

lemma Wt.one (H : Finset L) : Wt H (fun _ => 1) :=
  Wt.of_le_one H (fun _ => zero_le_one) fun _ => le_rfl

/-- (18) of the paper, first half -/
lemma Wt.mul {H H' : Finset L} {w w' : L → ℝ} (h : Wt H w) (h' : Wt H' w')
    (hd : Disjoint H H') : Wt (H ∪ H') (fun a => w a * w' a) := by
  obtain ⟨h0, σ, β, s0, s1, b, z, s, le⟩ := h
  obtain ⟨h0', σ', β', s0', s1', b', z', s', le'⟩ := h'
  refine ⟨fun a => mul_nonneg (h0 a) (h0' a), (1 - σ) * σ' + (1 - σ') * σ,
    fun a => (1 - σ) * β' a + (1 - σ') * β a, ?_, ?_, fun a => ⟨?_, ?_⟩, fun a ha => ?_, ?_,
    fun a => ?_⟩
  · nlinarith
  · nlinarith
  · have := (b a).1; have := (b' a).1
    nlinarith [mul_nonneg (sub_nonneg.2 s1) (b' a).1, mul_nonneg (sub_nonneg.2 s1') (b a).1]
  · have := mul_le_mul_of_nonneg_left (b' a).2 (sub_nonneg.2 s1)
    have := mul_le_mul_of_nonneg_left (b a).2 (sub_nonneg.2 s1')
    linarith
  · rw [mem_union, not_or] at ha
    beta_reduce; rw [z a ha.1, z' a ha.2]; ring
  · rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    have := mul_le_mul_of_nonneg_left s' (sub_nonneg.2 s1)
    have := mul_le_mul_of_nonneg_left s (sub_nonneg.2 s1')
    linarith
  · have hm : w a * w' a ≤ (1 - σ / 3 + 2 / 3 * β a) * (1 - σ' / 3 + 2 / 3 * β' a) :=
      mul_le_mul (le a) (le' a) (h0' a) (by have := (b a).1; linarith)
    refine hm.trans ?_
    have hz : β a = 0 ∨ β' a = 0 := by
      by_cases ha : a ∈ H
      · exact Or.inr (z' a (disjoint_left.1 hd ha))
      · exact Or.inl (z a ha)
    rcases hz with e | e
    · rw [e]
      nlinarith [mul_nonneg s0 s0', mul_nonneg s0 (b' a).1,
        mul_le_mul_of_nonneg_left (b' a).2 s0]
    · rw [e]
      nlinarith [mul_nonneg s0 s0', mul_nonneg s0' (b a).1,
        mul_le_mul_of_nonneg_left (b a).2 s0']

/-- (18) of the paper, second half -/
lemma Wt.sum_le {H : Finset L} {w : L → ℝ} (h : Wt H w) : ∑ a, w a ≤ 4 := by
  obtain ⟨_, σ, β, _, _, _, _, s, le⟩ := h
  calc ∑ a, w a ≤ ∑ a : L, (1 - σ / 3 + 2 / 3 * β a) := sum_le_sum fun a _ => le a
    _ = 4 - 4 * σ / 3 + 2 / 3 * ∑ a, β a := by
        rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring
    _ ≤ 4 := by linarith

lemma Wt.mix {H : Finset L} {w w' : L → ℝ} (h : Wt H w) (h' : Wt H w') {t : ℝ} (t0 : 0 ≤ t)
    (t1 : t ≤ 1) : Wt H (fun a => t * w a + (1 - t) * w' a) := by
  obtain ⟨h0, σ, β, s0, s1, b, z, s, le⟩ := h
  obtain ⟨h0', σ', β', s0', s1', b', z', s', le'⟩ := h'
  have t1' : 0 ≤ 1 - t := by linarith
  refine ⟨fun a => add_nonneg (mul_nonneg t0 (h0 a)) (mul_nonneg t1' (h0' a)),
    t * σ + (1 - t) * σ', fun a => t * β a + (1 - t) * β' a, by positivity, by nlinarith,
    fun a => ⟨?_, ?_⟩, fun a ha => ?_, ?_, fun a => ?_⟩
  · exact add_nonneg (mul_nonneg t0 (b a).1) (mul_nonneg t1' (b' a).1)
  · exact add_le_add (mul_le_mul_of_nonneg_left (b a).2 t0)
      (mul_le_mul_of_nonneg_left (b' a).2 t1')
  · beta_reduce; rw [z a ha, z' a ha]; ring
  · rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    have := mul_le_mul_of_nonneg_left s t0
    have := mul_le_mul_of_nonneg_left s' t1'
    linarith
  · have := mul_le_mul_of_nonneg_left (le a) t0
    have := mul_le_mul_of_nonneg_left (le' a) t1'
    linarith

/-- the weight 4/3 on `A` and 2/3 elsewhere -/
def WA (A : Finset L) (a : L) : ℝ := if a ∈ A then 4 / 3 else 2 / 3

lemma wt_WA {H A : Finset L} (hA : A ⊆ H) (hc : A.card ≤ 2) : Wt H (WA A) := by
  refine ⟨fun a => by unfold WA; split_ifs <;> norm_num, 1, fun a => if a ∈ A then 1 else 0,
    zero_le_one, le_rfl, fun a => by beta_reduce; split_ifs <;> norm_num,
    fun a ha => ite_eq_right fun h => ha (hA h), ?_,
    fun a => by unfold WA; beta_reduce; split_ifs <;> norm_num⟩
  rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_one, mul_one]
  exact_mod_cast hc

/-- Lemma 6.5 of the paper, the direction used by the certificate: a value of `σ` that satisfies the
three conditions is enough. -/
lemma wt_of_sigma {D : Finset L} {w : L → ℝ} (h0 : ∀ a, 0 ≤ w a) (σ : ℝ) (s0 : 0 ≤ σ)
    (s1 : σ ≤ 1) (off : ∀ a, a ∉ D → w a ≤ 1 - σ / 3) (on : ∀ a ∈ D, 3 * (w a - 1) ≤ σ)
    (sum : ∑ a ∈ D, max 0 ((3 * (w a - 1) + σ) / 2) ≤ 2 * σ) : Wt D w := by
  refine ⟨h0, σ, fun a => if a ∈ D then max 0 ((3 * (w a - 1) + σ) / 2) else 0, s0, s1,
    fun a => ?_, fun a ha => ite_eq_right ha, by rw [sum_ite_mem, univ_inter]; exact sum, fun a => ?_⟩
  · beta_reduce
    by_cases ha : a ∈ D
    · rw [ite_eq_left ha]
      exact ⟨le_max_left _ _, max_le s0 (by linarith [on a ha])⟩
    · rw [ite_eq_right ha]; exact ⟨le_rfl, s0⟩
  · beta_reduce
    by_cases ha : a ∈ D
    · rw [ite_eq_left ha]
      linarith [le_max_right 0 ((3 * (w a - 1) + σ) / 2)]
    · rw [ite_eq_right ha]
      linarith [off a ha]

/-- the generators of the class in the text -/
def gens (H : Finset L) : Set (L → ℝ) :=
  insert (fun _ => 1) {w | ∃ A : Finset L, A ⊆ H ∧ A.Nonempty ∧ A.card ≤ 2 ∧ w = WA A}

/-- the class 𝒲(H) of the paper, by convex combinations -/
def Weight (H : Finset L) (w : L → ℝ) : Prop :=
  (∀ a, 0 ≤ w a) ∧ ∃ c ∈ convexHull ℝ (gens H), ∀ a, w a ≤ c a

lemma Weight.wt {H : Finset L} {w : L → ℝ} (h : Weight H w) : Wt H w := by
  obtain ⟨h0, c, hc, hle⟩ := h
  have key : convexHull ℝ (gens H) ⊆ {w | Wt H w} := by
    refine convexHull_min ?_ ?_
    · rintro w (rfl | ⟨A, hA, _, hc, rfl⟩)
      · exact Wt.one H
      · exact wt_WA hA hc
    · intro x hx y hy s t s0 t0 st
      have e : t = 1 - s := by linarith
      subst e
      have := Wt.mix hx hy s0 (by linarith)
      exact this
  exact (key hc).anti h0 hle

/-- With at most three hosts every property that is inherited by smaller weights and by mixtures
holds for all weights, if it holds for `1` and for the largest `W_A`. -/
lemma Wt.extreme {H : Finset L} (hc : H.card ≤ 3) {P : (L → ℝ) → Prop}
    (lower : ∀ w w' : L → ℝ, (∀ a, 0 ≤ w a) → (∀ a, w a ≤ w' a) → P w' → P w)
    (mix : ∀ (w w' : L → ℝ) (t : ℝ), 0 ≤ t → t ≤ 1 → P w → P w' →
      P (fun a => t * w a + (1 - t) * w' a))
    (h1 : P fun _ => 1) (hA : ∀ A ⊆ H, H.Nonempty → A.card = min 2 H.card → P (WA A))
    {w : L → ℝ} (h : Wt H w) : P w := by
  obtain ⟨h0, σ, β, s0, s1, b, z, s, le⟩ := h
  -- it is enough to dominate the part with `σ`
  have red : ∀ u : L → ℝ, P u → (∀ a, σ * (2 / 3) + 2 / 3 * β a ≤ σ * u a) → P w := by
    intro u hu hle
    refine lower w _ h0 (fun a => ?_) (mix u _ σ s0 s1 hu h1)
    have := le a; have := hle a
    linarith
  rcases Nat.lt_or_ge H.card 3 with h3 | h3
  · rcases H.eq_empty_or_nonempty with rfl | hne
    · refine red _ h1 fun a => ?_
      rw [z a (notMem_empty a)]; linarith
    · refine red _ (hA H subset_rfl hne (by omega)) fun a => ?_
      by_cases ha : a ∈ H
      · simp only [WA, ha, ite_true]; have := (b a).2; linarith
      · simp only [WA, ha, ite_false, z a ha]; linarith
  · have h3 : H.card = 3 := le_antisymm hc h3
    obtain ⟨x, y, v, hxy, hxv, hyv, rfl⟩ := card_eq_three.1 h3
    have hne : ({x, y, v} : Finset L).Nonempty := ⟨x, by simp⟩
    have p1 := hA {x, y} (by intro a; simp only [mem_insert, mem_singleton]; tauto) hne
      (by rw [h3, card_pair hxy]; rfl)
    have p2 := hA {x, v} (by intro a; simp only [mem_insert, mem_singleton]; tauto) hne
      (by rw [h3, card_pair hxv]; rfl)
    have p3 := hA {y, v} (by intro a; simp only [mem_insert, mem_singleton]; tauto) hne
      (by rw [h3, card_pair hyv]; rfl)
    have hs : β x + β y + β v ≤ 2 * σ := by
      refine le_trans (le_of_eq ?_) s
      rw [← sum_subset (subset_univ ({x, y, v} : Finset L)) fun a _ ha => z a ha,
        sum_insert (by simp [hxy, hxv]), sum_insert (by simp [hyv]), sum_singleton]
      ring
    rcases s0.eq_or_lt with e | sp
    · refine red _ h1 fun a => ?_
      have := (b a).2; rw [← e] at this ⊢; linarith
    -- normalised values
    set g : L → ℝ := fun a => β a / σ with hg
    have gb : ∀ a, 0 ≤ g a ∧ g a ≤ 1 := fun a =>
      ⟨div_nonneg (b a).1 s0, (div_le_one sp).2 (b a).2⟩
    have gβ : ∀ a, β a = σ * g a := fun a => by rw [hg]; field_simp
    have gs : g x + g y + g v ≤ 2 := by
      have : σ * (g x + g y + g v) ≤ σ * 2 := by
        rw [mul_add, mul_add, ← gβ, ← gβ, ← gβ]; linarith
      exact le_of_mul_le_mul_left this sp
    obtain ⟨r, r0, r1, hr⟩ : ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ g v * r = min (1 - g y) (g v) := by
      have m0 : 0 ≤ min (1 - g y) (g v) := le_min (by linarith [(gb y).2]) (gb v).1
      rcases (gb v).1.eq_or_lt with e | hv
      · refine ⟨0, le_rfl, zero_le_one, ?_⟩
        rw [← e] at m0 ⊢
        rw [zero_mul]; exact le_antisymm m0 (min_le_right _ _)
      · exact ⟨min (1 - g y) (g v) / g v, div_nonneg m0 hv.le,
          (div_le_one hv).2 (min_le_right _ _), by field_simp⟩
    have m1 : min (1 - g y) (g v) ≤ 1 - g y := min_le_left _ _
    have m2 : min (1 - g y) (g v) ≤ g v := min_le_right _ _
    have m3 : g x ≤ 1 - g v + min (1 - g y) (g v) := by
      rcases min_choice (1 - g y) (g v) with e | e <;> rw [e]
      · linarith
      · linarith [(gb x).2]
    have pm := mix _ _ (1 - g v) (by linarith [(gb v).2]) (by linarith [(gb v).1]) p1
      (mix _ _ r r0 r1 p2 p3)
    refine red _ pm fun a => ?_
    rw [gβ a]
    have key : 2 / 3 + 2 / 3 * g a ≤ (1 - g v) * WA {x, y} a
        + (1 - (1 - g v)) * (r * WA {x, v} a + (1 - r) * WA {y, v} a) := by
      have e : (1 - (1 - g v)) * (r * WA {x, v} a + (1 - r) * WA {y, v} a)
          = min (1 - g y) (g v) * WA {x, v} a + (g v - min (1 - g y) (g v)) * WA {y, v} a := by
        rw [← hr]; ring
      rw [e]
      by_cases ax : a = x
      · subst ax; simp only [WA, mem_insert, mem_singleton, hxy, hxv, true_or, or_false, ite_true, ite_false]
        linarith
      by_cases ay : a = y
      · subst ay; simp only [WA, mem_insert, mem_singleton, hyv, Ne.symm hxy, or_true, true_or, or_false, ite_true, ite_false]
        linarith
      by_cases av : a = v
      · subst av; simp only [WA, mem_insert, mem_singleton, Ne.symm hxv, Ne.symm hyv, or_true, or_false, ite_true, ite_false]
        linarith
      · have : β a = 0 := z a (by simp [ax, ay, av])
        have : g a = 0 := by rw [hg]; simp [this]
        simp only [WA, mem_insert, mem_singleton, ax, ay, av, or_false, ite_false, this]
        linarith
    have := mul_le_mul_of_nonneg_left key s0
    linarith

end
end Cactus
