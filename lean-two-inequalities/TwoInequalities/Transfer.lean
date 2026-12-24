module

public import TwoInequalities.Cycle
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# The transfer principle

A linear combination of matching sums is affine in the links of one row. So we can replace the links
of one row after the other by an extreme point, without raising the value. In the end every row has
links to at most two others.
-/

@[expose] public section

namespace TwoInequalities

open Finset Function
open scoped Classical

/-- The matching sum without free labels. -/
local notation "μ" => matchingSum fun _ ↦ 2

variable {R : Type*} [Fintype R]

/-! ### Extreme points for one row -/

/-- Move mass from `b` to `a` until one of the two entries reaches its bound. -/
theorem exists_shift {T y K : R → ℝ} (h0 : ∀ c, 0 ≤ y c) (hT : ∀ c, y c ≤ T c) {a b : R}
    (hab : a ≠ b) (ha : 0 < y a ∧ y a < T a) (hb : 0 < y b ∧ y b < T b) (hK : K a ≤ K b) :
    ∃ y' : R → ℝ, (∀ c, 0 ≤ y' c) ∧ (∀ c, y' c ≤ T c) ∧ ∑ c, y' c = ∑ c, y c ∧
      ∑ c, K c * y' c ≤ ∑ c, K c * y c ∧
      #{c | 0 < y' c ∧ y' c < T c} < #{c | 0 < y c ∧ y c < T c} := by
  set s := min (T a - y a) (y b) with hs
  have hs0 : 0 < s := lt_min (by linarith) hb.1
  have hsa : s ≤ T a - y a := min_le_left _ _
  have hsb : s ≤ y b := min_le_right _ _
  let y' : R → ℝ := fun c ↦ y c + ((if c = a then s else 0) - if c = b then s else 0)
  have ya : y' a = y a + s := by simp [y', hab]
  have yb : y' b = y b - s := by simp [y', hab.symm, sub_eq_add_neg]
  have yc : ∀ c, c ≠ a → c ≠ b → y' c = y c := fun c h1 h2 ↦ by simp [y', h1, h2]
  refine ⟨y', fun c ↦ ?_, fun c ↦ ?_, ?_, ?_, ?_⟩
  · by_cases h1 : c = a
    · rw [h1, ya]
      linarith [h0 a]
    by_cases h2 : c = b
    · rw [h2, yb]
      linarith
    rw [yc c h1 h2]
    exact h0 c
  · by_cases h1 : c = a
    · rw [h1, ya]
      linarith
    by_cases h2 : c = b
    · rw [h2, yb]
      linarith
    rw [yc c h1 h2]
    exact hT c
  · simp [y', sum_add_distrib]
  · have : ∑ c, K c * y' c = ∑ c, K c * y c + (K a - K b) * s := by
      simp only [y', mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, mul_ite, mul_zero,
        sum_ite_eq', mem_univ, ite_true]
      ring
    rw [this]
    nlinarith
  · refine card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun c hc ↦ ?_, fun h ↦ ?_⟩)
    · rw [mem_filter] at hc ⊢
      by_cases h1 : c = a
      · exact ⟨mem_univ c, h1 ▸ ha⟩
      by_cases h2 : c = b
      · exact ⟨mem_univ c, h2 ▸ hb⟩
      rwa [yc c h1 h2] at hc
    · have h1 := (mem_filter.mp (h.symm ▸ mem_filter.mpr ⟨mem_univ a, ha⟩)).2.2
      have h2 := (mem_filter.mp (h.symm ▸ mem_filter.mpr ⟨mem_univ b, hb⟩)).2.1
      rw [ya] at h1
      rw [yb] at h2
      rcases min_choice (T a - y a) (y b) with h3 | h3 <;> rw [← hs] at h3 <;> linarith

/-- A linear function on `0 ≤ y ≤ T`, `∑ y ≤ 2` has a least value at a point with at most two
positive entries, if every `T c` is `0` or at least `1`. -/
theorem exists_few {T : R → ℝ} (hT1 : ∀ c, T c = 0 ∨ 1 ≤ T c) (K : R → ℝ) {y : R → ℝ}
    (h0 : ∀ c, 0 ≤ y c) (hT : ∀ c, y c ≤ T c) (h2 : ∑ c, y c ≤ 2) :
    ∃ y' : R → ℝ, (∀ c, 0 ≤ y' c) ∧ (∀ c, y' c ≤ T c) ∧ ∑ c, y' c ≤ 2 ∧
      ∑ c, K c * y' c ≤ ∑ c, K c * y c ∧ #{c | y' c ≠ 0} ≤ 2 := by
  induction hn : #{c | 0 < y c ∧ y c < T c} using Nat.strong_induction_on generalizing y with
  | _ n ih =>
    subst hn
    by_cases hcard : #{c | y c ≠ 0} ≤ 2
    · exact ⟨y, h0, hT, h2, le_rfl, hcard⟩
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := two_lt_card.mp (not_le.mp hcard)
    have pos : ∀ c, c ∈ ({c | y c ≠ 0} : Finset R) → 0 < y c := fun c hc ↦
      lt_of_le_of_ne (h0 c) (mem_filter.mp hc).2.symm
    have ha := pos a ha
    have hb := pos b hb
    have hc := pos c hc
    have h3 : y a + y b + y c ≤ 2 := by
      refine le_trans (le_of_eq ?_) ((sum_le_sum_of_subset_of_nonneg (subset_univ {a, b, c})
        fun c _ _ ↦ h0 c).trans h2)
      rw [sum_insert (by simp [hab, hac]), sum_pair hbc, add_assoc]
    -- Two of the three entries are strictly between `0` and `T`.
    have full : ∀ c, 0 < y c → ¬ y c < T c → 1 ≤ y c := fun c hc h ↦ by
      have := le_antisymm (hT c) (not_lt.mp h)
      rcases hT1 c with h4 | h4 <;> linarith
    have key : ∃ p q, p ≠ q ∧ (0 < y p ∧ y p < T p) ∧ 0 < y q ∧ y q < T q := by
      by_cases ha' : y a < T a <;> by_cases hb' : y b < T b
      · exact ⟨a, b, hab, ⟨ha, ha'⟩, hb, hb'⟩
      · refine ⟨a, c, hac, ⟨ha, ha'⟩, hc, not_not.mp fun hc' ↦ ?_⟩
        linarith [full b hb hb', full c hc hc']
      · refine ⟨b, c, hbc, ⟨hb, hb'⟩, hc, not_not.mp fun hc' ↦ ?_⟩
        linarith [full a ha ha', full c hc hc']
      · linarith [full a ha ha', full b hb hb']
    obtain ⟨p, q, hpq, hp, hq⟩ := key
    obtain ⟨y', h4, h5, h6, h7, h8⟩ : ∃ y' : R → ℝ, (∀ c, 0 ≤ y' c) ∧ (∀ c, y' c ≤ T c) ∧
        ∑ c, y' c = ∑ c, y c ∧ ∑ c, K c * y' c ≤ ∑ c, K c * y c ∧
        #{c | 0 < y' c ∧ y' c < T c} < #{c | 0 < y c ∧ y c < T c} := by
      rcases le_total (K p) (K q) with hK | hK
      exacts [exists_shift h0 hT hpq hp hq hK, exists_shift h0 hT hpq.symm hq hp hK]
    obtain ⟨y'', h⟩ := ih _ h8 h4 h5 (h6.trans_le h2) rfl
    exact ⟨y'', h.1, h.2.1, h.2.2.1, h.2.2.2.1.trans h7, h.2.2.2.2⟩

/-! ### The move of a row -/

/-- `x b c` is the mass of the part of row `b` with links to row `c`, and `e b c` the link mass. -/
structure State (x e : R → R → ℝ) : Prop where
  symm : ∀ b c, e b c = e c b
  nonneg : ∀ b c, 0 ≤ e b c
  part_nonneg : ∀ b c, 0 ≤ x b c
  part_self : ∀ b, x b b = 0
  mass : ∀ b, ∑ c, x b c ≤ 2
  le_part : ∀ b c, e b c ≤ x b c
  le_mul : ∀ b c, e b c ≤ x b c * x c b

/-- A linear combination of the matching sums of all sets of rows. -/
noncomputable def combination (α : Finset R → ℝ) (e : R → R → ℝ) : ℝ :=
  ∑ A, α A * μ e A

/-- The combination is affine in the links of the row `b`. -/
theorem exists_affine (α : Finset R → ℝ) {e : R → R → ℝ} (symm : ∀ b c, e b c = e c b) (b : R) :
    ∃ (k : ℝ) (K : R → ℝ), ∀ e' : R → R → ℝ, (∀ c d, e' c d = e' d c) →
      (∀ c d, c ≠ b → d ≠ b → e' c d = e c d) →
      combination α e' = k + ∑ c, K c * e' b c := by
  refine ⟨∑ A, α A * if b ∈ A then 2 * μ e (A.erase b) else μ e A,
    fun c ↦ -∑ A, α A * if b ∈ A ∧ c ∈ A.erase b then μ e ((A.erase b).erase c) else 0,
    fun e' symm' h ↦ ?_⟩
  have hoff : ∀ A : Finset R, b ∉ A → μ e' A = μ e A := fun A hA ↦
    matchingSum_congr symm' symm fun c hc d hd ↦
      h c d (ne_of_mem_of_not_mem hc hA) (ne_of_mem_of_not_mem hd hA)
  simp only [neg_mul, sum_neg_distrib, sum_mul]
  rw [sum_comm, ← sub_eq_add_neg, ← sum_sub_distrib, combination]
  refine sum_congr rfl fun A _ ↦ ?_
  by_cases hb : b ∈ A
  · rw [matchingSum_eq symm' hb, expansion, ite_eq_left hb, hoff _ (notMem_erase b A), mul_sub,
      mul_sum]
    congr 1
    rw [← sum_subset (subset_univ (A.erase b)) fun c _ hc ↦ by simp [hc]]
    refine sum_congr rfl fun c hc ↦ ?_
    rw [ite_eq_left ⟨hb, hc⟩, hoff _ fun h ↦ notMem_erase b A (mem_of_mem_erase h)]
    ring
  · simp [hb, hoff A hb]

/-- Change the links of the row `b`, so that it has links to at most two others. -/
theorem State.move {x e : R → R → ℝ} (h : State x e) (α : Finset R → ℝ) (b : R) :
    ∃ x' e' : R → R → ℝ, State x' e' ∧ combination α e' ≤ combination α e ∧
      (∀ c, c ≠ b → x' c = x c) ∧ #{c | x' b c ≠ 0} ≤ 2 := by
  obtain ⟨k, K, hK⟩ := exists_affine α h.symm b
  let u : R → ℝ := fun c ↦ min (x c b) 1
  let T : R → ℝ := fun c ↦ if x c b = 0 then 0 else max (x c b) 1
  have hu0 : ∀ c, 0 ≤ u c := fun c ↦ le_min (h.part_nonneg c b) zero_le_one
  have hu1 : ∀ c, u c ≤ 1 := fun c ↦ min_le_right _ _
  have hux : ∀ c, u c ≤ x c b := fun c ↦ min_le_left _ _
  have huT : ∀ c, u c * T c = x c b := by
    intro c
    by_cases h0 : x c b = 0
    · simp [T, h0]
    · simp [T, u, h0, min_mul_max]
  have hpos : ∀ c, x c b ≠ 0 → 0 < u c := fun c hc ↦
    lt_min (lt_of_le_of_ne (h.part_nonneg c b) hc.symm) one_pos
  have hT1 : ∀ c, T c = 0 ∨ 1 ≤ T c := by
    intro c
    by_cases h0 : x c b = 0
    · exact Or.inl (ite_eq_left h0)
    · exact Or.inr ((le_max_right _ _).trans_eq (ite_eq_right h0).symm)
  -- The old links have the form `u c * y c`.
  have hy : ∀ c, ∃ y, 0 ≤ y ∧ y ≤ T c ∧ y ≤ x b c ∧ u c * y = e b c := by
    intro c
    by_cases h0 : x c b = 0
    · refine ⟨0, le_rfl, by simp [T, h0], h.part_nonneg b c, ?_⟩
      have := h.le_part c b
      rw [mul_zero, h.symm]
      linarith [h.nonneg c b]
    have hu := hpos c h0
    refine ⟨e b c / u c, div_nonneg (h.nonneg b c) hu.le, ?_, ?_, mul_div_cancel₀ _ hu.ne'⟩
    · rw [div_le_iff₀ hu, mul_comm, huT, h.symm]
      exact h.le_part c b
    · rw [div_le_iff₀ hu]
      change _ ≤ x b c * min (x c b) 1
      rw [mul_min_of_nonneg _ _ (h.part_nonneg b c), mul_one]
      exact le_min (h.le_mul b c) (h.le_part b c)
  choose y hy0 hyT hyx hye using hy
  obtain ⟨y', h0, hT, h2, hle, hfew⟩ := exists_few hT1 (fun c ↦ K c * u c) hy0 hyT
    ((sum_le_sum fun c _ ↦ hyx c).trans (h.mass b))
  have hyb : y' b = 0 := le_antisymm (by simpa [T, h.part_self b] using hT b) (h0 b)
  let e' : R → R → ℝ := fun c d ↦ if c = b then u d * y' d else if d = b then u c * y' c else e c d
  have he'b : ∀ c, e' b c = u c * y' c := fun c ↦ ite_eq_left rfl
  have he'b' : ∀ c, e' c b = u c * y' c := by
    intro c
    by_cases hc : c = b
    · rw [hc, he'b]
    · simp [e', hc]
  have he' : ∀ c d, c ≠ b → d ≠ b → e' c d = e c d := fun c d hc hd ↦ by simp [e', hc, hd]
  have symm' : ∀ c d, e' c d = e' d c := by
    intro c d
    by_cases hc : c = b
    · rw [hc, he'b, he'b']
    by_cases hd : d = b
    · rw [hd, he'b, he'b']
    rw [he' c d hc hd, he' d c hd hc, h.symm]
  have hx' : ∀ c, c ≠ b → update x b y' c = x c := fun c hc ↦ update_of_ne hc _ _
  have h4 : ∀ c, u c * y' c ≤ x c b := fun c ↦
    (mul_le_mul_of_nonneg_left (hT c) (hu0 c)).trans_eq (huT c)
  have h5 : ∀ c, u c * y' c ≤ x c b * y' c := fun c ↦ mul_le_mul_of_nonneg_right (hux c) (h0 c)
  refine ⟨update x b y', e', ⟨symm', ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, hx', ?_⟩
  · intro c d
    by_cases hc : c = b
    · rw [hc, he'b]
      exact mul_nonneg (hu0 d) (h0 d)
    by_cases hd : d = b
    · rw [hd, he'b']
      exact mul_nonneg (hu0 c) (h0 c)
    rw [he' c d hc hd]
    exact h.nonneg c d
  · intro c d
    by_cases hc : c = b
    · rw [hc, update_self]
      exact h0 d
    · rw [hx' c hc]
      exact h.part_nonneg c d
  · intro c
    by_cases hc : c = b
    · rw [hc, update_self, hyb]
    · rw [hx' c hc, h.part_self]
  · intro c
    by_cases hc : c = b
    · rwa [hc, update_self]
    · rw [hx' c hc]
      exact h.mass c
  · intro c d
    by_cases hc : c = b
    · rw [hc, he'b, update_self]
      exact mul_le_of_le_one_left (h0 d) (hu1 d)
    rw [hx' c hc]
    by_cases hd : d = b
    · rw [hd, he'b']
      exact h4 c
    · rw [he' c d hc hd]
      exact h.le_part c d
  · intro c d
    by_cases hc : c = b
    · subst hc
      by_cases hd : d = c
      · rw [hd, he'b, hyb, mul_zero]
        exact mul_self_nonneg _
      · rw [he'b, update_self, hx' d hd, mul_comm (y' d)]
        exact h5 d
    rw [hx' c hc]
    by_cases hd : d = b
    · rw [hd, he'b', update_self]
      exact h5 c
    · rw [he' c d hc hd, hx' d hd]
      exact h.le_mul c d
  · rw [hK e' symm' he', hK e h.symm fun _ _ _ _ ↦ rfl]
    simp only [he'b, ← hye, ← mul_assoc]
    linarith
  · rwa [update_self]

/-- **The transfer principle.** The combination is not smaller than for some array in which every
row has links to at most two others. -/
theorem State.exists_thin {x e : R → R → ℝ} (h : State x e) (α : Finset R → ℝ) :
    ∃ e' : R → R → ℝ, Thin e' univ ∧ combination α e' ≤ combination α e := by
  have key : ∀ B : Finset R, ∃ x' e' : R → R → ℝ, State x' e' ∧
      combination α e' ≤ combination α e ∧ ∀ b ∈ B, #{c | x' b c ≠ 0} ≤ 2 := by
    intro B
    induction B using Finset.induction_on with
    | empty => exact ⟨x, e, h, le_rfl, by simp⟩
    | insert b B hb ih =>
      obtain ⟨x₁, e₁, h1, h2, h3⟩ := ih
      obtain ⟨x₂, e₂, h4, h5, h6, h7⟩ := h1.move α b
      refine ⟨x₂, e₂, h4, h5.trans h2, fun c hc ↦ ?_⟩
      by_cases hcb : c = b
      · rwa [hcb]
      · rw [h6 c hcb]
        exact h3 c (mem_of_mem_insert_of_ne hc hcb)
  obtain ⟨x', e', h1, h2, h3⟩ := key univ
  refine ⟨e', ⟨h1.symm, h1.nonneg, fun b _ ↦ ?_, fun b _ ↦ ?_⟩, h2⟩
  · exact (sum_le_sum fun c _ ↦ h1.le_part b c).trans ((sum_le_sum_of_subset_of_nonneg
      (subset_univ _) fun c _ _ ↦ h1.part_nonneg b c).trans (h1.mass b))
  · refine (card_le_card fun c hc ↦ ?_).trans (h3 b (mem_univ b))
    rw [mem_filter] at hc ⊢
    refine ⟨mem_univ c, fun h0 ↦ hc.2 (le_antisymm ?_ (h1.nonneg b c))⟩
    exact h0 ▸ h1.le_part b c

end TwoInequalities
