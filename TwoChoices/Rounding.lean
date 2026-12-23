module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Rounding

Every `e : E` has a finite set `rows e` and a number `t e` in `[0, 1]`, such that inside every set
`S` of rows the sum of the numbers is at most `#S`. We bound `∑ x, ∏ e ∈ hit x, (1 - t e)` from
below by its value for a function with the values `0` and `1`.

Take a minimiser, and among all minimisers one with the largest sum of squares. If `t + d` and
`t - d` were both allowed, where `d` changes one number, or two by opposite amounts, then both would
be minimisers, and one of them would have a larger sum of squares. A smallest set with equality that
contains a fractional `e` contains a second one, `f`, and every set with equality contains both or
neither. So such a `d` exists as long as some number is fractional.
-/

public section

namespace TwoChoices

open Finset Filter Topology

variable {E R X : Type*} [Fintype E] [DecidableEq R]

/-- The sum over all choices of the products of `1 - t e` over the `e` that are hit. -/
@[expose] noncomputable def value [Fintype X] (hit : X → Finset E) (t : E → ℝ) : ℝ :=
  ∑ x, ∏ e ∈ hit x, (1 - t e)

/-- The numbers are in `[0, 1]`, and inside every set of rows the sum is at most its size. -/
@[expose] def Allowed (rows : E → Finset R) (t : E → ℝ) : Prop :=
  (∀ e, 0 ≤ t e ∧ t e ≤ 1) ∧ ∀ S, ∑ e with rows e ⊆ S, t e ≤ #S

variable {rows : E → Finset R} {hit : X → Finset E} {p d : E → ℝ} {e f : E}

omit [Fintype E] in
/-- The function is concave in directions that change two numbers by opposite amounts. -/
private theorem prod_add_prod_le [DecidableEq E] (hp : ∀ g, p g ≤ 1)
    (hd : ∀ g, g ≠ e → g ≠ f → d g = 0) (hef : e ≠ f → d e * d f ≤ 0) (H : Finset E) :
    ∏ g ∈ H, (1 - (p g + d g)) + ∏ g ∈ H, (1 - (p g - d g)) ≤ 2 * ∏ g ∈ H, (1 - p g) := by
  have hconst : ∀ H' : Finset E, (∀ g ∈ H', d g = 0) →
      ∏ g ∈ H', (1 - (p g + d g)) = ∏ g ∈ H', (1 - p g) ∧
      ∏ g ∈ H', (1 - (p g - d g)) = ∏ g ∈ H', (1 - p g) := fun H' h ↦
    ⟨prod_congr rfl fun g hg ↦ by rw [h g hg, add_zero],
      prod_congr rfl fun g hg ↦ by rw [h g hg, sub_zero]⟩
  have hnonneg : ∀ H' : Finset E, 0 ≤ ∏ g ∈ H', (1 - p g) := fun H' ↦
    prod_nonneg fun g _ ↦ sub_nonneg.mpr (hp g)
  by_cases he : e ∈ H <;> by_cases hf : f ∈ H.erase e
  · obtain ⟨h1, h2⟩ := hconst ((H.erase e).erase f) fun g hg ↦
      hd g (ne_of_mem_erase (mem_of_mem_erase hg)) (ne_of_mem_erase hg)
    simp only [← mul_prod_erase H _ he, ← mul_prod_erase (H.erase e) _ hf, h1, h2]
    have h3 := mul_nonneg (hnonneg ((H.erase e).erase f))
      (neg_nonneg.mpr (hef (ne_of_mem_erase hf).symm))
    linarith
  · obtain ⟨h1, h2⟩ := hconst (H.erase e) fun g hg ↦
      hd g (ne_of_mem_erase hg) fun h ↦ hf (h ▸ hg)
    simp only [← mul_prod_erase H _ he, h1, h2]
    linarith
  · have hf' := mem_of_mem_erase hf
    obtain ⟨h1, h2⟩ := hconst (H.erase f) fun g hg ↦
      hd g (fun h ↦ he (h ▸ mem_of_mem_erase hg)) (ne_of_mem_erase hg)
    simp only [← mul_prod_erase H _ hf', h1, h2]
    linarith
  · obtain ⟨h1, h2⟩ := hconst H fun g hg ↦
      hd g (fun h ↦ he (h ▸ hg)) fun h ↦ hf (mem_erase.mpr ⟨fun h' ↦ he (h' ▸ h ▸ hg), h ▸ hg⟩)
    rw [h1, h2, two_mul]

/-- Small steps in the direction `d` are allowed, if `d` does not change the numbers `0` and `1` and
the sums over sets with equality. -/
private theorem eventually_allowed [Finite R] (hp : Allowed rows p)
    (hd : ∀ g, p g = 0 ∨ p g = 1 → d g = 0)
    (hS : ∀ S, ∑ g with rows g ⊆ S, p g = #S → ∑ g with rows g ⊆ S, d g = 0) :
    ∀ᶠ δ in 𝓝 (0 : ℝ), Allowed rows fun g ↦ p g + δ * d g := by
  have := Fintype.ofFinite R
  have hcont : ∀ a b : ℝ, Tendsto (fun δ ↦ a + δ * b) (𝓝 0) (𝓝 a) := fun a b ↦
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  refine (eventually_all.mpr fun g ↦ ?_).and (eventually_all.mpr fun S ↦ ?_)
  · obtain ⟨h0, h1⟩ := hp.1 g
    by_cases h : p g = 0 ∨ p g = 1
    · simp only [hd g h, mul_zero, add_zero]
      exact .of_forall fun _ ↦ ⟨h0, h1⟩
    · push Not at h
      filter_upwards [(hcont (p g) (d g)).eventually_const_le (h0.lt_of_ne h.1.symm),
        (hcont (p g) (d g)).eventually_le_const (h1.lt_of_ne h.2)] with δ h2 h3
      exact ⟨h2, h3⟩
  · simp only [sum_add_distrib, ← mul_sum]
    by_cases h : ∑ g with rows g ⊆ S, p g = #S
    · simp only [hS S h, mul_zero, add_zero]
      exact .of_forall fun _ ↦ hp.2 S
    · exact (hcont _ _).eventually_le_const ((hp.2 S).lt_of_ne h)

/-- Sets with equality are closed under intersection. -/
private theorem sum_inter_eq (hp : Allowed rows p) {S T : Finset R}
    (hS : ∑ g with rows g ⊆ S, p g = #S) (hT : ∑ g with rows g ⊆ T, p g = #T) :
    ∑ g with rows g ⊆ S ∩ T, p g = #(S ∩ T) := by
  have h : ∑ g with rows g ⊆ S, p g + ∑ g with rows g ⊆ T, p g
      ≤ ∑ g with rows g ⊆ S ∩ T, p g + ∑ g with rows g ⊆ S ∪ T, p g := by
    simp only [sum_filter, ← sum_add_distrib]
    refine sum_le_sum fun g _ ↦ ?_
    have h0 := (hp.1 g).1
    have h1 : rows g ⊆ S → rows g ⊆ S ∪ T := fun h ↦ h.trans subset_union_left
    have h2 : rows g ⊆ T → rows g ⊆ S ∪ T := fun h ↦ h.trans subset_union_right
    by_cases hgS : rows g ⊆ S <;> by_cases hgT : rows g ⊆ T
    · simp [subset_inter_iff, hgS, hgT, h1 hgS]
    · simp [subset_inter_iff, hgS, hgT, h1 hgS]
    · simp [subset_inter_iff, hgS, hgT, h2 hgT]
    · simp only [subset_inter_iff, hgS, hgT, false_and, ite_false]
      split_ifs <;> linarith
  have hcard : (#(S ∪ T) : ℝ) + #(S ∩ T) = #S + #T := by
    exact_mod_cast card_union_add_card_inter S T
  exact le_antisymm (hp.2 _) (by linarith [hp.2 (S ∪ T)])

/-- **Rounding.** A lower bound by a function with the values `0` and `1`. -/
theorem exists_indicator [Finite R] [Fintype X] {t : E → ℝ} (ht : Allowed rows t) :
    ∃ p : E → ℝ, Allowed rows p ∧ (∀ e, p e = 0 ∨ p e = 1) ∧ value hit p ≤ value hit t := by
  classical
  have := Fintype.ofFinite R
  -- A minimiser with the largest sum of squares.
  have hvalue : Continuous (value hit) := by unfold value; fun_prop
  have hclosed : IsClosed {t : E → ℝ | Allowed rows t} := by
    simp only [Allowed, Set.ofPred_and, Set.ofPred_forall]
    refine (isClosed_iInter fun e ↦ (isClosed_le (by fun_prop) (by fun_prop)).inter
      (isClosed_le (by fun_prop) (by fun_prop))).inter
        (isClosed_iInter fun S ↦ isClosed_le (by fun_prop) (by fun_prop))
  have hcompact : IsCompact {t : E → ℝ | Allowed rows t} :=
    (isCompact_Icc (a := (0 : E → ℝ)) (b := 1)).of_isClosed_subset hclosed fun s hs ↦
      ⟨fun e ↦ (hs.1 e).1, fun e ↦ (hs.1 e).2⟩
  obtain ⟨m, hm, hmin⟩ := hcompact.exists_isMinOn ⟨t, ht⟩ hvalue.continuousOn
  obtain ⟨p, ⟨hp, hpm⟩, hmax⟩ := (hcompact.inter_right
    (isClosed_le hvalue continuous_const : IsClosed {s | value hit s ≤ value hit m})).exists_isMaxOn
      ⟨m, hm, le_rfl⟩ (f := fun s ↦ ∑ e, s e ^ 2) (by fun_prop)
  refine ⟨p, hp, ?_, hpm.trans (hmin ht)⟩
  -- No direction is allowed both ways.
  have key : ∀ (e f : E) (d : E → ℝ), (∀ g, g ≠ e → g ≠ f → d g = 0) → (e ≠ f → d e * d f ≤ 0) →
      d e ≠ 0 → (∀ g, p g = 0 ∨ p g = 1 → d g = 0) →
      (∀ S, ∑ g with rows g ⊆ S, p g = #S → ∑ g with rows g ⊆ S, d g = 0) → False := by
    intro e f d hd hef hde h01 hS
    have h1 := eventually_allowed hp h01 hS
    have h2 : ∀ᶠ δ in 𝓝 (0 : ℝ), Allowed rows fun g ↦ p g + -δ * d g :=
      (Continuous.tendsto' continuous_neg 0 0 neg_zero).eventually h1
    obtain ⟨δ, ⟨h1, h2⟩, hδ⟩ := (((h1.and h2).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
    have hδ : 0 < δ := hδ
    have h3 : value hit (fun g ↦ p g + δ * d g) + value hit (fun g ↦ p g + -δ * d g)
        ≤ 2 * value hit p := by
      simp only [value, ← sum_add_distrib, mul_sum]
      refine sum_le_sum fun x _ ↦ ?_
      have h := prod_add_prod_le (d := fun g ↦ δ * d g) (fun g ↦ (hp.1 g).2)
        (fun g he hf ↦ by rw [hd g he hf, mul_zero]) (fun h ↦ by
          have := mul_nonneg (sq_nonneg δ) (neg_nonneg.mpr (hef h))
          linarith) (hit x)
      simpa only [neg_mul, ← sub_eq_add_neg] using h
    have h4 : value hit m ≤ _ := hmin h1
    have h5 : value hit m ≤ _ := hmin h2
    have hpm : value hit p ≤ value hit m := hpm
    have h6 : ∑ g, (p g + δ * d g) ^ 2 ≤ ∑ g, p g ^ 2 :=
      hmax ⟨h1, show value hit _ ≤ _ by linarith⟩
    have h7 : ∑ g, (p g + -δ * d g) ^ 2 ≤ ∑ g, p g ^ 2 :=
      hmax ⟨h2, show value hit _ ≤ _ by linarith⟩
    have h8 : ∑ g, (p g + δ * d g) ^ 2 + ∑ g, (p g + -δ * d g) ^ 2
        = 2 * ∑ g, p g ^ 2 + 2 * ∑ g, (δ * d g) ^ 2 := by
      simp only [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun g _ ↦ by ring
    have h9 : 0 < ∑ g, (δ * d g) ^ 2 :=
      sum_pos' (fun g _ ↦ sq_nonneg _) ⟨e, mem_univ e, by positivity⟩
    linarith
  by_contra hfrac
  push Not at hfrac
  obtain ⟨e, he⟩ := hfrac
  by_cases hT : ∃ S, ∑ g with rows g ⊆ S, p g = #S ∧ ∃ e, (p e ≠ 0 ∧ p e ≠ 1) ∧ rows e ⊆ S
  · -- A smallest set with equality and a fractional number.
    obtain ⟨S, hS, hSmin⟩ := exists_min_image
      {S | ∑ g with rows g ⊆ S, p g = #S ∧ ∃ e, (p e ≠ 0 ∧ p e ≠ 1) ∧ rows e ⊆ S} card
      (hT.imp fun S h ↦ (mem_filter_univ S).mpr h)
    obtain ⟨hSp, e, he, heS⟩ := (mem_filter_univ S).mp hS
    have hsub : ∀ g, p g ≠ 0 ∧ p g ≠ 1 → rows g ⊆ S →
        ∀ T, ∑ g with rows g ⊆ T, p g = #T → rows g ⊆ T → S ⊆ T := by
      intro g hg hgS T hT hgT
      have h := hSmin (S ∩ T) ((mem_filter_univ _).mpr
        ⟨sum_inter_eq hp hSp hT, g, hg, subset_inter hgS hgT⟩)
      rw [← eq_of_subset_of_card_le inter_subset_left h]
      exact inter_subset_right
    have hf : ∃ f, f ≠ e ∧ (p f ≠ 0 ∧ p f ≠ 1) ∧ rows f ⊆ S := by
      -- Otherwise `p e` is an integer.
      by_contra! h
      have h1 : ∑ g ∈ ({g | rows g ⊆ S} : Finset E).erase e, p g
          = #{g ∈ ({g | rows g ⊆ S} : Finset E).erase e | p g = 1} := by
        rw [card_filter, Nat.cast_sum]
        refine sum_congr rfl fun g hg ↦ ?_
        by_cases hg1 : p g = 1
        · simp [hg1]
        · by_cases hg0 : p g = 0
          · simp [hg0]
          · exact absurd ((mem_filter_univ g).mp (mem_of_mem_erase hg))
              (h g (ne_of_mem_erase hg) ⟨hg0, hg1⟩)
      have h2 := add_sum_erase ({g | rows g ⊆ S} : Finset E) p ((mem_filter_univ e).mpr heS)
      rw [hSp, h1] at h2
      have h3 := (hp.1 e).1.lt_of_ne he.1.symm
      have h4 := (hp.1 e).2.lt_of_ne he.2
      have h5 : #{g ∈ ({g | rows g ⊆ S} : Finset E).erase e | p g = 1} < #S := by
        exact_mod_cast (by linarith :
          (#{g ∈ ({g | rows g ⊆ S} : Finset E).erase e | p g = 1} : ℝ) < #S)
      have h6 : (#{g ∈ ({g | rows g ⊆ S} : Finset E).erase e | p g = 1} : ℝ) + 1 ≤ #S := by
        exact_mod_cast h5
      linarith
    obtain ⟨f, hfe, hf, hfS⟩ := hf
    refine key e f (fun g ↦ (if g = e then 1 else 0) - if g = f then 1 else 0) ?_ ?_ ?_ ?_ ?_
    · intro g hge hgf
      simp [hge, hgf]
    · intro _
      simp [hfe, hfe.symm]
    · simp [hfe.symm]
    · intro g hg
      have hge : g ≠ e := by rintro rfl; exact hg.elim he.1 he.2
      have hgf : g ≠ f := by rintro rfl; exact hg.elim hf.1 hf.2
      simp [hge, hgf]
    · intro T hT
      have hiff : rows e ⊆ T ↔ rows f ⊆ T :=
        ⟨fun h ↦ hfS.trans (hsub e he heS T hT h), fun h ↦ heS.trans (hsub f hf hfS T hT h)⟩
      simp [sum_sub_distrib, hiff]
  · push Not at hT
    refine key e e (fun g ↦ if g = e then 1 else 0) ?_ (fun h ↦ (h rfl).elim) ?_ ?_ ?_
    · intro g hge _
      simp [hge]
    · simp
    · intro g hg
      have hge : g ≠ e := by rintro rfl; exact hg.elim he.1 he.2
      simp [hge]
    · intro T h
      simp [hT T h e he]

end TwoChoices
