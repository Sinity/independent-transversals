module

public import WeakLinks.Clean.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# The weight before and after a batch
-/

@[expose] public noncomputable section

namespace WeakLinks.Sample

open Finset Real ProductLaw
open scoped Classical

variable {B V : Type} [Fintype B] [Fintype V] {m : ℕ} (X : Sample B V m) {k : ℕ} {U η : ℝ}
  {col : B → ℕ} {j : ℕ} {O : Finset B} {M : V → ℝ}

/-- The contribution of a block of colour `j` with the pick `x β`. A kept block has the weight of
its pick divided by the density, and a dropped one stays open. The factors `q` and `1 - q` pay for
the choice of the set of dropped blocks. -/
def gain (col : B → ℕ) (j : ℕ) (M : V → ℝ) (q : ℝ) (x : B → Fin m) (β : B) : ℝ :=
  if X.Dropped col j x β then q else (1 - q) * (exp (X.u (β, x β)) / X.density M (β, x β))

/-- If the picks of the kept blocks `K` are added to a valid selection after the batch, the result
is a valid selection before the batch. -/
theorem Valid.piecewise {K : Finset B} {x s : B → Fin m}
    (hK : ∀ β, β ∈ K ↔ col β = j ∧ ¬X.Dropped col j x β)
    (hx : ∀ β ∈ K, X.density M (β, x β) ≠ 0)
    (h : X.Valid (X.nextOpen col j O x) (X.nextFactor col j M x) s) :
    X.Valid O M (K.piecewise x s) := by
  have cases : ∀ p, X.Selected O (K.piecewise x s) p →
      ((X.home p).1 ∈ K ∧ x (X.home p).1 = (X.home p).2) ∨
        X.Selected (X.nextOpen col j O x) s p := by
    rintro p ⟨hp, hs⟩
    by_cases hb : (X.home p).1 ∈ K
    · rw [piecewise_eq_of_mem _ _ _ hb] at hs
      exact .inl ⟨hb, hs⟩
    · rw [piecewise_eq_of_notMem _ _ _ hb] at hs
      refine .inr ⟨mem_filter.mpr ⟨hp, fun hc ↦ ?_⟩, hs⟩
      by_contra hd
      exact hb ((hK _).mpr ⟨hc, hd⟩)
  have hit : ∀ p q, (X.home p).1 ∈ K → x (X.home p).1 = (X.home p).2 → X.graph.Adj q p →
      X.Hit col j x q := fun p q hb hs hadj ↦
    ⟨p, mem_filter.mpr ⟨mem_univ _, hadj, ((hK _).mp hb).1⟩, hs⟩
  have points : ∀ p, x (X.home p).1 = (X.home p).2 →
      p ∈ X.points ((X.home p).1, x (X.home p).1) := fun p hs ↦
    mem_filter.mpr ⟨mem_univ _, Prod.ext rfl hs.symm⟩
  have kept : ∀ p, (X.home p).1 ∈ K → x (X.home p).1 = (X.home p).2 → ¬X.Hit col j x p :=
    fun p hb hs hh ↦ ((hK _).mp hb).2 ⟨p, points p hs, hh⟩
  have alive : ∀ p, X.Selected (X.nextOpen col j O x) s p → ¬X.Hit col j x p ∧ M p ≠ 0 := by
    intro p hp
    have h1 := h.1 p hp
    unfold nextFactor at h1
    split_ifs at h1 with h2
    · exact absurd rfl h1
    · exact ⟨h2, fun h3 ↦ h1 (by rw [h3, zero_div])⟩
  refine ⟨fun p hp ↦ ?_, fun p q hp hq hadj ↦ ?_⟩
  · rcases cases p hp with ⟨hb, hs⟩ | hp
    · exact prod_ne_zero_iff.mp (left_ne_zero_of_mul (hx _ hb)) p (points p hs)
    · exact (alive p hp).2
  · rcases cases p hp with ⟨hb, hs⟩ | hp
    · rcases cases q hq with ⟨hb', hs'⟩ | hq
      · exact kept p hb hs (hit q p hb' hs' hadj)
      · exact (alive q hq).1 (hit p q hb hs hadj.symm)
    · rcases cases q hq with ⟨hb', hs'⟩ | hq
      · exact (alive p hp).1 (hit q p hb' hs' hadj)
      · exact h.2 p q hp hq hadj

omit [Fintype B] in
theorem isLaws_uniform (hm : 0 < m) : IsLaws (uniform B m) where
  nonneg _ _ := by unfold uniform; positivity
  sum_eq _ := by
    simp only [uniform, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_one_div_cancel (by positivity)

/-- The picks for which exactly the blocks of `L` are dropped. -/
theorem expect_kept_le (hm : 0 < m) (hpick : IsLaws (X.pick col j M))
    (hopen : ∀ β, col β = j → β ∈ O) (L : Finset B) :
    expect (X.pick col j M) (fun x ↦
      if ({β | col β = j ∧ X.Dropped col j x β} : Finset B) = L then
      (∏ β ∈ ({β | col β = j} : Finset B) \ L, exp (X.u (β, x β)) / X.density M (β, x β)) *
        X.weight (X.nextOpen col j O x) (X.nextFactor col j M x) else 0) ≤ X.weight O M := by
  set K : Finset B := ({β | col β = j} : Finset B) \ L with hKdef
  let H : (B → Fin m) → ℝ := fun s ↦ if X.Valid O M s then exp (∑ β ∈ O, X.u (β, s β)) else 0
  have hH : ∀ s, 0 ≤ H s := fun s ↦ by unfold H; split_ifs <;> positivity
  have hcol : ∀ β ∈ K, col β = j := fun β hβ ↦ (mem_filter.mp (mem_sdiff.mp hβ).1).2
  have hdens : ∀ β ∈ K, ∀ t, 0 ≤ X.density M (β, t) := fun β hβ t ↦ by
    have h := hpick.nonneg β t
    rw [pick, ite_eq_left (hcol β hβ)] at h
    have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have h2 := mul_nonneg h hm'.le
    rwa [div_mul_cancel₀ _ hm'.ne'] at h2
  have hunif := isLaws_uniform (B := B) hm
  let w' : B → Fin m → ℝ := K.piecewise (uniform B m) (X.pick col j M)
  have hw' : IsLaws w' := by
    refine ⟨fun β t ↦ ?_, fun β ↦ ?_⟩ <;> by_cases hβ : β ∈ K <;> simp only [w', hβ,
      piecewise_eq_of_mem, piecewise_eq_of_notMem, not_false_eq_true]
    exacts [hunif.nonneg β t, hpick.nonneg β t, hunif.sum_eq β, hpick.sum_eq β]
  calc _ ≤ expect (X.pick col j M) fun x ↦ (∏ β ∈ K, (X.density M (β, x β))⁻¹) *
          expect (uniform B m) fun s ↦ H (K.piecewise x s) := by
        refine expect_mono hpick fun x ↦ ?_
        have h0 : 0 ≤ ∏ β ∈ K, (X.density M (β, x β))⁻¹ :=
          prod_nonneg fun β hβ ↦ inv_nonneg.mpr (hdens β hβ _)
        have h1 : 0 ≤ expect (uniform B m) fun s ↦ H (K.piecewise x s) :=
          expect_nonneg hunif fun s ↦ hH _
        split_ifs with hL
        swap
        · exact mul_nonneg h0 h1
        by_cases hx : ∀ β ∈ K, X.density M (β, x β) ≠ 0
        swap
        · push Not at hx
          obtain ⟨β, hβ, hx⟩ := hx
          rw [prod_eq_zero hβ (by rw [hx, div_zero]), zero_mul]
          exact mul_nonneg h0 h1
        have hK : ∀ β, β ∈ K ↔ col β = j ∧ ¬X.Dropped col j x β := fun β ↦ by
          rw [hKdef, ← hL, mem_sdiff, mem_filter_univ, mem_filter_univ]
          tauto
        have hnext : X.nextOpen col j O x = O \ K := by
          ext β
          rw [nextOpen, mem_filter, mem_sdiff, hK]
          tauto
        have hKO : K ⊆ O := fun β hβ ↦ hopen β (hcol β hβ)
        simp only [div_eq_mul_inv, prod_mul_distrib]
        rw [mul_comm (∏ β ∈ K, exp _), mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ h0
        rw [weight, ← expect_const_mul]
        refine expect_mono hunif fun s ↦ ?_
        split_ifs with hs
        swap
        · rw [mul_zero]
          exact hH _
        refine le_of_eq ?_
        unfold H
        rw [ite_eq_left (hs.piecewise X hK hx), ← exp_sum, ← exp_add, hnext, add_comm,
          ← sum_sdiff hKO]
        refine congrArg exp (congrArg₂ (· + ·) (sum_congr rfl fun β hβ ↦ ?_)
          (sum_congr rfl fun β hβ ↦ ?_))
        · rw [piecewise_eq_of_notMem _ _ _ (mem_sdiff.mp hβ).2]
        · rw [piecewise_eq_of_mem _ _ _ hβ]
    _ ≤ expect w' fun x ↦ expect (uniform B m) fun s ↦ H (K.piecewise x s) := by
        refine sum_le_sum fun x _ ↦ ?_
        rw [← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (expect_nonneg hunif fun s ↦ hH _)
        rw [← prod_sdiff (subset_univ K), mul_assoc, ← prod_mul_distrib,
          ← prod_sdiff (subset_univ K)]
        refine mul_le_mul (prod_le_prod₀ (fun β _ ↦ hpick.nonneg β _) fun β hβ ↦ ?_)
          (prod_le_prod₀ (fun β hβ ↦ mul_nonneg (hpick.nonneg β _)
            (inv_nonneg.mpr (hdens β hβ _))) fun β hβ ↦ ?_)
          (prod_nonneg fun β hβ ↦ mul_nonneg (hpick.nonneg β _) (inv_nonneg.mpr (hdens β hβ _)))
          (prod_nonneg fun β _ ↦ hw'.nonneg β _)
        · simp only [w']
          rw [piecewise_eq_of_notMem _ _ _ (mem_sdiff.mp hβ).2]
        · simp only [w']
          rw [piecewise_eq_of_mem _ _ _ hβ, pick, ite_eq_left (hcol β hβ), uniform,
            div_mul_eq_mul_div]
          exact div_le_div_of_nonneg_right (mul_inv_le_one) (Nat.cast_nonneg m)
    _ = X.weight O M := by
        rw [expect_piecewise hw' hunif, weight]
        congr 1
        funext β
        by_cases hβ : β ∈ K <;> simp only [w', hβ, piecewise_eq_of_mem, piecewise_eq_of_notMem,
          not_false_eq_true]

/-- **The weight after a batch**, averaged over the picks, is at most the weight before it. -/
theorem expect_gain_mul_weight_le (hm : 0 < m) (hpick : IsLaws (X.pick col j M))
    (hopen : ∀ β, col β = j → β ∈ O) {q : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1) :
    expect (X.pick col j M) (fun x ↦ (∏ β with col β = j, X.gain col j M q x β) *
      X.weight (X.nextOpen col j O x) (X.nextFactor col j M x)) ≤ X.weight O M := by
  set C : Finset B := {β | col β = j} with hC
  let D : (B → Fin m) → Finset B := fun x ↦ {β | col β = j ∧ X.Dropped col j x β}
  have hD : ∀ x, D x ⊆ C := fun x β hβ ↦
    mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hβ).2.1⟩
  have split : ∀ x, (∏ β ∈ C, X.gain col j M q x β) *
      X.weight (X.nextOpen col j O x) (X.nextFactor col j M x) =
      ∑ L ∈ C.powerset, q ^ #L * (1 - q) ^ (#C - #L) * if D x = L then
        (∏ β ∈ C \ L, exp (X.u (β, x β)) / X.density M (β, x β)) *
          X.weight (X.nextOpen col j O x) (X.nextFactor col j M x) else 0 := fun x ↦ by
    simp only [mul_ite, mul_zero]
    rw [sum_ite_eq, ite_eq_left (mem_powerset.mpr (hD x)), ← prod_sdiff (hD x),
      prod_congr rfl fun β hβ ↦ (?_ : X.gain col j M q x β =
        (1 - q) * (exp (X.u (β, x β)) / X.density M (β, x β))),
      prod_congr rfl fun β hβ ↦ (?_ : X.gain col j M q x β = q), prod_const, prod_mul_distrib,
      prod_const, card_sdiff_of_subset (hD x)]
    · ring
    · exact ite_eq_left (mem_filter.mp hβ).2.2
    · refine ite_eq_right fun h ↦ (mem_sdiff.mp hβ).2 (mem_filter.mpr ⟨mem_univ _, ?_, h⟩)
      exact (mem_filter.mp (mem_sdiff.mp hβ).1).2
  simp only [split]
  rw [expect_sum]
  calc _ ≤ ∑ L ∈ C.powerset, q ^ #L * (1 - q) ^ (#C - #L) * X.weight O M := by
        refine sum_le_sum fun L _ ↦ ?_
        rw [expect_const_mul]
        exact mul_le_mul_of_nonneg_left (X.expect_kept_le hm hpick hopen L)
          (mul_nonneg (pow_nonneg hq _) (pow_nonneg (sub_nonneg.mpr hq1) _))
    _ = X.weight O M := by
        rw [← sum_mul, sum_pow_mul_eq_add_pow, add_sub_cancel, one_pow, one_mul]

end WeakLinks.Sample
