module

public import WeakLinks.Clean.Count
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One step of the induction over the batches

A lower bound for the weight after a batch gives one for the weight before it. By the convexity of
the exponential function it is enough to average the logarithms of the contributions, on an event
`E` that is not too rare.
-/

@[expose] public noncomputable section

open Finset Real ProductLaw
open scoped Classical

/-- A form of Jensen's inequality for the exponential function on an event `E`. -/
theorem ProductLaw.prob_mul_exp_le {I : Type*} [Fintype I] {α : I → Type*} [∀ c, Fintype (α c)]
    {w : ∀ c, α c → ℝ} (hw : IsLaws w) {E : (∀ c, α c) → Prop} {F f : (∀ c, α c) → ℝ} {a : ℝ}
    (hF : ∀ x, 0 ≤ F x) (h : ∀ x, E x → (∀ c, w c (x c) ≠ 0) → exp (f x) ≤ F x)
    (ha : a * prob w E ≤ expect w fun x ↦ if E x then f x else 0) :
    prob w E * exp a ≤ expect w F := by
  have h1 : expect w (fun x ↦ exp a * ((1 - a) * (if E x then 1 else 0) +
      if E x then f x else 0)) ≤ expect w F := by
    refine sum_le_sum fun x _ ↦ ?_
    dsimp only
    by_cases hx : ∀ c, w c (x c) ≠ 0
    · refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun c _ ↦ hw.nonneg c _)
      split_ifs with hE
      · refine le_trans ?_ (h x hE hx)
        have h2 := mul_le_mul_of_nonneg_left (add_one_le_exp (f x - a)) (exp_pos a).le
        rw [← exp_add, add_sub_cancel] at h2
        linarith
      · rw [mul_zero, add_zero, mul_zero]
        exact hF x
    · push Not at hx
      obtain ⟨c, hc⟩ := hx
      rw [prod_eq_zero (mem_univ c) hc, zero_mul, zero_mul]
  rw [expect_const_mul, expect_add, expect_const_mul] at h1
  refine le_trans ?_ h1
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (exp_pos a).le
  change prob w E ≤ (1 - a) * prob w E + _
  linarith

namespace WeakLinks.Sample

variable {B V : Type} [Fintype B] [Fintype V] {m : ℕ} (X : Sample B V m)
  {col : B → ℕ} {j : ℕ} {O : Finset B} {M : V → ℝ}

/-- The lower bound for the logarithm of the weight before batch `j`: every block that is still to
come contributes `g β`, and every block that was dropped before costs `C`. -/
def value (col : B → ℕ) (g : B → ℝ) (C r : ℝ) (j : ℕ) (O : Finset B) : ℝ :=
  ∑ β with j ≤ col β, g β - C * #{β ∈ O | col β < j} - r

/-- The logarithm of the contribution of a block in batch `j`, together with the later cost `C` if
the block is dropped. -/
def logGain (col : B → ℕ) (j : ℕ) (M : V → ℝ) (q C : ℝ) (β : B) (x : B → Fin m) : ℝ :=
  if X.Dropped col j x β then log q - C
  else log (1 - q) + X.u (β, x β) - log (X.density M (β, x β))

theorem exp_value_le_weight (hm : 0 < m) (hpick : IsLaws (X.pick col j M))
    (hopen : ∀ β, col β = j → β ∈ O) {q : ℝ} (hq : 0 < q) (hq1 : q < 1) {g : B → ℝ} {C r s : ℝ}
    {E : (B → Fin m) → Prop} (hE : exp (-s) ≤ prob (X.pick col j M) E)
    (hgain : ∀ β, col β = j → g β * prob (X.pick col j M) E ≤
      expect (X.pick col j M) fun x ↦ if E x then X.logGain col j M q C β x else 0)
    (next : ∀ x, E x → exp (value col g C r (j + 1) (X.nextOpen col j O x)) ≤
      X.weight (X.nextOpen col j O x) (X.nextFactor col j M x)) :
    exp (value col g C (r + s) j O) ≤ X.weight O M := by
  set w := X.pick col j M with hw
  set R := ∑ β with j + 1 ≤ col β, g β - C * #{β ∈ O | col β < j} - r with hR
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hdens : ∀ β, col β = j → ∀ t, X.density M (β, t) = w β t * m := fun β hβ t ↦ by
    rw [hw, pick, ite_eq_left hβ, div_mul_cancel₀ _ hm'.ne']
  have hunif := isLaws_uniform (B := B) hm
  have hweight : ∀ O' M', 0 ≤ X.weight O' M' := fun O' M' ↦
    expect_nonneg hunif fun s ↦ by split_ifs <;> positivity
  have hgain0 : ∀ x β, col β = j → 0 ≤ X.gain col j M q x β := fun x β hβ ↦ by
    unfold gain
    split_ifs
    · exact hq.le
    · refine mul_nonneg (sub_pos.mpr hq1).le (div_nonneg (exp_pos _).le ?_)
      rw [hdens β hβ]
      exact mul_nonneg (hpick.nonneg β _) hm'.le
  have key : prob w E * exp (∑ β with col β = j, g β + R) ≤ X.weight O M := by
    refine (prob_mul_exp_le hpick (F := fun x ↦ (∏ β with col β = j, X.gain col j M q x β) *
      X.weight (X.nextOpen col j O x) (X.nextFactor col j M x))
      (f := fun x ↦ ∑ β with col β = j, X.logGain col j M q C β x + R)
      (fun x ↦ mul_nonneg (prod_nonneg fun β hβ ↦ hgain0 x β (mem_filter.mp hβ).2)
        (hweight _ _)) (fun x hx hx0 ↦ ?_) ?_).trans
      (X.expect_gain_mul_weight_le hm hpick hopen hq.le hq1.le)
    · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (next x hx)
        (prod_nonneg fun β hβ ↦ hgain0 x β (mem_filter.mp hβ).2))
      have hlog : ∀ β ∈ ({β | col β = j} : Finset B), exp (X.logGain col j M q C β x) =
          X.gain col j M q x β * exp (-(C * if X.Dropped col j x β then 1 else 0)) := by
        intro β hβ
        have hβ := (mem_filter.mp hβ).2
        unfold logGain gain
        split_ifs with hd
        · rw [sub_eq_add_neg, exp_add, exp_log hq, mul_one]
        · have hpos : 0 < X.density M (β, x β) := by
            rw [hdens β hβ]
            exact mul_pos ((hpick.nonneg β _).lt_of_ne (hx0 β).symm) hm'
          rw [exp_sub, exp_add, exp_log (sub_pos.mpr hq1), exp_log hpos, mul_zero, neg_zero,
            exp_zero, mul_one, mul_div_assoc]
      have hcard : (#{β ∈ X.nextOpen col j O x | col β < j + 1} : ℝ) =
          #{β ∈ O | col β < j} + ∑ β with col β = j, if X.Dropped col j x β then 1 else 0 := by
        rw [sum_boole, filter_filter, ← Nat.cast_add, ← card_union_of_disjoint]
        · congr 2
          ext β
          simp only [nextOpen, mem_filter, mem_union, mem_univ, true_and]
          constructor
          · rintro ⟨⟨h1, h2⟩, h3⟩
            rcases (Nat.lt_succ_iff.mp h3).lt_or_eq with h | h
            exacts [.inl ⟨h1, h⟩, .inr ⟨h, h2 h⟩]
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
            exacts [⟨⟨h1, fun h ↦ absurd h h2.ne⟩, h2.trans (Nat.lt_succ_self j)⟩,
              ⟨⟨hopen β h1, fun _ ↦ h2⟩, h1.trans_lt (Nat.lt_succ_self j)⟩]
        · exact disjoint_left.mpr fun β h1 h2 ↦
            (mem_filter.mp h1).2.ne (mem_filter.mp h2).2.1
      rw [exp_add, exp_sum, prod_congr rfl hlog, prod_mul_distrib, ← exp_sum, mul_assoc,
        ← exp_add, value, hcard, hR, sum_neg_distrib, ← mul_sum]
      congr 2
      ring
    · have h : ∀ x, (if E x then ∑ β with col β = j, X.logGain col j M q C β x + R else 0) =
          ∑ β with col β = j, (if E x then X.logGain col j M q C β x else 0) +
            R * if E x then 1 else 0 := fun x ↦ by split_ifs <;> simp
      simp only [h]
      rw [expect_add, expect_sum, expect_const_mul, add_mul, sum_mul]
      exact add_le_add_left (sum_le_sum fun β hβ ↦ hgain β (mem_filter.mp hβ).2) _
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right hE (exp_pos _).le).trans key)
  rw [← exp_add]
  refine exp_le_exp.mpr (le_of_eq ?_)
  have hsum : ∑ β with j ≤ col β, g β =
      ∑ β with col β = j, g β + ∑ β with j + 1 ≤ col β, g β := by
    rw [← sum_union (disjoint_left.mpr fun β h1 h2 ↦
      absurd (mem_filter.mp h1).2 (Nat.lt_of_succ_le (mem_filter.mp h2).2).ne')]
    refine sum_congr ?_ fun _ _ ↦ rfl
    ext β
    simp only [mem_filter, mem_union, mem_univ, true_and]
    lia
  rw [value, hR, hsum]
  ring

end WeakLinks.Sample
