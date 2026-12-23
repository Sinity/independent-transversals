module

public import ClearRows.RingBlocks.Cluster
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The states exclude each other

Every choice of labels is counted at most once, and only choices without conflicts are counted.

* `sum_total_le`: the weights for the two bases together are at most `2 ^ n` times the probability
  that there is no conflict.
-/

@[expose] public section

namespace ClearRows.RingBlocks

open Finset Function NearRing

variable {n : ℕ} {V : Type*} {G : SimpleGraph V} {a : ZMod n → V → Bool} {P : ZMod n → V → ℝ}

/-- The halves of a defect of base `true`: one or two rows have the half `false`. -/
def wordA (s : ZMod n × Bool) (i : ZMod n) : Bool :=
  !decide (i = s.1 ∨ s.2 = true ∧ i = s.1 - 1)

/-- The halves of a defect of base `false`: one row has the half `true`. -/
def wordB (s : ZMod n × Bool) (i : ZMod n) : Bool := decide (i = s.1 + 1)

variable [NeZero n]

/-- The defects of base `true`. -/
def setA (β : ZMod n → ℕ) : Finset (ZMod n × Bool) :=
  {s | β (s.1 + 1) = β s.1 ∧ (s.2 = true → β (s.1 - 1) = β s.1)}

/-- The defects of base `false`. -/
def setB (β : ZMod n → ℕ) : Finset (ZMod n × Bool) := {s | β (s.1 + 1) = β s.1 ∧ s.2 = false}

/-- The conditions under which every choice is counted at most once, and no choice with a missing
place is counted. -/
structure Exact (β : ZMod n → ℕ) (b : Bool) (w : ZMod n × Bool → ZMod n → Bool)
    (S : Finset (ZMod n × Bool)) : Prop where
  inj : ∀ s ∈ S, ∀ s' ∈ S, β s.1 = β s'.1 → (∀ i ∈ rows β (β s.1), w s i = w s' i) → s = s'
  ring : ∀ (c : ZMod n → Bool) (i : ZMod n), c i = false → c (i + 1) = true → ∃ k,
    (¬ ∀ l ∈ rows β (β k), c l = b) ∧
      ∀ s ∈ S, β s.1 = β k → (∀ l ∈ rows β (β k), c l = w s l) → s.1 = i

section Words

variable {β : ZMod n → ℕ} (h3 : 3 ≤ n)
include h3

omit [NeZero n] in
lemma add_one_ne (p : ZMod n) : p + 1 ≠ p := fun h ↦ by
  have : ((1 : ℕ) : ZMod n) = 0 := by simpa using h
  have := Nat.le_of_dvd one_pos ((ZMod.natCast_eq_zero_iff 1 n).mp this)
  omega

omit [NeZero n] in
lemma add_one_ne_sub_one (p : ZMod n) : p + 1 ≠ p - 1 := fun h ↦ by
  have : ((2 : ℕ) : ZMod n) = 0 := by
    have h1 : (p + 1) - (p - 1) = 0 := sub_eq_zero.mpr h
    push_cast
    rw [← h1]
    ring
  have := Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff 2 n).mp this)
  omega

lemma layoutA (size : ∀ j, #(rows β j) ≤ 7) : Layout β wordA (setA β) := by
  refine ⟨fun s hs ↦ (mem_filter.mp hs).2.1, fun s _ ↦ by simp [wordA], fun s _ ↦ ?_, size⟩
  simp [wordA, add_one_ne h3, add_one_ne_sub_one h3]

lemma layoutB (size : ∀ j, #(rows β j) ≤ 7) : Layout β wordB (setB β) := by
  refine ⟨fun s hs ↦ (mem_filter.mp hs).2.1, fun s _ ↦ ?_, fun s _ ↦ by simp [wordB], size⟩
  simpa [wordB] using (add_one_ne h3 s.1).symm

lemma exactA : Exact β true wordA (setA β) := by
  refine ⟨fun s hs s' hs' hj hw ↦ ?_, fun c i h0 h1 ↦ ⟨i, fun h ↦ ?_, fun s hs hj hw ↦ ?_⟩⟩
  · obtain ⟨p, e⟩ := s
    obtain ⟨p', e'⟩ := s'
    have hs := (mem_filter.mp hs).2
    have hs' := (mem_filter.mp hs').2
    dsimp only at hs hs' hj hw
    have w1 := hw p (mem_rows.mpr rfl)
    have w2 := hw p' (mem_rows.mpr hj.symm)
    simp only [wordA, true_or, decide_true, Bool.not_true, Bool.false_eq, Bool.not_eq_false',
      decide_eq_true_eq] at w1 w2
    have hp : p = p' := by
      by_contra hp
      have e1 := (w1.resolve_left hp).2
      have e2 := (w2.resolve_left (Ne.symm hp)).2
      exact add_one_ne_sub_one h3 p (by rw [← e2, e1, sub_add_cancel])
    subst hp
    have h4 : p - 1 ≠ p := fun h ↦ add_one_ne h3 (p - 1) (by rw [sub_add_cancel, h])
    have key {e e' : Bool} (he : e = true) (hp : β (p - 1) = β p)
        (hw : ∀ i ∈ rows β (β p), wordA (p, e) i = wordA (p, e') i) : e' = true := by
      have := hw (p - 1) (mem_rows.mpr hp)
      simpa [wordA, he, h4] using this
    cases e <;> cases e'
    · rfl
    · exact absurd (key rfl (hs'.2 rfl) fun i hi ↦ (hw i hi).symm) (by simp)
    · exact absurd (key rfl (hs.2 rfl) hw) (by simp)
    · rfl
  · exact absurd (h i (mem_rows.mpr rfl)) (by simp [h0])
  · have w1 := hw i (mem_rows.mpr rfl)
    rw [h0] at w1
    simp only [wordA, Bool.false_eq, Bool.not_eq_false', decide_eq_true_eq] at w1
    rcases w1 with w1 | ⟨-, w1⟩
    · exact w1.symm
    · have e : i + 1 = s.1 := by rw [w1, sub_add_cancel]
      have w2 := hw (i + 1) (mem_rows.mpr (by rw [e, hj]))
      rw [h1, e] at w2
      simp [wordA] at w2

omit h3 in
lemma exactB : Exact β false wordB (setB β) := by
  refine ⟨fun s hs s' hs' _ hw ↦ ?_,
    fun c i h0 h1 ↦ ⟨i + 1, fun h ↦ ?_, fun s _ _ hw ↦ ?_⟩⟩
  · have hs := (mem_filter.mp hs).2
    have hs' := (mem_filter.mp hs').2
    have w1 := hw (s.1 + 1) (mem_rows.mpr hs.1)
    simp only [wordB, decide_true, Bool.true_eq, decide_eq_true_eq] at w1
    exact Prod.ext (add_right_cancel w1) (hs.2.trans hs'.2.symm)
  · exact absurd (h _ (mem_rows.mpr rfl)) (by simp [h1])
  · have w1 := hw _ (mem_rows.mpr rfl)
    rw [h1] at w1
    simp only [wordB, Bool.true_eq, decide_eq_true_eq] at w1
    exact (add_right_cancel w1).symm

omit h3 in
lemma Exact.empty : Exact β false wordB ∅ :=
  ⟨by simp, fun c i _ h1 ↦ ⟨i + 1, fun h ↦ absurd (h _ (mem_rows.mpr rfl)) (by simp [h1]), by simp⟩⟩

end Words

section Bound

omit [NeZero n] in
lemma pat_eq {J : Finset (ZMod n)} {ω : ZMod n → Bool} {x : ZMod n → V} (h : pat a J ω x ≠ 0) :
    ∀ i ∈ J, a i (x i) = ω i := fun i hi ↦ by
  by_contra hc
  exact h (prod_eq_zero hi (ite_eq_right hc))

omit [NeZero n] in
lemma pat_le (J : Finset (ZMod n)) (ω : ZMod n → Bool) (x : ZMod n → V) :
    pat a J ω x ≤ 2 ^ #J :=
  (prod_le_prod₀ (fun i _ ↦ by split_ifs <;> norm_num) fun i _ ↦ by
    split_ifs <;> norm_num).trans (prod_const 2).le

variable [Fintype V] [DecidableRel G.Adj] {β : ZMod n → ℕ} {b : Bool}
  {w : ZMod n × Bool → ZMod n → Bool} {S : Finset (ZMod n × Bool)}

/-- The state of a block. -/
lemma state {j : ℕ} {x : ZMod n → V} (h : weight G a P β b w S j x ≠ 0) :
    (∀ i ∈ rows β j, a i (x i) = b) ∨ ∃ s ∈ S, β s.1 = j ∧ (∀ i ∈ rows β j, a i (x i) = w s i) ∧
      lack G a s.1 (x s.1) (x (s.1 + 1)) ≠ 0 := by
  by_cases h1 : pat a (rows β j) (fun _ ↦ b) x = 0
  · rw [weight, h1, zero_add] at h
    obtain ⟨s, hs, h2⟩ := exists_ne_zero_of_sum_ne_zero h
    obtain ⟨hS, rfl⟩ := mem_filter.mp hs
    have h3 := right_ne_zero_of_mul h2
    exact .inr ⟨s, hS, rfl, pat_eq (left_ne_zero_of_mul h3), right_ne_zero_of_mul h3⟩
  · exact .inl (pat_eq h1)

/-- **At most one state.** -/
lemma weight_le (h : Rows P a) (L : Layout β w S) (E : Exact β b w S) (j : ℕ) (x : ZMod n → V) :
    weight G a P β b w S j x ≤ 2 ^ #(rows β j) := by
  have two : (0 : ℝ) ≤ 2 ^ #(rows β j) := by positivity
  have bound {s : ZMod n × Bool} (hs : β s.1 = j) : defect G a P β w s x ≤ 2 ^ #(rows β j) :=
    hs ▸ (defect_le_pat h s x).trans (pat_le _ _ x)
  have ne {s : ZMod n × Bool} (hs : β s.1 = j) (h1 : defect G a P β w s x ≠ 0) :
      ∀ i ∈ rows β j, a i (x i) = w s i :=
    hs ▸ pat_eq (left_ne_zero_of_mul (right_ne_zero_of_mul h1))
  by_cases h1 : pat a (rows β j) (fun _ ↦ b) x = 0
  · rw [weight, h1, zero_add]
    by_cases h2 : defects G a P β w S j x = 0
    · rwa [h2]
    obtain ⟨s, hs, h3⟩ := exists_ne_zero_of_sum_ne_zero h2
    have hj := (mem_filter.mp hs).2
    rw [defects, sum_eq_single s (fun s' hs' hne ↦ ?_) fun h' ↦ absurd hs h']
    · exact bound hj
    · by_contra h4
      have hj' := (mem_filter.mp hs').2
      refine hne (E.inj s' (mem_filter.mp hs').1 s (mem_filter.mp hs).1 (hj'.trans hj.symm) ?_)
      rw [hj']
      exact fun i hi ↦ (ne hj' h4 i hi).symm.trans (ne hj h3 i hi)
  · have h2 : defects G a P β w S j x = 0 := sum_eq_zero fun s hs ↦ by
      obtain ⟨hS, hj⟩ := mem_filter.mp hs
      by_contra h3
      have e1 := (pat_eq h1 s.1 (mem_rows.mpr hj)).symm.trans (ne hj h3 _ (mem_rows.mpr hj))
      have hj' : β (s.1 + 1) = j := (L.next s hS).trans hj
      have e2 := (pat_eq h1 _ (mem_rows.mpr hj')).symm.trans (ne hj h3 _ (mem_rows.mpr hj'))
      rw [L.left s hS] at e1
      rw [L.right s hS, e1] at e2
      exact absurd e2 (by simp)
    rw [weight, h2, add_zero]
    exact pat_le _ _ x

/-- The product for all blocks. -/
lemma prod_weight_le (h : Rows P a) (L : Layout β w S) (E : Exact β b w S) (x : ZMod n → V) :
    ∏ j ∈ univ.image β, weight G a P β b w S j x ≤ 2 ^ n := by
  refine (prod_le_prod₀ (fun j _ ↦ weight_nonneg h j x) fun j _ ↦ weight_le h L E j x).trans
    (le_of_eq ?_)
  rw [prod_pow_eq_pow_sum]
  congr 1
  exact (card_eq_sum_card_image β univ).symm.trans (by simp [ZMod.card])

/-- **Only choices without conflicts** have a positive weight. -/
lemma no_conflict (E : Exact β b w S) {x : ZMod n → V}
    (h1 : ∏ j ∈ univ.image β, weight G a P β b w S j x ≠ 0)
    (h2 : clean G a β (univ.image β) x ≠ 0) (u v : ZMod n) : ¬ G.Adj (x u) (x v) := by
  have ring (i : ZMod n) (h3 : a i (x i) = false) (h4 : a (i + 1) (x (i + 1)) = true) :
      ¬ G.Adj (x i) (x (i + 1)) := by
    obtain ⟨k, h5, h6⟩ := E.ring (fun l ↦ a l (x l)) i h3 h4
    rcases state (prod_ne_zero_iff.mp h1 (β k) (mem_image_of_mem β (mem_univ k))) with
      h7 | ⟨s, hs, hj, h7, h8⟩
    · exact absurd h7 h5
    · rw [h6 s hs hj h7] at h8
      by_contra hA
      exact h8 (ite_eq_right fun h' ↦ h'.2.2 hA)
  intro hA
  have h3 : ¬ Added G a u v (x u) (x v) := by
    by_contra h3
    refine h2 (ite_eq_right fun h' ↦ ?_)
    exact h' u v (mem_image_of_mem β (mem_univ u)) (mem_image_of_mem β (mem_univ v)) h3
  have hp : place u (a u (x u)) = place v (a v (x v)) := by
    by_contra hp
    exact h3 ⟨hA, hp⟩
  have huv : u ≠ v := fun e ↦ G.irrefl (e ▸ hA)
  cases hu : a u (x u) <;> cases hv : a v (x v) <;> simp only [place, hu, hv, Bool.false_eq_true,
    ite_true, ite_false] at hp
  · exact huv hp
  · obtain rfl : v = u + 1 := by rw [hp, sub_add_cancel]
    exact ring u hu hv hA
  · obtain rfl : u = v + 1 := by rw [← hp, sub_add_cancel]
    exact ring v hv hu hA.symm
  · exact huv (sub_left_injective hp)

open scoped Classical in
/-- The indicator that there is no conflict. -/
noncomputable def noConflict (G : SimpleGraph V) (x : ZMod n → V) : ℝ :=
  if ∀ u v, ¬ G.Adj (x u) (x v) then 1 else 0

/-- **Every choice is counted at most once.** -/
theorem sum_total_le (h : Rows P a) (h3 : 3 ≤ n) (size : ∀ j, #(rows β j) ≤ 7)
    (hS : S = ∅ ∨ S = setB β ∧ ∀ i, 4 ≤ #(rows β (β i))) :
    total G a P β true wordA (setA β) (univ.image β) +
      total G a P β false wordB S (univ.image β) ≤
        2 ^ n * mean P (noConflict G) := by
  have LA := layoutA h3 size
  have EA := exactA (β := β) h3
  have LB : Layout β wordB S := by
    rcases hS with rfl | ⟨rfl, -⟩
    · exact ⟨by simp, by simp, by simp, size⟩
    · exact layoutB h3 size
  have EB : Exact β false wordB S := by
    rcases hS with rfl | ⟨rfl, -⟩
    · exact Exact.empty
    · exact exactB
  rw [total, total, ← mean_add, ← mean_mul_left]
  refine mean_mono h.nonneg fun x _ ↦ ?_
  set A := ∏ j ∈ univ.image β, weight G a P β true wordA (setA β) j x with hA
  set B := ∏ j ∈ univ.image β, weight G a P β false wordB S j x with hB
  set N := clean G a β (univ.image β) x with hN
  have two : (0 : ℝ) ≤ 2 ^ n := by positivity
  have N1 : N ≤ 1 := by
    rw [hN, clean]
    split_ifs <;> norm_num
  have N0 : 0 ≤ N := clean_nonneg _ x
  have A1 : A ≤ 2 ^ n := prod_weight_le h LA EA x
  have B1 : B ≤ 2 ^ n := prod_weight_le h LB EB x
  -- The two products are not both positive.
  have excl : A = 0 ∨ B = 0 := by
    by_contra! h4
    have m0 := mem_image_of_mem β (mem_univ 0)
    have sA := state (prod_ne_zero_iff.mp h4.1 (β 0) m0)
    have sB := state (prod_ne_zero_iff.mp h4.2 (β 0) m0)
    obtain ⟨p, hp⟩ : ∃ p : ZMod n, ∀ i ∈ rows β (β 0), a i (x i) = false → i = p ∨ i = p - 1 := by
      rcases sA with sA | ⟨s, -, -, sA, -⟩
      · exact ⟨0, fun i hi h' ↦ absurd ((sA i hi).symm.trans h') (by simp)⟩
      · refine ⟨s.1, fun i hi h' ↦ ?_⟩
        have := (sA i hi).symm.trans h'
        simp only [wordA, Bool.not_eq_false', decide_eq_true_eq] at this
        exact this.imp_right And.right
    rcases hS with rfl | ⟨rfl, h5⟩
    · rcases sB with sB | ⟨s, hs, -⟩
      · rcases sA with sA | ⟨s, hs, hj, sA, -⟩
        · have h0 := mem_rows (β := β).mpr (rfl : β 0 = β 0)
          exact absurd ((sA 0 h0).symm.trans (sB 0 h0)) (by simp)
        · have h0 := mem_rows (β := β).mpr ((LA.next s hs).trans hj)
          have := (sA _ h0).symm.trans (sB _ h0)
          rw [LA.right s hs] at this
          exact absurd this (by simp)
      · simp at hs
    · obtain ⟨q, hq⟩ : ∃ q : ZMod n, ∀ i ∈ rows β (β 0), a i (x i) = true → i = q := by
        rcases sB with sB | ⟨s, -, -, sB, -⟩
        · exact ⟨0, fun i hi h' ↦ absurd ((sB i hi).symm.trans h') (by simp)⟩
        · refine ⟨s.1 + 1, fun i hi h' ↦ ?_⟩
          simpa [wordB] using (sB i hi).symm.trans h'
      have h6 : rows β (β 0) ⊆ {p, p - 1, q} := fun i hi ↦ by
        simp only [mem_insert, mem_singleton]
        cases hc : a i (x i)
        · exact (hp i hi hc).elim .inl (.inr ∘ .inl)
        · exact .inr (.inr (hq i hi hc))
      have := (card_le_card h6).trans card_le_three
      have := h5 0
      omega
  rw [noConflict]
  split_ifs with hc
  · rcases excl with e | e <;> rw [e] <;> nlinarith
  · have zA : A * N = 0 := by
      by_contra h4
      exact hc (no_conflict EA (left_ne_zero_of_mul h4) (right_ne_zero_of_mul h4))
    have zB : B * N = 0 := by
      by_contra h4
      exact hc (no_conflict EB (left_ne_zero_of_mul h4) (right_ne_zero_of_mul h4))
    rw [zA, zB]
    simp

end Bound

end ClearRows.RingBlocks
