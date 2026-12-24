module

public import FreeLabel.Variance
public import TwoInequalities.OnePartner
import FreeLabel.Signs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# Blocks, and labels with all partners in one row

A block is a set of labels in which any two labels in different rows are in conflict, and no label
has other partners. If every label is in a block or has all its partners in one row, the count is a
matching sum, in which the rows and the blocks are the points. The path identity then shows that two
labels of a row are blocked independently or with a negative correlation, unless they have their
partners in the same row or block.
-/

@[expose] public section

namespace FreeLabel

open Finset Function TwoInequalities
open scoped Classical

variable {R : Type*} {L : R → Type*} {β : Type*}

/-- `block v` is the block of the label `v`, if there is one. The other labels have all their
partners in one row. -/
structure IsBlocks (G : SimpleGraph (Σ r, L r)) (block : (Σ r, L r) → Option β) : Prop where
  inside : ∀ u v b, block u = some b → block v = some b → u.1 ≠ v.1 → G.Adj u v
  closed : ∀ u v b, block u = some b → G.Adj u v → v.1 ≠ u.1 → block v = some b
  one : ∀ u v w, block u = none → G.Adj u v → G.Adj u w → v.1 ≠ u.1 → w.1 ≠ u.1 → v.1 = w.1

/-- The masses without the labels in the blocks of `F`. -/
noncomputable def without (block : (Σ r, L r) → Option β) (F : Finset β) (m : (Σ r, L r) → ℝ)
    (v : Σ r, L r) : ℝ := if ∃ b ∈ F, block v = some b then 0 else m v

variable [Fintype R] [∀ r, Fintype (L r)] {G : SimpleGraph (Σ r, L r)} {m m' : (Σ r, L r) → ℝ}
  {z : R → ℝ} {A B : Finset R} {block : (Σ r, L r) → Option β} {F : Finset β} {i : R}

theorem total_congr_mass (h : ∀ v : Σ r, L r, v.1 ∈ A → m v = m' v)
    (f : (∀ r, Option (L r)) → ℝ) : total G m z A f = total G m' z A f := by
  have h1 : factor m z A = factor m' z A := by
    funext r o
    cases o with
    | none => rfl
    | some a =>
      simp only [factor]
      split_ifs with hr
      exacts [h ⟨r, a⟩ hr, rfl]
  rw [total, total, h1]

omit [Fintype R] [∀ r, Fintype (L r)] in
theorem without_empty : without block ∅ m = m := by
  funext v
  simp [without]

omit [Fintype R] [∀ r, Fintype (L r)] in
theorem without_of_none {v : Σ r, L r} (h : block v = none) : without block F m v = m v :=
  ite_eq_right (by simp [h])

/-- A label of a block is free if no label of the block is chosen. -/
theorem IsBlocks.total_free_mul (hG : IsBlocks G block) {v : Σ r, L r} {b : β}
    (hv : block v = some b) (hA : v.1 ∉ A) (f : (∀ r, Option (L r)) → ℝ) :
    total G (without block F m) z A (fun x ↦ isFree G v x * f x) =
      total G (without block (insert b F) m) z A f := by
  refine sum_congr rfl fun x _ ↦ ?_
  rw [← mul_assoc]
  congr 1
  by_cases hx : ∀ r ∉ A, x r = none
  swap
  · push Not at hx
    obtain ⟨r, hr, hx⟩ := hx
    simp [prod_factor_eq_zero hr hx]
  by_cases hc : Compatible G x
  swap
  · simp [hc]
  rw [ite_eq_left hc, ite_eq_left hc]
  by_cases hf : Free G x v
  · rw [isFree, ite_eq_left hf, mul_one]
    refine prod_congr rfl fun r _ ↦ ?_
    cases hr : x r with
    | none => rfl
    | some a =>
      simp only [factor]
      congr 1
      have hrA : r ∈ A := by
        by_contra h
        simp [hx r h] at hr
      have hne : r ≠ v.1 := ne_of_mem_of_not_mem hrA hA
      have hb : block ⟨r, a⟩ ≠ some b := fun h ↦
        hf r hne a hr (hG.inside v ⟨r, a⟩ b hv h hne.symm)
      simp only [without, mem_insert, exists_eq_or_imp, hb, false_or]
  · rw [isFree, ite_eq_right hf, mul_zero]
    unfold Free at hf
    push Not at hf
    obtain ⟨s, hs, a, ha, hadj⟩ := hf
    refine (prod_eq_zero (mem_univ s) ?_).symm
    rw [Option.mem_def.mp ha]
    have h1 := hG.closed v ⟨s, a⟩ b hv hadj hs
    simp [factor, without, h1]

/-- The label `v` is not free. -/
noncomputable def isBlocked (G : SimpleGraph (Σ r, L r)) (v : Σ r, L r)
    (x : ∀ r, Option (L r)) : ℝ :=
  1 - isFree G v x

omit [Fintype R] [∀ r, Fintype (L r)] in
/-- A choice in another row that is not in conflict with `v`. -/
theorem isFree_update {v : Σ r, L r} {j : R} {a : L j} (h : j ≠ v.1 → ¬ G.Adj v ⟨j, a⟩)
    {x : ∀ r, Option (L r)} (hx : x j = none) :
    isFree G v (update x j (some a)) = isFree G v x := by
  have : Free G (update x j (some a)) v ↔ Free G x v := by
    constructor
    · intro hf s hs b hb
      have hsj : s ≠ j := by
        rintro rfl
        simp [hx] at hb
      exact hf s hs b (by rwa [update_of_ne hsj])
    · intro hf s hs b hb
      by_cases hsj : s = j
      · subst hsj
        rw [update_self, Option.mem_some_iff] at hb
        exact hb ▸ h hs
      · rw [update_of_ne hsj] at hb
        exact hf s hs b hb
  simp only [isFree, this]

/-- A label with all its partners in the row `j` is blocked by at most one label. The partners have
no partners in the rows of `A`. -/
theorem total_blocked_mul {v : Σ r, L r} {j : R} (hj : j ∈ A) (hvj : j ≠ v.1)
    (one : ∀ u, G.Adj v u → u.1 ≠ v.1 → u.1 = j)
    (back : ∀ u w, G.Adj v u → u.1 ≠ v.1 → G.Adj u w → w.1 ≠ u.1 → w.1 ∉ A)
    (f : (∀ r, Option (L r)) → ℝ)
    (hf : ∀ a, G.Adj v ⟨j, a⟩ → ∀ x, x j = none → f (update x j (some a)) = f x) :
    total G m z A (fun x ↦ isBlocked G v x * f x) =
      (∑ a, conflict G v ⟨j, a⟩ * m ⟨j, a⟩) * total G m z (A.erase j) f := by
  have h1 : ∀ x, isBlocked G v x = ∑ a, conflict G v ⟨j, a⟩ * chosen ⟨j, a⟩ x := by
    intro x
    by_cases h : Free G x v
    · rw [isBlocked, isFree, ite_eq_left h, sub_self, eq_comm]
      refine sum_eq_zero fun a _ ↦ ?_
      by_contra hne
      obtain ⟨h2, h3⟩ := mul_ne_zero_iff.mp hne
      obtain ⟨h4, h5⟩ := adj_of_conflict_ne_zero h2
      refine h j hvj a ?_ h5
      by_contra h6
      exact h3 (ite_eq_right h6)
    · rw [isBlocked, isFree, ite_eq_right h, sub_zero]
      unfold Free at h
      push Not at h
      obtain ⟨s, hs, b, hb, hadj⟩ := h
      obtain rfl : s = j := one ⟨s, b⟩ hadj hs
      rw [sum_eq_single b]
      · rw [conflict, ite_eq_left ⟨hs, hadj⟩, one_mul, chosen]
        exact (ite_eq_left (Option.mem_def.mp hb)).symm
      · intro a _ ha
        rw [chosen, ite_eq_right, mul_zero]
        intro h'
        exact ha (Option.some_injective _ (h'.symm.trans hb))
      · exact fun h ↦ absurd (mem_univ b) h
  simp only [h1, sum_mul, mul_assoc]
  rw [total_sum]
  refine sum_congr rfl fun a _ ↦ ?_
  by_cases h : conflict G v ⟨j, a⟩ = 0
  · rw [h, zero_mul, zero_mul]
  obtain ⟨-, hadj⟩ := adj_of_conflict_ne_zero h
  congr 1
  rw [total_chosen_mul (u := ⟨j, a⟩) hj]
  congr 1
  refine total_congr fun x hx ↦ ?_
  have hfree : Free G x ⟨j, a⟩ := by
    intro s hs b hb hadj'
    rw [hx s fun h ↦ back ⟨j, a⟩ ⟨s, b⟩ hadj hvj hadj' hs (mem_of_mem_erase h)] at hb
    simp at hb
  rw [ite_eq_left hfree]
  exact hf a hadj x (hx j (notMem_erase j A))

/-! ### The count is a matching sum -/

/-- The mass of the labels of a row that are in no block. -/
noncomputable def rest (block : (Σ r, L r) → Option β) (m : (Σ r, L r) → ℝ) (r : R) : ℝ :=
  ∑ a, if block ⟨r, a⟩ = none then m ⟨r, a⟩ else 0

/-- The mass of the labels of a row in the block `b`. -/
noncomputable def share (block : (Σ r, L r) → Option β) (m : (Σ r, L r) → ℝ) (r : R) (b : β) : ℝ :=
  ∑ a, if block ⟨r, a⟩ = some b then m ⟨r, a⟩ else 0

/-- The mass of a row, or `1` for a block. -/
noncomputable def pointMass (block : (Σ r, L r) → Option β) (m : (Σ r, L r) → ℝ) (z : R → ℝ) :
    R ⊕ β → ℝ
  | .inl r => z r + rest block m r
  | .inr _ => 1

/-- The link masses between rows, without the blocks, and the shares of the blocks, with a minus
sign. -/
noncomputable def pairMass (G : SimpleGraph (Σ r, L r)) (block : (Σ r, L r) → Option β)
    (m : (Σ r, L r) → ℝ) : R ⊕ β → R ⊕ β → ℝ
  | .inl r, .inl s => link G (fun v ↦ if block v = none then m v else 0) r s
  | .inl r, .inr b => -share block m r b
  | .inr b, .inl r => -share block m r b
  | .inr _, .inr _ => 0

omit [Fintype R] in
theorem pairMass_symm (p q : R ⊕ β) : pairMass G block m p q = pairMass G block m q p := by
  rcases p with r | b <;> rcases q with s | c
  · exact link_symm (G := G) (m := fun v ↦ if block v = none then m v else 0) r s
  all_goals rfl

/-- The expansion of the count at one row. -/
theorem IsBlocks.count_eq [Fintype β] (hG : IsBlocks G block) {j : R} (hj : j ∈ A) :
    count G (without block F m) z A =
      (z j + rest block m j) * count G (without block F m) z (A.erase j) -
        ∑ c ∈ A.erase j, link G (fun v ↦ if block v = none then m v else 0) j c *
          count G (without block F m) z ((A.erase j).erase c) +
        ∑ b ∈ Fᶜ, share block m j b * count G (without block (insert b F) m) z (A.erase j) := by
  set M := without block F m with hM
  have h1 : ∀ a, M ⟨j, a⟩ * (count G M z (A.erase j) - blocked G M z (A.erase j) ⟨j, a⟩) =
      (if block ⟨j, a⟩ = none then m ⟨j, a⟩ else 0) * count G M z (A.erase j) -
        ∑ c ∈ A.erase j, ∑ a', (if block ⟨j, a⟩ = none then m ⟨j, a⟩ else 0) *
          (conflict G ⟨j, a⟩ ⟨c, a'⟩ * (if block ⟨c, a'⟩ = none then m ⟨c, a'⟩ else 0)) *
            count G M z ((A.erase j).erase c) +
        ∑ b ∈ Fᶜ, (if block ⟨j, a⟩ = some b then m ⟨j, a⟩ else 0) *
          count G (without block (insert b F) m) z (A.erase j) := by
    intro a
    rw [← total_free]
    change M ⟨j, a⟩ * total G M z (A.erase j) (isFree G ⟨j, a⟩) = _
    cases hb : block ⟨j, a⟩ with
    | some b =>
      have h2 := hG.total_free_mul (F := F) (m := m) (z := z) hb (notMem_erase j A) fun _ ↦ 1
      simp only [mul_one] at h2
      simp only [reduceCtorEq, ite_false, zero_mul, sum_const_zero, sub_zero, zero_add,
        Option.some.injEq, ite_mul]
      rw [sum_ite_eq, hM, h2]
      by_cases hF : b ∈ F
      · rw [ite_eq_right (by simpa using hF), without, ite_eq_left ⟨b, hF, hb⟩, zero_mul]
      · rw [ite_eq_left (by simpa using hF), without, ite_eq_right, count]
        rintro ⟨c, hc, hc'⟩
        rw [hb, Option.some_inj] at hc'
        exact hF (hc' ▸ hc)
    | none =>
      have hMa : M ⟨j, a⟩ = m ⟨j, a⟩ := without_of_none hb
      simp only [reduceCtorEq, ite_false, zero_mul, sum_const_zero, add_zero, ite_true, hMa]
      have partner : ∀ u, G.Adj ⟨j, a⟩ u → u.1 ≠ j → block u = none := by
        intro u hadj hu
        by_contra h
        obtain ⟨b, h⟩ := Option.ne_none_iff_exists'.mp h
        rw [hG.closed u ⟨j, a⟩ b h hadj.symm hu.symm] at hb
        exact Option.some_ne_none b hb
      have h3 : total G M z (A.erase j) (isFree G ⟨j, a⟩) = count G M z (A.erase j) -
          total G M z (A.erase j) (fun x ↦ isBlocked G ⟨j, a⟩ x * 1) := by
        simp only [mul_one, isBlocked, count, total, ← sum_sub_distrib]
        exact sum_congr rfl fun x _ ↦ by ring
      rw [h3, mul_sub, sub_right_inj]
      by_cases hk : ∃ u, G.Adj ⟨j, a⟩ u ∧ u.1 ≠ j ∧ u.1 ∈ A
      · obtain ⟨⟨k, a₀⟩, hadj, hkj, hkA⟩ := hk
        have only : ∀ u, G.Adj ⟨j, a⟩ u → u.1 ≠ j → u.1 = k := fun u h h' ↦
          hG.one ⟨j, a⟩ u ⟨k, a₀⟩ hb h hadj h' hkj
        have hkA' : k ∈ A.erase j := mem_erase.mpr ⟨hkj, hkA⟩
        rw [total_blocked_mul hkA' hkj only (fun u w h h' h'' h3 ↦ ?_) _ fun _ _ _ _ ↦ rfl,
          sum_eq_single k, sum_mul, mul_sum]
        · refine sum_congr rfl fun a' _ ↦ ?_
          by_cases hc : conflict G ⟨j, a⟩ ⟨k, a'⟩ = 0
          · simp [hc]
          obtain ⟨h4, h5⟩ := adj_of_conflict_ne_zero hc
          have h6 := partner _ h5 h4
          rw [ite_eq_left h6, hM, without_of_none h6]
          exact (mul_assoc _ _ _).symm
        · intro c _ hck
          refine sum_eq_zero fun a' _ ↦ ?_
          by_cases hc : conflict G ⟨j, a⟩ ⟨c, a'⟩ = 0
          · simp [hc]
          obtain ⟨h4, h5⟩ := adj_of_conflict_ne_zero hc
          exact absurd (only _ h5 h4) hck
        · exact fun h ↦ absurd hkA' h
        · rw [hG.one u w ⟨j, a⟩ (partner u h h') h'' h.symm h3 (Ne.symm h')]
          exact notMem_erase j A
      · push Not at hk
        rw [total_congr (g := fun _ ↦ 0) fun x hx ↦ ?_, sum_eq_zero fun c hc ↦ ?_]
        · simp [total]
        · refine sum_eq_zero fun a' _ ↦ ?_
          have : conflict G ⟨j, a⟩ ⟨c, a'⟩ = 0 := ite_eq_right fun h ↦
            hk ⟨c, a'⟩ h.2 h.1 (mem_of_mem_erase hc)
          simp [this]
        · have hfree : Free G x ⟨j, a⟩ := by
            intro s hs b' hb' hadj
            rw [hx s fun h ↦ hk ⟨s, b'⟩ hadj hs (mem_of_mem_erase h)] at hb'
            simp at hb'
          rw [isBlocked, isFree, ite_eq_left hfree, sub_self, zero_mul]
  rw [FreeLabel.count_eq hj, sum_congr rfl fun a _ ↦ h1 a, sum_add_distrib, sum_sub_distrib,
    ← sum_mul, sum_comm, sum_comm (s := univ) (t := Fᶜ)]
  have h2 : ∀ c, ∑ a, ∑ a', (if block ⟨j, a⟩ = none then m ⟨j, a⟩ else 0) *
      (conflict G ⟨j, a⟩ ⟨c, a'⟩ * (if block ⟨c, a'⟩ = none then m ⟨c, a'⟩ else 0)) *
        count G M z ((A.erase j).erase c) =
        link G (fun v ↦ if block v = none then m v else 0) j c *
          count G M z ((A.erase j).erase c) := fun c ↦ by
    simp only [link, sum_mul]
  simp only [h2]
  simp only [← sum_mul, share, rest]
  ring

/-! The next lemmas hold for all ways to decide equality. -/

section Points

variable {ι κ : Type*} {D : DecidableEq (ι ⊕ κ)} {A : Finset ι} {T : Finset κ}

theorem erase_inl (j : ι) : (A.disjSum T).erase (Sum.inl j) = (A.erase j).disjSum T := by
  ext (r | c) <;> simp

theorem erase_inr (b : κ) : (A.disjSum T).erase (Sum.inr b) = A.disjSum (T.erase b) := by
  ext (r | c) <;> simp

theorem disjSum_insert (b : κ) :
    A.disjSum (insert b T) = insert (Sum.inr b) (A.disjSum T) := by
  ext (r | c) <;> simp

end Points

/-- **The count is a matching sum.** -/
theorem IsBlocks.count_eq_matchingSum [Fintype β] (hG : IsBlocks G block) :
    count G (without block F m) z A =
      matchingSum (pointMass block m z) (pairMass G block m) (A.disjSum Fᶜ) := by
  induction hn : #A using Nat.strong_induction_on generalizing A F with
  | _ n ih =>
    subst hn
    obtain rfl | ⟨j, hj⟩ := A.eq_empty_or_nonempty
    · rw [count_empty]
      have h : ∀ T : Finset β, matchingSum (pointMass block m z) (pairMass G block m)
          ((∅ : Finset R).disjSum T) = 1 := by
        intro T
        induction T using Finset.induction_on with
        | empty => simp [matchingSum_empty]
        | insert b T hb ih =>
          rw [disjSum_insert, matchingSum_insert pairMass_symm (by simpa using hb), ih, sum_eq_zero]
          · simp [pointMass]
          · rintro (r | c) hc
            · simp at hc
            · simp [pairMass]
      exact (h _).symm
    have hlt := card_erase_lt_of_mem hj
    have hmem : Sum.inl j ∈ A.disjSum Fᶜ := by simpa using hj
    rw [hG.count_eq hj, matchingSum_eq pairMass_symm hmem, expansion, erase_inl, sum_disjSum,
      ih _ hlt rfl]
    simp only [erase_inl, erase_inr, ← compl_insert, pointMass, pairMass, neg_mul, sum_neg_distrib]
    rw [sum_congr rfl fun c hc ↦ by rw [ih _ ((card_erase_lt_of_mem hc).trans hlt) rfl],
      sum_congr (s₁ := Fᶜ) rfl fun b _ ↦ by rw [ih _ hlt rfl]]
    ring

end FreeLabel
