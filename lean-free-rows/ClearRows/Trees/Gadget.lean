module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Trees of rows

Every row has the labels `0`, `1`, `2`, with the weights `w i`. A pair `(i, u)` is the label `u` of
the row `i`, and `c a b` says that the labels `a` and `b` are in conflict. The labels in `A` are
those that will be in conflict with one more label, outside the system.

* `Gadget`: a system with loads at most `1 / 2`, in which the probability of no conflict is `y`
  times the probability of no conflict and no label in `A`.
* `Gadget.join`: two systems side by side.
* `Gadget.root`: one more row, with a system on the label `1` and one on the label `2`.
-/

@[expose] public section

namespace ClearRows.Trees

open Finset

open scoped Classical

noncomputable section

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- The probability of `p`. -/
def pr (w : I → Fin 3 → ℝ) (p : (I → Fin 3) → Prop) : ℝ :=
  ∑ x : I → Fin 3, (∏ i, w i (x i)) * if p x then 1 else 0

variable {w : I → Fin 3 → ℝ} {w' : J → Fin 3 → ℝ} {p q : (I → Fin 3) → Prop}

lemma pr_congr (h : ∀ x, p x ↔ q x) : pr w p = pr w q := by
  rw [show p = q from funext fun x ↦ propext (h x)]

lemma pr_mono (h0 : ∀ i u, 0 ≤ w i u) (h : ∀ x, p x → q x) : pr w p ≤ pr w q := by
  refine sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun i _ ↦ h0 i _)
  split_ifs with h1 h2 h2
  exacts [le_rfl, absurd (h x h1) h2, zero_le_one, le_rfl]

/-- The probability of `p` without `q`. -/
lemma pr_diff (h : ∀ x, q x → p x) : pr w (fun x ↦ p x ∧ ¬ q x) = pr w p - pr w q := by
  rw [pr, pr, pr, ← sum_sub_distrib]
  refine sum_congr rfl fun x _ ↦ ?_
  by_cases h1 : q x
  · simp [h1, h x h1]
  · by_cases h2 : p x <;> simp [h1, h2]

/-- Two systems side by side are independent. -/
lemma pr_join (p : (I → Fin 3) → Prop) (q : (J → Fin 3) → Prop) :
    pr (Sum.elim w w') (fun x ↦ p (x ∘ Sum.inl) ∧ q (x ∘ Sum.inr)) = pr w p * pr w' q := by
  rw [pr, pr, pr, sum_mul_sum, ← Fintype.sum_prod_type',
    ← (Equiv.sumArrowEquivProdArrow I J (Fin 3)).symm.sum_comp]
  refine sum_congr rfl fun x _ ↦ ?_
  have e1 : (Equiv.sumArrowEquivProdArrow I J (Fin 3)).symm x ∘ Sum.inl = x.1 := rfl
  have e2 : (Equiv.sumArrowEquivProdArrow I J (Fin 3)).symm x ∘ Sum.inr = x.2 := rfl
  rw [e1, e2, Fintype.prod_sum_type]
  change (∏ i, w i (x.1 i)) * (∏ j, w' j (x.2 j)) * _ = _
  by_cases h1 : p x.1 <;> by_cases h2 : q x.2 <;> simp [h1, h2]

/-- The label of the first row is drawn first. -/
lemma pr_root (r : Fin 3 → ℝ) (p : (Unit ⊕ I → Fin 3) → Prop) :
    pr (Sum.elim (fun _ ↦ r) w) p = ∑ a, r a * pr w fun x ↦ p (Sum.elim (fun _ ↦ a) x) := by
  rw [pr, ← (Equiv.sumArrowEquivProdArrow Unit I (Fin 3)).symm.sum_comp, Fintype.sum_prod_type,
    ← (Equiv.funUnique Unit (Fin 3)).symm.sum_comp]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [pr, mul_sum]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [Fintype.prod_sum_type, ← mul_assoc]
  have e : (Equiv.sumArrowEquivProdArrow Unit I (Fin 3)).symm
      ((Equiv.funUnique Unit (Fin 3)).symm a, x) = Sum.elim (fun _ ↦ a) x := by
    funext i
    rcases i with i | i <;> rfl
  rw [e]
  simp

/-- No two chosen labels are in conflict. -/
def Ok (c : I × Fin 3 → I × Fin 3 → Prop) (x : I → Fin 3) : Prop := ∀ i j, ¬ c (i, x i) (j, x j)

/-- No chosen label is in `A`. -/
def Off (A : I × Fin 3 → Prop) (x : I → Fin 3) : Prop := ∀ i, ¬ A (i, x i)

/-- The weight of the labels in `A`. -/
def wt (w : I → Fin 3 → ℝ) (A : I × Fin 3 → Prop) : ℝ :=
  ∑ i, ∑ u, w i u * if A (i, u) then 1 else 0

/-- The conditions for the weights and the conflicts. -/
structure Valid (w : I → Fin 3 → ℝ) (c : I × Fin 3 → I × Fin 3 → Prop) : Prop where
  nonneg : ∀ i u, 0 ≤ w i u
  sum_one : ∀ i, ∑ u, w i u = 1
  symm : ∀ a b, c a b → c b a
  row : ∀ i u v, ¬ c (i, u) (i, v)
  load_le : ∀ a, wt w (c a) ≤ 1 / 2

/-- A system with attached labels `A`. -/
structure Gadget (m y : ℝ) (w : I → Fin 3 → ℝ) (c : I × Fin 3 → I × Fin 3 → Prop)
    (A : I × Fin 3 → Prop) : Prop extends Valid w c where
  free : ∀ a b, A a → ¬ c a b
  wt_le : wt w A ≤ m
  pos : 0 < pr w fun x ↦ Ok c x ∧ Off A x
  eq : pr w (Ok c) = y * pr w fun x ↦ Ok c x ∧ Off A x

/-- The conflicts of two systems side by side. -/
def joinC (c : I × Fin 3 → I × Fin 3 → Prop) (c' : J × Fin 3 → J × Fin 3 → Prop) :
    (I ⊕ J) × Fin 3 → (I ⊕ J) × Fin 3 → Prop
  | (.inl i, u), (.inl j, v) => c (i, u) (j, v)
  | (.inr i, u), (.inr j, v) => c' (i, u) (j, v)
  | _, _ => False

/-- The attached labels of two systems side by side. -/
def joinA (A : I × Fin 3 → Prop) (A' : J × Fin 3 → Prop) : (I ⊕ J) × Fin 3 → Prop
  | (.inl i, u) => A (i, u)
  | (.inr j, u) => A' (j, u)

/-- The conflicts with one more row, if its label `a` is in conflict with the labels in `t a`. -/
def rootC (c : I × Fin 3 → I × Fin 3 → Prop) (t : Fin 3 → I × Fin 3 → Prop) :
    (Unit ⊕ I) × Fin 3 → (Unit ⊕ I) × Fin 3 → Prop
  | (.inl _, _), (.inl _, _) => False
  | (.inl _, a), (.inr i, u) => t a (i, u)
  | (.inr i, u), (.inl _, a) => t a (i, u)
  | (.inr i, u), (.inr j, v) => c (i, u) (j, v)

/-- The label `0` of the new row. -/
def rootA : (Unit ⊕ I) × Fin 3 → Prop
  | (.inl _, a) => a = 0
  | _ => False

/-- The label `1` is in conflict with `A`, and the label `2` with `A'`. -/
def two (A : I × Fin 3 → Prop) (A' : J × Fin 3 → Prop) (a : Fin 3) : (I ⊕ J) × Fin 3 → Prop :=
  if a = 1 then joinA A fun _ ↦ False else if a = 2 then joinA (fun _ ↦ False) A' else fun _ ↦ False

variable {c : I × Fin 3 → I × Fin 3 → Prop} {c' : J × Fin 3 → J × Fin 3 → Prop}
  {A : I × Fin 3 → Prop} {A' : J × Fin 3 → Prop} {m m' y y' : ℝ}

omit [DecidableEq I] [DecidableEq J] in
lemma wt_join (B : (I ⊕ J) × Fin 3 → Prop) : wt (Sum.elim w w') B =
    wt w (fun a ↦ B (.inl a.1, a.2)) + wt w' fun a ↦ B (.inr a.1, a.2) := by
  simp only [wt, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]

omit [DecidableEq I] in
lemma wt_false : wt w (fun _ ↦ False) = 0 := by simp [wt]

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
lemma ok_join (x : I ⊕ J → Fin 3) :
    Ok (joinC c c') x ↔ Ok c (x ∘ Sum.inl) ∧ Ok c' (x ∘ Sum.inr) := by
  refine ⟨fun h ↦ ⟨fun i j ↦ h (.inl i) (.inl j), fun i j ↦ h (.inr i) (.inr j)⟩, fun h i j ↦ ?_⟩
  rcases i with i | i <;> rcases j with j | j
  exacts [h.1 i j, id, id, h.2 i j]

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
lemma off_join (x : I ⊕ J → Fin 3) :
    Off (joinA A A') x ↔ Off A (x ∘ Sum.inl) ∧ Off A' (x ∘ Sum.inr) :=
  ⟨fun h ↦ ⟨fun i ↦ h (.inl i), fun i ↦ h (.inr i)⟩, fun h i ↦ i.rec h.1 h.2⟩

omit [DecidableEq I] [DecidableEq J] in
lemma Valid.join (h : Valid w c) (h' : Valid w' c') : Valid (Sum.elim w w') (joinC c c') := by
  refine ⟨fun i ↦ i.rec h.nonneg h'.nonneg, fun i ↦ i.rec h.sum_one h'.sum_one, ?_,
    fun i ↦ i.rec h.row h'.row, ?_⟩
  · rintro ⟨i | i, u⟩ ⟨j | j, v⟩ hab
    exacts [h.symm _ _ hab, hab, hab, h'.symm _ _ hab]
  · rintro ⟨i | i, u⟩ <;> rw [wt_join]
    · exact (congrArg _ wt_false).trans_le ((add_zero _).trans_le (h.load_le (i, u)))
    · exact (congrArg (· + _) wt_false).trans_le ((zero_add _).trans_le (h'.load_le (i, u)))

/-- **Two systems side by side.** -/
lemma Gadget.join (h : Gadget m y w c A) (h' : Gadget m' y' w' c' A') :
    Gadget (m + m') (y * y') (Sum.elim w w') (joinC c c') (joinA A A') := by
  have e : pr (Sum.elim w w') (fun x ↦ Ok (joinC c c') x ∧ Off (joinA A A') x) =
      (pr w fun x ↦ Ok c x ∧ Off A x) * pr w' fun x ↦ Ok c' x ∧ Off A' x := by
    rw [← pr_join]
    exact pr_congr fun x ↦ by rw [ok_join, off_join, and_and_and_comm]
  refine ⟨h.toValid.join h'.toValid, ?_, ?_, ?_, ?_⟩
  · rintro ⟨i | i, u⟩ ⟨j | j, v⟩ hA
    exacts [h.free _ _ hA, id, id, h'.free _ _ hA]
  · rw [wt_join]
    exact add_le_add h.wt_le h'.wt_le
  · rw [e]
    exact mul_pos h.pos h'.pos
  · rw [e, pr_congr ok_join, pr_join, h.eq, h'.eq]
    ring

omit [Fintype I] [DecidableEq I] in
lemma ok_root (t : Fin 3 → I × Fin 3 → Prop) (a : Fin 3) (x : I → Fin 3) :
    Ok (rootC c t) (Sum.elim (fun _ ↦ a) x) ↔ Ok c x ∧ Off (t a) x := by
  refine ⟨fun h ↦ ⟨fun i j ↦ h (.inr i) (.inr j), fun i ↦ h (.inl ()) (.inr i)⟩, fun h i j ↦ ?_⟩
  rcases i with i | i <;> rcases j with j | j
  exacts [id, h.2 j, h.2 i, h.1 i j]

/-- The conditions for a system with one more row. -/
lemma Valid.root (h : Gadget m y w c A) (h' : Gadget m' y' w' c' A') (hm : m ≤ 1 / 2)
    (hm' : m' ≤ 1 / 2) {r : Fin 3 → ℝ} (r0 : ∀ a, 0 ≤ r a) (r1 : ∑ a, r a = 1)
    (h1 : r 1 ≤ 1 / 2) (h2 : r 2 ≤ 1 / 2) :
    Valid (Sum.elim (fun _ : Unit ↦ r) (Sum.elim w w')) (rootC (joinC c c') (two A A')) := by
  have hv := h.toValid.join h'.toValid
  refine ⟨fun i ↦ i.rec (fun _ ↦ r0) hv.nonneg, fun i ↦ i.rec (fun _ ↦ r1) hv.sum_one, ?_,
    fun i ↦ i.rec (fun _ _ _ ↦ id) hv.row, ?_⟩
  · rintro ⟨i | i, u⟩ ⟨j | j, v⟩ hab
    exacts [hab, hab, hab, hv.symm _ _ hab]
  · -- The labels of the new row, and the labels of the old rows.
    have new (a : Fin 3) : wt (Sum.elim w w') (two A A' a) ≤ 1 / 2 := by
      rw [wt_join]
      fin_cases a
      · simp [two, wt]
      · simpa [two, joinA, wt] using h.wt_le.trans hm
      · simpa [two, joinA, wt] using h'.wt_le.trans hm'
    have old (b : (I ⊕ J) × Fin 3) : (∑ a, r a * if two A A' a b then 1 else 0) +
        wt (Sum.elim w w') (joinC c c' b) ≤ 1 / 2 := by
      have off (hb : ∀ d, ¬ joinC c c' b d) : wt (Sum.elim w w') (joinC c c' b) = 0 := by
        rw [show joinC c c' b = fun _ ↦ False from funext fun d ↦ propext (iff_false_intro (hb d)),
          wt_false]
      by_cases hA : joinA A A' b
      · rw [off fun d hd ↦ ?_, Fin.sum_univ_three]
        · rcases b with ⟨i | i, u⟩ <;> simp only [joinA] at hA
          · simpa [two, joinA, hA] using h1
          · simpa [two, joinA, hA] using h2
        · rcases b with ⟨i | i, u⟩ <;> rcases d with ⟨j | j, v⟩
          exacts [h.free _ _ hA hd, hd, hd, h'.free _ _ hA hd]
      · have e : (∑ a, r a * if two A A' a b then 1 else 0) = 0 := by
          rw [Fin.sum_univ_three]
          rcases b with ⟨i | i, u⟩ <;> simp only [joinA] at hA <;> simp [two, joinA, hA]
        rw [e, zero_add]
        exact hv.load_le b
    rintro ⟨i | i, u⟩ <;> rw [wt_join]
    · refine (congrArg (· + _) wt_false).trans_le ((zero_add _).trans_le (new u))
    · refine le_trans (le_of_eq (congrArg (· + _) ?_)) (old (i, u))
      change wt (fun _ : Unit ↦ r) (fun a ↦ two A A' a.2 (i, u)) = _
      simp [wt]

/-- The probability of no conflict, for each label of the new row. -/
lemma pr_two (h : Gadget m y w c A) (h' : Gadget m' y' w' c' A') :
    let P (a : Fin 3) := pr (Sum.elim w w') fun x ↦ Ok (joinC c c') x ∧ Off (two A A' a) x
    let N := (pr w fun x ↦ Ok c x ∧ Off A x) * pr w' fun x ↦ Ok c' x ∧ Off A' x
    P 0 = y * y' * N ∧ P 1 = y' * N ∧ P 2 = y * N := by
  have none {I : Type} (x : I → Fin 3) : Off (fun _ ↦ False) x := fun _ ↦ id
  refine ⟨?_, ?_, ?_⟩
  · refine (pr_congr fun x ↦ ?_).trans ((pr_join (Ok c) (Ok c')).trans ?_)
    · simp [two, none, ok_join]
    · rw [h.eq, h'.eq]
      ring
  · refine (pr_congr fun x ↦ ?_).trans ((pr_join (fun x ↦ Ok c x ∧ Off A x) (Ok c')).trans ?_)
    · simp [two, none, ok_join, off_join, and_right_comm]
    · rw [h'.eq]
      ring
  · refine (pr_congr fun x ↦ ?_).trans ((pr_join (Ok c) (fun x ↦ Ok c' x ∧ Off A' x)).trans ?_)
    · simp [two, none, ok_join, off_join, and_assoc]
    · rw [h.eq]
      ring

/-- **One more row**, with a system on the label `1` and one on the label `2`. -/
lemma Gadget.root (h : Gadget m y w c A) (h' : Gadget m' y' w' c' A') (hm : m ≤ 1 / 2)
    (hm' : m' ≤ 1 / 2) {r : Fin 3 → ℝ} (r0 : ∀ a, 0 ≤ r a) (r1 : ∑ a, r a = 1)
    (h1 : r 1 ≤ 1 / 2) (h2 : r 2 ≤ 1 / 2) (pos : 0 < r 1 * y' + r 2 * y) {z : ℝ}
    (hz : r 0 * (y * y') + (r 1 * y' + r 2 * y) = z * (r 1 * y' + r 2 * y)) :
    Gadget (r 0) z (Sum.elim (fun _ : Unit ↦ r) (Sum.elim w w')) (rootC (joinC c c') (two A A'))
      rootA := by
  have hN := mul_pos h.pos h'.pos
  obtain ⟨e0, e1, e2⟩ := pr_two h h'
  have all : pr (Sum.elim (fun _ : Unit ↦ r) (Sum.elim w w'))
      (Ok (rootC (joinC c c') (two A A'))) = (r 0 * (y * y') + (r 1 * y' + r 2 * y)) *
        ((pr w fun x ↦ Ok c x ∧ Off A x) * pr w' fun x ↦ Ok c' x ∧ Off A' x) := by
    simp only [pr_root, ok_root, Fin.sum_univ_three, e0, e1, e2]
    ring
  have off (a : Fin 3) (x : I ⊕ J → Fin 3) :
      Off rootA (Sum.elim (fun _ : Unit ↦ a) x) ↔ a ≠ 0 :=
    ⟨fun h ↦ h (.inl ()), fun h i ↦ i.rec (fun _ ↦ h) fun _ ↦ id⟩
  have some : pr (Sum.elim (fun _ : Unit ↦ r) (Sum.elim w w'))
      (fun x ↦ Ok (rootC (joinC c c') (two A A')) x ∧ Off rootA x) = (r 1 * y' + r 2 * y) *
        ((pr w fun x ↦ Ok c x ∧ Off A x) * pr w' fun x ↦ Ok c' x ∧ Off A' x) := by
    simp only [pr_root, ok_root, off, Fin.sum_univ_three, ne_eq, not_true_eq_false, and_false,
      not_false_eq_true, and_true, show (1 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 0 by decide, e1, e2]
    rw [show pr (Sum.elim w w') (fun _ ↦ False) = 0 by simp [pr]]
    ring
  refine ⟨Valid.root h h' hm hm' r0 r1 h1 h2, ?_, ?_, ?_, ?_⟩
  · rintro ⟨i | i, u⟩ ⟨j | j, v⟩ hA hab
    · exact hab
    · rw [show u = 0 from hA] at hab
      simp [rootC, two] at hab
    · exact hA
    · exact hA
  · rw [wt_join]
    refine le_of_eq ?_
    change wt (fun _ : Unit ↦ r) (fun a ↦ a.2 = 0) + wt (Sum.elim w w') (fun _ ↦ False) = r 0
    simp [wt]
  · rw [some]
    exact mul_pos pos hN
  · rw [all, some, hz, mul_assoc]

end

end ClearRows.Trees
