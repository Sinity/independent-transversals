module

public import ClearRows.Trees.Gadget
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The construction of the trees

`Has n y` says that there is a system with `n` rows and attached labels of weight at most `1 / 2`,
of value `y`.

* `Has.step`: one more row changes `y` to `1 + y`.
* `Has.square`: two more rows and four copies change `y` to `(1 + y / 3) ^ 2`.
* `exists_trees`: the systems of the theorem.
-/

@[expose] public section

namespace ClearRows.Trees

open Finset

open scoped Classical

variable {I : Type} [Fintype I] [DecidableEq I]

/-- There is a system with `n` rows and value `y`. -/
def Has (n : ℕ) (y : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (w : I → Fin 3 → ℝ)
    (c : I × Fin 3 → I × Fin 3 → Prop) (A : I × Fin 3 → Prop),
    Fintype.card I = n ∧ Gadget (1 / 2) y w c A

/-- The system without rows. -/
lemma gadget_empty : Gadget (1 / 2) 1 (fun (_ : Empty) _ ↦ 0) (fun _ _ ↦ False) fun _ ↦ False := by
  have h (p : (Empty → Fin 3) → Prop) (hp : ∀ x, p x) : pr (fun (_ : Empty) _ ↦ 0) p = 1 := by
    simp [pr, hp]
  have h1 := h (Ok fun _ _ ↦ False) fun _ i ↦ i.elim
  have h2 := h (fun x ↦ Ok (fun _ _ ↦ False) x ∧ Off (fun _ ↦ False) x)
    fun _ ↦ ⟨fun i ↦ i.elim, fun i ↦ i.elim⟩
  refine ⟨⟨fun i ↦ i.elim, fun i ↦ i.elim, fun _ _ ↦ id, fun i ↦ i.elim, fun a ↦ a.1.elim⟩,
    fun _ _ ↦ False.elim, by norm_num [wt], ?_, ?_⟩
  · rw [h2]
    exact one_pos
  · rw [h1, h2, one_mul]

/-- One more row, with half of it attached and a system on the other half. -/
lemma Gadget.step {y : ℝ} {w : I → Fin 3 → ℝ} {c : I × Fin 3 → I × Fin 3 → Prop}
    {A : I × Fin 3 → Prop} (h : Gadget (1 / 2) y w c A) :
    Gadget (1 / 2) (1 + y)
      (Sum.elim (fun _ : Unit ↦ ![1 / 2, 1 / 2, 0]) (Sum.elim w fun (_ : Empty) _ ↦ 0))
      (rootC (joinC c fun _ _ ↦ False) (two A fun _ ↦ False)) rootA :=
  h.root gadget_empty le_rfl le_rfl (r := ![1 / 2, 1 / 2, 0])
    (by intro a; fin_cases a <;> norm_num) (by norm_num [Fin.sum_univ_three]) (by norm_num)
    (by norm_num) (by norm_num) (by simp; ring)

lemma Has.step {n : ℕ} {y : ℝ} : Has n y → Has (n + 1) (1 + y) := by
  rintro ⟨I, _, _, w, c, A, hn, h⟩
  exact ⟨_, _, _, _, _, _, by simp [hn, add_comm], h.step⟩

lemma Has.square {n : ℕ} {y : ℝ} (hy : 0 < y) :
    Has n y → Has (2 * (1 + 2 * n)) ((1 + y / 3) ^ 2) := by
  rintro ⟨I, _, _, w, c, A, hn, h⟩
  have g := h.root h le_rfl le_rfl (r := ![1 / 4, 1 / 4, 1 / 2]) (z := 1 + y / 3)
    (by intro a; fin_cases a <;> norm_num) (by norm_num [Fin.sum_univ_three]) (by norm_num)
    (by norm_num) (by simp; positivity) (by simp; ring)
  have g' := g.join g
  rw [← sq, show (![1 / 4, 1 / 4, 1 / 2] : Fin 3 → ℝ) 0 + ![1 / 4, 1 / 4, 1 / 2] 0 = 1 / 2 by
    norm_num] at g'
  exact ⟨_, _, _, _, _, _, by simp [hn]; ring, g'⟩

/-- A chain. -/
lemma has_chain (n : ℕ) : Has n (n + 1) := by
  induction n with
  | zero => exact ⟨_, _, _, _, _, _, rfl, by simpa using gadget_empty⟩
  | succ n ih =>
    have h := ih.step
    rwa [show (1 : ℝ) + (n + 1) = (n + 1 : ℕ) + 1 by push_cast; ring] at h

/-- The trees after `k` steps from the chain with `17` rows. -/
lemma has_tree (k : ℕ) : ∃ (n : ℕ) (y : ℝ), 3 * n + 2 = 53 * 4 ^ k ∧ 9 * 2 ^ 2 ^ k ≤ y ∧
    Has n y := by
  induction k with
  | zero =>
    have h := has_chain 17
    norm_num at h
    exact ⟨17, 18, by norm_num, by norm_num, h⟩
  | succ k ih =>
    obtain ⟨n, y, hn, hy, h⟩ := ih
    have h0 : (0 : ℝ) < 9 * 2 ^ 2 ^ k := by positivity
    refine ⟨_, _, ?_, ?_, h.square (h0.trans_le hy)⟩
    · rw [pow_succ]
      omega
    · have h1 := pow_le_pow_left₀ h0.le hy 2
      rw [pow_succ 2 k, pow_mul]
      nlinarith

/-- Exactly one pair of chosen labels is in conflict. -/
def One (c : I × Fin 3 → I × Fin 3 → Prop) (x : I → Fin 3) : Prop :=
  ∃ i j, c (i, x i) (j, x j) ∧
    ∀ i' j', c (i', x i') (j', x j') → (i' = i ∧ j' = j) ∨ (i' = j ∧ j' = i)

/-- **The last row** has two labels, each with half of a row of its own. -/
lemma exists_of_has {n : ℕ} {y : ℝ} (hy : 0 < y) (h : Has n y) :
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (w : I → Fin 3 → ℝ)
      (c : I × Fin 3 → I × Fin 3 → Prop), Fintype.card I = 3 + 2 * n ∧ Valid w c ∧
      0 < pr w (Ok c) ∧ y * pr w (Ok c) ≤ pr w (One c) := by
  obtain ⟨I, _, _, w₀, c₀, A₀, hn, h₀⟩ := h
  have h := h₀.step
  set w := Sum.elim (fun _ : Unit ↦ ![1 / 2, 1 / 2, 0]) (Sum.elim w₀ _)
  set c := rootC (joinC c₀ _) (two A₀ _)
  set r : Fin 3 → ℝ := ![0, 1 / 2, 1 / 2] with hr
  have r0 (a : Fin 3) : 0 ≤ r a := by fin_cases a <;> norm_num [hr]
  have hv := Valid.root h h le_rfl le_rfl r0 (by norm_num [hr, Fin.sum_univ_three])
    (by norm_num [hr]) (by norm_num [hr])
  obtain ⟨e0, e1, e2⟩ := pr_two h h
  have hN := mul_pos h.pos h.pos
  set N := (pr w fun x ↦ Ok c x ∧ Off rootA x) * pr w fun x ↦ Ok c x ∧ Off rootA x
  -- The probability of no conflict.
  have all : pr (Sum.elim (fun _ : Unit ↦ r) (Sum.elim w w))
      (Ok (rootC (joinC c c) (two rootA rootA))) = (1 + y) * N := by
    simp only [pr_root, ok_root, Fin.sum_univ_three, e0, e1, e2]
    norm_num [hr]
    ring
  -- At most one label is in conflict with the label `a` of the last row.
  have unique (a : Fin 3) (b b' : (_ ⊕ _) × Fin 3) (hb : two (I := Unit ⊕ (I ⊕ Empty))
      (J := Unit ⊕ (I ⊕ Empty)) rootA rootA a b) (hb' : two rootA rootA a b') : b.1 = b'.1 := by
    rcases b with ⟨(_ | _) | (_ | _), u⟩ <;> rcases b' with ⟨(_ | _) | (_ | _), u'⟩ <;>
      fin_cases a <;> simp_all [two, joinA, rootA]
  have one (a : Fin 3) (x : (Unit ⊕ (I ⊕ Empty)) ⊕ (Unit ⊕ (I ⊕ Empty)) → Fin 3)
      (hx : Ok (joinC c c) x ∧ ¬ (Ok (joinC c c) x ∧ Off (two rootA rootA a) x)) :
      One (rootC (joinC c c) (two rootA rootA)) (Sum.elim (fun _ : Unit ↦ a) x) := by
    obtain ⟨h1, h2⟩ := hx
    obtain ⟨i, hi⟩ : ∃ i, two rootA rootA a (i, x i) := by
      by_contra h3
      exact h2 ⟨h1, fun i hi ↦ h3 ⟨i, hi⟩⟩
    refine ⟨.inl (), .inr i, hi, ?_⟩
    rintro (i' | i') (j' | j') hc
    · exact hc.elim
    · exact .inl ⟨rfl, congrArg _ (unique a _ _ hc hi)⟩
    · exact .inr ⟨congrArg _ (unique a _ _ hc hi), rfl⟩
    · exact (h1 _ _ hc).elim
  refine ⟨Unit ⊕ ((Unit ⊕ (I ⊕ Empty)) ⊕ (Unit ⊕ (I ⊕ Empty))), inferInstance, inferInstance,
    Sum.elim (fun _ ↦ r) (Sum.elim w w), rootC (joinC c c) (two rootA rootA), ?_, hv, ?_, ?_⟩
  · simp [hn]
    ring
  · rw [all]
    positivity
  · have w0 := (h.toValid.join h.toValid).nonneg
    have le (a : Fin 3) := pr_mono w0 (one a)
    have d (a : Fin 3) := pr_diff (w := Sum.elim w w) (p := Ok (joinC c c))
      (q := fun x ↦ Ok (joinC c c) x ∧ Off (two rootA rootA a) x) fun x hx ↦ hx.1
    have ok : pr (Sum.elim w w) (Ok (joinC c c)) = (1 + y) * (1 + y) * N :=
      (pr_congr fun x ↦ by simp [two, Off]).trans e0
    have l1 := le 1
    have l2 := le 2
    rw [d, ok] at l1 l2
    rw [all, pr_root, Fin.sum_univ_three]
    simp only [hr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul, zero_add]
    linarith

/-- **The systems of the theorem.** -/
theorem exists_trees (k : ℕ) :
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (w : I → Fin 3 → ℝ)
      (c : I × Fin 3 → I × Fin 3 → Prop), 3 * Fintype.card I = 106 * 4 ^ k + 5 ∧ Valid w c ∧
      0 < pr w (Ok c) ∧ 9 * 2 ^ 2 ^ k * pr w (Ok c) ≤ pr w (One c) := by
  obtain ⟨n, y, hn, hy, h⟩ := has_tree k
  obtain ⟨I, i1, i2, w, c, hI, hv, h0, h1⟩ :=
    exists_of_has ((by positivity : (0 : ℝ) < 9 * 2 ^ 2 ^ k).trans_le hy) h
  exact ⟨I, i1, i2, w, c, by omega, hv, h0, (mul_le_mul_of_nonneg_right hy h0.le).trans h1⟩

end ClearRows.Trees
