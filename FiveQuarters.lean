module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Ring

/-!
# Graphs with 5 / 4 of the least number of independent transversals

There are `n = k + 3` rows with four labels each. A label is a pair of two bits. The rows `inl i`
with `i ≤ k` are a part of a ring: the first bit is the direction. Each of the two rows `inr c` has
two labels `(true, d)`, which continue this ring in the direction `d`, and two labels `(false, q)`,
which are in conflict with such labels of the other row.

In an independent choice all directions are the same, and at least one of the two rows `inr c` has a
label with a direction (`independent_iff`). This leaves `2 * 5 * 2 ^ (k + 1)` choices (`count`).
-/

@[expose] public section

namespace FiveQuarters

open Finset
/-- The rows. -/
abbrev Row (k : ℕ) := Fin (k + 1) ⊕ Bool

/-- The labels. -/
abbrev Label := Bool × Bool

/-- The labels of the two last rows in the direction `d`: both have this direction, or only the row
`c`, and then the other row has the label `(false, q)`. -/
def ends (d : Bool) : Option (Bool × Bool) → Bool → Label
  | none, _ => (true, d)
  | some (c, q), c' => if c' = c then (true, d) else (false, q)

lemma ends_injective : ∀ d e e', ends d e false = ends d e' false → ends d e true = ends d e' true →
    e = e' := by decide

lemma exists_ends : ∀ (d : Bool) (a b : Label), (a.1 = true ∨ b.1 = true) →
    (a.1 = true → a.2 = d) → (b.1 = true → b.2 = d) →
      ∃ e, ends d e false = a ∧ ends d e true = b := by
  rintro d ⟨_ | _, q⟩ ⟨_ | _, q'⟩ h1 h2 h3
  · simp at h1
  · obtain rfl : q' = d := h3 rfl
    exact ⟨some (true, q), rfl, rfl⟩
  · obtain rfl : q = d := h2 rfl
    exact ⟨some (false, q'), rfl, rfl⟩
  · obtain rfl : q = d := h2 rfl
    obtain rfl : q' = q := h3 rfl
    exact ⟨none, rfl, rfl⟩

lemma ends_direction : ∀ d e c, (ends d e c).1 = true → (ends d e c).2 = d := by decide

lemma ends_or : ∀ d e, (ends d e false).1 = true ∨ (ends d e true).1 = true := by decide

open scoped Classical

variable {k : ℕ}

/-- The conflicts, from the end of one row to the beginning of the next one. -/
def Link : Row k × Label → Row k × Label → Prop
  | (.inl i, a), (.inl j, b) => j.val = i.val + 1 ∧ a.1 = true ∧ b.1 = false
  | (.inr _, a), (.inl j, b) => a = (true, true) ∧ j = 0 ∧ b.1 = false
  | (.inl i, a), (.inr _, b) => i = Fin.last k ∧ a.1 = true ∧ b = (true, false)
  | (.inr c, a), (.inr c', b) => c = false ∧ c' = true ∧ a.1 = false ∧ b.1 = false

/-- The graph. -/
def graph (k : ℕ) : SimpleGraph (Row k × Label) := .fromRel Link

lemma link_ne {p q : Row k × Label} (h : Link p q) : p.1 ≠ q.1 := by
  obtain ⟨i | c, a⟩ := p <;> obtain ⟨j | c', b⟩ := q
  · rintro h1
    obtain rfl := Sum.inl_injective h1
    exact absurd h.1 (by omega)
  · exact Sum.inl_ne_inr
  · exact Sum.inr_ne_inl
  · rintro h1
    obtain rfl := Sum.inr_injective h1
    exact absurd (h.1.symm.trans h.2.1) (by decide)

lemma adj_iff {p q : Row k × Label} : (graph k).Adj p q ↔ Link p q ∨ Link q p := by
  rw [graph, SimpleGraph.fromRel_adj, and_iff_right_iff_imp]
  rintro (h | h) rfl <;> exact link_ne h rfl

/-! ### The degrees -/

lemma card_le_two {p : Row k × Label} (t : Bool → Row k × Label)
    (h : ∀ q, (graph k).Adj p q → ∃ c, t c = q) : #{q | (graph k).Adj p q} ≤ 2 := by
  refine (card_le_card (t := univ.image t) fun q hq ↦ ?_).trans card_image_le
  obtain ⟨c, rfl⟩ := h q (mem_filter.mp hq).2
  exact mem_image_of_mem t (mem_univ c)

theorem degree_le (p : Row k × Label) : #{q | (graph k).Adj p q} ≤ 2 := by
  obtain ⟨i | c, d, e⟩ := p
  · cases d
    · by_cases hi : i = 0
      · refine card_le_two (fun c ↦ (.inr c, true, true)) fun q hq ↦ ?_
        obtain ⟨j | c, b⟩ := q <;> rcases adj_iff.mp hq with h | h
        · exact absurd h.2.1 (by simp)
        · exact absurd h.1 (by simp [hi])
        · exact absurd h.2.1 (by simp)
        · exact ⟨c, by rw [h.1]⟩
      · refine card_le_two (fun c ↦ (.inl ⟨i.val - 1, by omega⟩, true, c)) fun q hq ↦ ?_
        obtain ⟨j | c, b⟩ := q <;> rcases adj_iff.mp hq with h | h
        · exact absurd h.2.1 (by simp)
        · refine ⟨b.2, Prod.ext (congrArg Sum.inl (Fin.ext ?_)) (Prod.ext h.2.1.symm rfl)⟩
          have := h.1
          dsimp only
          omega
        · exact absurd h.2.1 (by simp)
        · exact absurd h.2.1 hi
    · by_cases hi : i = Fin.last k
      · refine card_le_two (fun c ↦ (.inr c, true, false)) fun q hq ↦ ?_
        obtain ⟨j | c, b⟩ := q <;> rcases adj_iff.mp hq with h | h
        · have h1 := h.1
          have h2 := j.isLt
          rw [hi, Fin.val_last] at h1
          omega
        · exact absurd h.2.2 (by simp)
        · exact ⟨c, by rw [h.2.2]⟩
        · exact absurd h.2.2 (by simp)
      · have hi' : i.val + 1 < k + 1 := by
          have h1 : i.val ≠ k := fun h1 ↦ hi (Fin.ext h1)
          omega
        refine card_le_two (fun c ↦ (.inl ⟨i.val + 1, hi'⟩, false, c)) fun q hq ↦ ?_
        obtain ⟨j | c, b⟩ := q <;> rcases adj_iff.mp hq with h | h
        · exact ⟨b.2, Prod.ext (congrArg Sum.inl (Fin.ext h.1.symm)) (Prod.ext h.2.2.symm rfl)⟩
        · exact absurd h.2.2 (by simp)
        · exact absurd h.1 hi
        · exact absurd h.2.2 (by simp)
  · cases d
    · refine card_le_two (fun q ↦ (.inr !c, false, q)) fun q hq ↦ ?_
      obtain ⟨j | c', b⟩ := q <;> rcases adj_iff.mp hq with h | h
      · exact absurd h.1 (by simp)
      · exact absurd h.2.2 (by simp)
      · exact ⟨b.2, Prod.ext (by rw [h.1, h.2.1]; rfl) (Prod.ext h.2.2.2.symm rfl)⟩
      · exact ⟨b.2, Prod.ext (by rw [h.1, h.2.1]; rfl) (Prod.ext h.2.2.1.symm rfl)⟩
    · cases e
      · refine card_le_two (fun q ↦ (.inl (Fin.last k), true, q)) fun q hq ↦ ?_
        obtain ⟨j | c', b⟩ := q <;> rcases adj_iff.mp hq with h | h
        · exact absurd h.1 (by simp)
        · exact ⟨b.2, Prod.ext (by rw [h.1]) (Prod.ext h.2.1.symm rfl)⟩
        · exact absurd h.2.2.1 (by simp)
        · exact absurd h.2.2.2 (by simp)
      · refine card_le_two (fun q ↦ (.inl 0, false, q)) fun q hq ↦ ?_
        obtain ⟨j | c', b⟩ := q <;> rcases adj_iff.mp hq with h | h
        · exact ⟨b.2, Prod.ext (by rw [h.2.1]) (Prod.ext h.2.2.symm rfl)⟩
        · exact absurd h.2.2 (by simp)
        · exact absurd h.2.2.1 (by simp)
        · exact absurd h.2.2.2 (by simp)

/-! ### The independent choices -/

/-- The choice for a direction, the labels of the last rows and the second bits of the others. -/
def choice (p : Bool × Option (Bool × Bool) × (Fin (k + 1) → Bool)) : Row k → Label
  | .inl i => (p.1, p.2.2 i)
  | .inr c => ends p.1 p.2.1 c

lemma choice_injective : Function.Injective (choice (k := k)) := by
  rintro ⟨d, e, f⟩ ⟨d', e', f'⟩ h
  obtain rfl : d = d' := congrArg Prod.fst (congrFun h (.inl 0))
  obtain rfl : e = e' := ends_injective d e e' (congrFun h (.inr false)) (congrFun h (.inr true))
  obtain rfl : f = f' := funext fun i ↦ congrArg Prod.snd (congrFun h (.inl i))
  rfl

theorem independent_iff (x : Row k → Label) :
    (∀ r s, ¬ (graph k).Adj (r, x r) (s, x s)) ↔ x ∈ Set.range (choice (k := k)) := by
  constructor
  · intro h
    have h' (r s : Row k) : ¬ Link (r, x r) (s, x s) := fun h1 ↦ h r s (adj_iff.mpr (.inl h1))
    have up (i j : Fin (k + 1)) (hij : i ≤ j) (hi : (x (.inl i)).1 = true) :
        (x (.inl j)).1 = true := by
      obtain ⟨j, hj⟩ := j
      induction j with
      | zero => rwa [show i = ⟨0, hj⟩ from Fin.ext (Nat.le_zero.mp hij)] at hi
      | succ j ih =>
        rcases Nat.lt_or_ge i.val (j + 1) with h1 | h1
        · by_contra h2
          exact h' (.inl ⟨j, by omega⟩) (.inl ⟨j + 1, hj⟩)
            ⟨rfl, ih (by omega) (Nat.lt_succ_iff.mp h1), Bool.eq_false_iff.mpr h2⟩
        · rwa [show i = ⟨j + 1, hj⟩ from Fin.ext (le_antisymm hij h1)] at hi
    have or : (x (.inr false)).1 = true ∨ (x (.inr true)).1 = true := by
      by_contra h1
      push Not at h1
      exact h' (.inr false) (.inr true)
        ⟨rfl, rfl, Bool.eq_false_iff.mpr h1.1, Bool.eq_false_iff.mpr h1.2⟩
    have direction (c : Bool) (hc : (x (.inr c)).1 = true) (i : Fin (k + 1)) :
        (x (.inr c)).2 = (x (.inl i)).1 := by
      cases h1 : (x (.inr c)).2
      · by_contra h2
        exact h' (.inl (Fin.last k)) (.inr c) ⟨rfl, up i _ (Fin.le_last i)
          (Bool.eq_true_of_not_eq_false (Ne.symm h2)), Prod.ext hc h1⟩
      · by_contra h2
        refine h' (.inr c) (.inl 0) ⟨Prod.ext hc h1, rfl, ?_⟩
        by_contra h3
        exact h2 (up 0 i (Fin.zero_le i) (Bool.eq_true_of_not_eq_false h3)).symm
    have same (i : Fin (k + 1)) : (x (.inl i)).1 = (x (.inl 0)).1 := by
      rcases or with h1 | h1 <;> exact (direction _ h1 i).symm.trans (direction _ h1 0)
    obtain ⟨e, h1, h2⟩ := exists_ends (x (.inl 0)).1 _ _ or (fun h1 ↦ direction _ h1 0)
      fun h1 ↦ direction _ h1 0
    refine ⟨((x (.inl 0)).1, e, fun i ↦ (x (.inl i)).2), funext fun r ↦ ?_⟩
    rcases r with i | c
    · exact Prod.ext (same i).symm rfl
    · cases c
      exacts [h1, h2]
  · rintro ⟨⟨d, e, f⟩, rfl⟩
    have key (r s : Row k) : ¬ Link (r, choice (d, e, f) r) (s, choice (d, e, f) s) := by
      rcases r with i | c <;> rcases s with j | c'
      · rintro ⟨-, h1, h2⟩
        exact Bool.true_eq_false.mp (h1.symm.trans h2)
      · rintro ⟨-, h1, h2⟩
        have h3 : ends d e c' = (true, false) := h2
        have h4 := ends_direction d e c' (by rw [h3])
        rw [h3] at h4
        exact Bool.true_eq_false.mp (h1.symm.trans h4.symm)
      · rintro ⟨h1, -, h2⟩
        have h3 : ends d e c = (true, true) := h1
        have h4 := ends_direction d e c (by rw [h3])
        rw [h3] at h4
        exact Bool.true_eq_false.mp (h4.trans h2)
      · rintro ⟨rfl, rfl, h1, h2⟩
        rcases ends_or d e with h3 | h3
        · exact Bool.true_eq_false.mp (h3.symm.trans h1)
        · exact Bool.true_eq_false.mp (h3.symm.trans h2)
    exact fun r s h ↦ (adj_iff.mp h).elim (key r s) (key s r)

theorem count : #{x : Row k → Label | ∀ r s, ¬ (graph k).Adj (r, x r) (s, x s)} =
    5 * 2 ^ (k + 2) := by
  have h : ({x : Row k → Label | ∀ r s, ¬ (graph k).Adj (r, x r) (s, x s)} : Finset _) =
      univ.image choice := by
    ext x
    rw [mem_filter, independent_iff, mem_image, Set.mem_range]
    simp
  rw [h, card_image_of_injective _ choice_injective, card_univ, Fintype.card_prod,
    Fintype.card_prod, Fintype.card_option, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin]
  ring

/-! ### Numbered rows and labels -/

theorem exists_graph {n : ℕ} (hn : 3 ≤ n) : ∃ G : SimpleGraph (Fin n × Fin 4),
    (∀ p, #{q | G.Adj p q} ≤ 2) ∧
      #{x : Fin n → Fin 4 | ∀ i j, ¬ G.Adj (i, x i) (j, x j)} = 5 * 2 ^ (n - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  let r : Fin (k + 3) ≃ Row k := Fintype.equivOfCardEq (by simp)
  let l : Fin 4 ≃ Label := Fintype.equivOfCardEq (by simp)
  refine ⟨(graph k).comap (r.prodCongr l), fun p ↦ ?_, ?_⟩
  · refine le_trans (card_le_card_of_injOn (r.prodCongr l) (fun q hq ↦ ?_)
      (r.prodCongr l).injective.injOn) (degree_le (r.prodCongr l p))
    exact mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (mem_coe.mp hq)).2⟩)
  · rw [show k + 3 - 1 = k + 2 from rfl, ← count]
    refine card_equiv (r.arrowCongr l) fun x ↦ ?_
    simp only [mem_filter, mem_univ, true_and, SimpleGraph.comap_adj]
    refine ⟨fun h i j ↦ ?_, fun h i j ↦ ?_⟩
    · simpa using h (r.symm i) (r.symm j)
    · simpa using h (r i) (r j)

end FiveQuarters
