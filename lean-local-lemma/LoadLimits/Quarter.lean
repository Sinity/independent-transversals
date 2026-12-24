module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Average loads just above one quarter, and no choice without conflict

This is a discrete form of the construction of Groenland, Kaiser, Treffers and Wales. All rows have
the labels `0, …, N - 1`. A system of rows with a root is `t`-*bounded* if in every choice without
conflict the root has a label below `t`. A single row is `N`-bounded.

From a `(t + 1)`-bounded system we get a `t`-bounded one (`grow`): take `N` copies and a new root,
and let each label `a ≥ t` of the new root be in conflict with the labels `0, …, t` of the root of
the copy number `a`. In a choice without conflict the root of this copy has a label `≤ t`. So the
new root does not have the label `a`.

The new root is in `(N - t) * (t + 1)` pairs of labels in conflict. The sum of the two factors is
`N + 1`, so there are at most `m ^ 2` pairs if `N + 1 = 2 * m`. Each old root gets at most `N`
additional pairs. After `N` steps the system is `0`-bounded: every choice has a conflict. The average
loads are at most `(m ^ 2 + N) / N ^ 2`, which tends to `1 / 4`.
-/

namespace LoadLimits.Quarter

open Finset
open scoped Classical

variable {ι : Type} [Fintype ι] {N : ℕ}

/-- The pairs of a label of the row `i` and a label in conflict with it. -/
noncomputable def pairs (G : SimpleGraph (ι × Fin N)) (i : ι) : Finset (Fin N × ι × Fin N) :=
  {p | G.Adj (i, p.1) p.2}

theorem card_pairs (G : SimpleGraph (ι × Fin N)) (i : ι) :
    #(pairs G i) = ∑ a, ∑ j, #{b | G.Adj (i, a) (j, b)} := by
  simp only [pairs, card_filter, Fintype.sum_prod_type]

/-- `N` copies of `G` and a new root. Its label `a ≥ t` is in conflict with the labels up to `t` of
the root `o` of the copy number `a`. -/
def grow (G : SimpleGraph (ι × Fin N)) (o : ι) (t : Fin N) :
    SimpleGraph (Option (Fin N × ι) × Fin N) where
  Adj
    | (some (c, i), a), (some (d, j), b) => c = d ∧ G.Adj (i, a) (j, b)
    | (none, a), (some (d, j), b) => d = a ∧ j = o ∧ t ≤ a ∧ b ≤ t
    | (some (c, i), a), (none, b) => c = b ∧ i = o ∧ t ≤ b ∧ a ≤ t
    | (none, _), (none, _) => False
  symm := ⟨by
    rintro ⟨_ | ⟨c, i⟩, a⟩ ⟨_ | ⟨d, j⟩, b⟩ h
    · exact h
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨by
    rintro ⟨_ | ⟨c, i⟩, a⟩ h
    · exact h
    · exact G.loopless.irrefl _ h.2⟩

variable {G : SimpleGraph (ι × Fin N)} {o : ι} {t : Fin N}

theorem card_pairs_root : #(pairs (grow G o t) none) ≤ (N - t) * (t + 1) := by
  rw [← Fin.card_Ici, ← Fin.card_Iic, ← card_product]
  refine card_le_card_of_injOn (fun p => (p.1, p.2.2)) ?_ ?_
  · rintro ⟨a, _ | ⟨d, j⟩, b⟩ h
    · exact (mem_filter.mp h).2.elim
    · obtain ⟨-, -, h1, h2⟩ := (mem_filter.mp h).2
      simp [h1, h2]
  · rintro ⟨a, _ | ⟨d, j⟩, b⟩ h ⟨a', _ | ⟨d', j'⟩, b'⟩ h' e
    · exact (mem_filter.mp h).2.elim
    · exact (mem_filter.mp h).2.elim
    · exact (mem_filter.mp h').2.elim
    · obtain ⟨rfl, rfl, -⟩ := (mem_filter.mp h).2
      obtain ⟨rfl, rfl, -⟩ := (mem_filter.mp h').2
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      rfl

theorem card_pairs_copy (c : Fin N) (i : ι) :
    #(pairs (grow G o t) (some (c, i))) ≤ #(pairs G i) + if i = o then N else 0 := by
  let old : Fin N × ι × Fin N → Fin N × Option (Fin N × ι) × Fin N :=
    fun p => (p.1, some (c, p.2.1), p.2.2)
  let new : Fin N → Fin N × Option (Fin N × ι) × Fin N := fun a => (a, none, c)
  have hsub : pairs (grow G o t) (some (c, i)) ⊆
      (pairs G i).image old ∪ (if i = o then univ else ∅ : Finset (Fin N)).image new := by
    rintro ⟨a, _ | ⟨d, j⟩, b⟩ h
    · obtain ⟨rfl, rfl, -⟩ := (mem_filter.mp h).2
      simp [new]
    · obtain ⟨rfl, h⟩ := (mem_filter.mp h).2
      exact mem_union_left _ (mem_image.mpr ⟨(a, j, b), by simpa [pairs] using h, rfl⟩)
  refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
  refine add_le_add card_image_le (card_image_le.trans ?_)
  split_ifs <;> simp

/-- There is a `t`-bounded system in which every row is in at most `B + N` pairs, and the root in at
most `B`. -/
def Bounded (N B t : ℕ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (G : SimpleGraph (ι × Fin N)) (o : ι),
    (∀ i, #(pairs G i) ≤ if i = o then B else B + N) ∧
    ∀ x : ι → Fin N, (∀ i j, ¬ G.Adj (i, x i) (j, x j)) → x o < t

theorem bounded_top (N B : ℕ) : Bounded N B N :=
  ⟨Unit, inferInstance, ⊥, (), fun i => by simp [pairs], fun x _ => (x ()).isLt⟩

theorem Bounded.step {B : ℕ} (t : Fin N) (hB : (N - t) * (t + 1) ≤ B)
    (h : Bounded N B (t + 1)) : Bounded N B t := by
  obtain ⟨ι, _, G, o, hG, hx⟩ := h
  refine ⟨Option (Fin N × ι), inferInstance, grow G o t, none, ?_, fun x hfree => ?_⟩
  · rintro (_ | ⟨c, i⟩)
    · simpa using card_pairs_root.trans hB
    · have h1 := card_pairs_copy (G := G) (o := o) (t := t) c i
      have h2 := hG i
      rw [ite_eq_right (by simp)]
      split_ifs at h1 h2 <;> omega
  · by_contra! hle
    have h := hx (fun i => x (some (x none, i))) fun i j e =>
      hfree (some (x none, i)) (some (x none, j)) ⟨rfl, e⟩
    exact hfree none (some (x none, o)) ⟨rfl, rfl, hle, Nat.lt_succ_iff.mp h⟩

theorem bounded_zero {m : ℕ} (hN : N + 1 = 2 * m) : Bounded N (m ^ 2) 0 := by
  have key : ∀ k ≤ N, Bounded N (m ^ 2) (N - k) := by
    intro k
    induction k with
    | zero => exact fun _ => bounded_top N _
    | succ k ih =>
      intro hk
      have h := ih (by omega)
      rw [show N - k = N - (k + 1) + 1 by omega] at h
      refine h.step ⟨N - (k + 1), by omega⟩ ?_
      obtain ⟨u, hu⟩ : ∃ u, u = N - (N - (k + 1)) := ⟨_, rfl⟩
      obtain ⟨v, hv⟩ : ∃ v, v = N - (k + 1) + 1 := ⟨_, rfl⟩
      have huv : u + v = 2 * m := by omega
      simp only [← hu, ← hv]
      zify at huv ⊢
      nlinarith [sq_nonneg ((u : ℤ) - v)]
  simpa using key N le_rfl

/-- Rows of `N = 2 * m - 1` labels, each in at most `m ^ 2 + N` pairs in conflict, such that every
choice has a conflict. -/
theorem exists_system {m : ℕ} (hN : N + 1 = 2 * m) :
    ∃ (ι : Type) (_ : Fintype ι) (G : SimpleGraph (ι × Fin N)),
      (∀ i, ∑ a, ∑ j, #{b | G.Adj (i, a) (j, b)} ≤ m ^ 2 + N) ∧
      ∀ x : ι → Fin N, ∃ i j, G.Adj (i, x i) (j, x j) := by
  obtain ⟨ι, _, G, o, hG, hx⟩ := bounded_zero hN
  refine ⟨ι, inferInstance, G, fun i => ?_, fun x => ?_⟩
  · rw [← card_pairs]
    exact (hG i).trans (by split_ifs <;> omega)
  · by_contra! h
    exact (Nat.not_lt_zero _) (hx x h)

end LoadLimits.Quarter
