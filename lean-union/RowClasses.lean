module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two forms of the case of equality

There are `n ≥ 3` rows of labels and a graph on all labels. Two labels of different rows are in
conflict if they are adjacent; edges inside a row play no role. The following are equivalent.

* Every label is in conflict with exactly `r / n` labels of each other row, and conflict is
  transitive between different rows.
* The labels fall into `n` classes, each with `r / n` labels in every row, and two labels of
  different rows are in conflict exactly if they are in the same class.

`weighted_iff` is this statement for labels with weights, and `count_iff` for rows of `r` labels.
The second form implies the first for every `n`. For `n = 2` the first form is weaker, because
there are no three different rows: in a cycle of length `8` between two rows of `4` labels every
label is in conflict with `2` labels of the other row, but there are no two classes.
-/

@[expose] public section

open Finset

namespace RowClasses

/-! ## The equivalence relation -/

section Relation

variable {n : ℕ} {P : Type*} {row : P → Fin n} {A : P → P → Prop}

/-- `u` and `v` are in conflict, or both are in conflict with the same label. -/
def Rel (A : P → P → Prop) (u v : P) : Prop := A u v ∨ ∃ x, A u x ∧ A v x

/-- Conflict `A` between labels in at least three rows: every label has a conflict in each other
row, and conflict is transitive between different rows. -/
structure Transitive (row : P → Fin n) (A : P → P → Prop) : Prop where
  three_le : 3 ≤ n
  symm : ∀ {u v}, A u v → A v u
  row_ne : ∀ {u v}, A u v → row u ≠ row v
  exists_conflict : ∀ u j, j ≠ row u → ∃ v, row v = j ∧ A u v
  trans : ∀ {u v v'}, A u v → A u v' → row v ≠ row v' → A v v'

namespace Transitive

variable (h : Transitive row A)
include h

theorem exists_row_ne (i j : Fin n) : ∃ k, k ≠ i ∧ k ≠ j := by
  obtain ⟨k, -, hk⟩ := exists_mem_notMem_of_card_lt_card (s := {i, j}) (t := univ) (by
    rw [card_univ, Fintype.card_fin]
    exact card_le_two.trans_lt h.three_le)
  exact ⟨k, by simpa using hk⟩

/-- Two labels of one row with a common conflict have the same conflicts. -/
theorem conflict_of_common {u u' v x : P} (hu : row u = row u') (hv : A u v) (hv' : A u' v)
    (hx : A u x) : A u' x := by
  have key : ∀ {v x}, A u v → A u' v → A u x → row v ≠ row x → A u' x := fun hv hv' hx hne ↦
    h.trans (h.symm hv') (h.trans hv hx hne) (hu ▸ h.row_ne hx)
  by_cases hvx : row v = row x
  · obtain ⟨k, hk, hk'⟩ := h.exists_row_ne (row u) (row v)
    obtain ⟨y, rfl, hy⟩ := h.exists_conflict u k hk
    exact key hy (key hv hv' hy hk'.symm) hx (hvx ▸ hk')
  · exact key hv hv' hx hvx

theorem conflict_of_rel {u v : P} (huv : Rel A u v) (hne : row u ≠ row v) : A u v := by
  rcases huv with huv | ⟨x, hu, hv⟩
  · exact huv
  · exact h.trans (h.symm hu) (h.symm hv) hne

theorem rel_of_conflict {u v v' : P} (hu : A u v) (huv' : Rel A u v') : Rel A v v' := by
  by_cases hne : row u = row v'
  · rcases huv' with h' | ⟨x, hx, hx'⟩
    · exact absurd hne (h.row_ne h')
    · exact .inl (h.symm (h.conflict_of_common hne hx hx' hu))
  · exact .inr ⟨u, h.symm hu, h.symm (h.conflict_of_rel huv' hne)⟩

theorem equivalence : Equivalence (Rel A) where
  refl u := by
    obtain ⟨k, hk, -⟩ := h.exists_row_ne (row u) (row u)
    obtain ⟨x, -, hx⟩ := h.exists_conflict u k hk
    exact .inr ⟨x, hx, hx⟩
  symm := by
    rintro u v (huv | ⟨x, hu, hv⟩)
    exacts [.inl (h.symm huv), .inr ⟨x, hv, hu⟩]
  trans := by
    rintro u v v' (huv | ⟨x, hu, hv⟩) hv'
    · exact h.rel_of_conflict (h.symm huv) hv'
    · exact h.rel_of_conflict (h.symm hu) (h.rel_of_conflict hv hv')

end Transitive

end Relation

/-! ## Labels with weights -/

variable {n : ℕ} {L : Fin n → Type*} {G : SimpleGraph (Σ i, L i)}

open scoped Classical in
/-- From conflicts to classes. -/
theorem exists_classes [∀ i, Fintype (L i)] {w : (Σ i, L i) → ℝ} {W m : ℝ} (hn : 3 ≤ n)
    (nonneg : ∀ v, 0 ≤ w v) (hW : 0 < W) (hm : n * m = W) (total : ∀ i, ∑ l, w ⟨i, l⟩ = W)
    (degree : ∀ i j, i ≠ j → ∀ a, 0 < w ⟨i, a⟩ → ∑ b with G.Adj ⟨i, a⟩ ⟨j, b⟩, w ⟨j, b⟩ = m)
    (trans : ∀ x : ∀ i, L i, (∀ i, 0 < w ⟨i, x i⟩) → ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      G.Adj ⟨i, x i⟩ ⟨j, x j⟩ → G.Adj ⟨i, x i⟩ ⟨k, x k⟩ → G.Adj ⟨j, x j⟩ ⟨k, x k⟩) :
    ∃ c : (Σ i, L i) → Fin n, (∀ i k, ∑ a with c ⟨i, a⟩ = k, w ⟨i, a⟩ = m) ∧
      ∀ u v, u.1 ≠ v.1 → 0 < w u → 0 < w v → (G.Adj u v ↔ c u = c v) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hm0 : 0 < m := (mul_pos_iff_of_pos_left hn').mp (hm ▸ hW)
  have exists_pos : ∀ i, ∃ a, 0 < w ⟨i, a⟩ := fun i ↦ by
    by_contra h
    push Not at h
    linarith [total i, sum_nonpos fun a (_ : a ∈ univ) ↦ h a]
  choose d hd using exists_pos
  let row (u : {u // 0 < w u}) : Fin n := u.1.1
  let A (u v : {u // 0 < w u}) : Prop := u.1.1 ≠ v.1.1 ∧ G.Adj u.1 v.1
  have hA : Transitive row A := by
    refine ⟨hn, fun h ↦ ⟨h.1.symm, h.2.symm⟩, fun h ↦ h.1, fun u j hj ↦ ?_, ?_⟩
    · by_contra h
      push Not at h
      refine hm0.ne ((sum_eq_zero fun b hb ↦ ?_).symm.trans (degree u.1.1 j hj.symm u.1.2 u.2))
      refine le_antisymm (not_lt.mp fun h0 ↦ ?_) (nonneg _)
      exact h ⟨⟨j, b⟩, h0⟩ rfl ⟨hj.symm, (mem_filter.mp hb).2⟩
    · rintro ⟨⟨i, a⟩, ha⟩ ⟨⟨j, b⟩, hb⟩ ⟨⟨k, c⟩, hc⟩ ⟨hij, h1⟩ ⟨hik, h2⟩ hjk
      dsimp only [row] at hij hik hjk h1 h2
      obtain ⟨x, rfl, rfl, rfl, hx⟩ : ∃ x : ∀ i, L i, x i = a ∧ x j = b ∧ x k = c ∧
          ∀ l, 0 < w ⟨l, x l⟩ := by
        have e1 : Function.update (Function.update (Function.update d i a) j b) k c i = a := by
          simp [hij, hik]
        have e2 : Function.update (Function.update (Function.update d i a) j b) k c j = b := by
          simp [hjk]
        have e3 : Function.update (Function.update (Function.update d i a) j b) k c k = c := by
          simp
        refine ⟨_, e1, e2, e3, fun l ↦ ?_⟩
        rcases eq_or_ne l i with rfl | hi
        · rwa [e1]
        rcases eq_or_ne l j with rfl | hj
        · rwa [e2]
        rcases eq_or_ne l k with rfl | hk
        · rwa [e3]
        simpa [hi, hj, hk] using hd l
      exact ⟨hjk, trans x hx i j k hij hik hjk h1 h2⟩
  let S : Setoid {u // 0 < w u} := ⟨Rel A, hA.equivalence⟩
  have : Fintype (Quotient S) := Fintype.ofFinite _
  let i₀ : Fin n := ⟨0, by omega⟩
  -- labels of weight `0` get an arbitrary class
  let f (u : Σ i, L i) : Quotient S := if h : 0 < w u then ⟦⟨u, h⟩⟧ else ⟦⟨⟨i₀, d i₀⟩, hd i₀⟩⟧
  have hf : ∀ u (h : 0 < w u), f u = ⟦⟨u, h⟩⟧ := fun u h ↦ by simp [f, h]
  have eq_iff : ∀ u v : {u // 0 < w u}, u.1.1 ≠ v.1.1 →
      ((⟦u⟧ : Quotient S) = ⟦v⟧ ↔ G.Adj u.1 v.1) := fun u v huv ↦
    ⟨fun h ↦ (hA.conflict_of_rel (Quotient.exact h) huv).2, fun h ↦ Quotient.sound (.inl ⟨huv, h⟩)⟩
  have mass : ∀ q i, ∑ a with f ⟨i, a⟩ = q, w ⟨i, a⟩ = m := fun q i ↦ by
    obtain ⟨v, hv, hvi⟩ : ∃ v : {u // 0 < w u}, (⟦v⟧ : Quotient S) = q ∧ v.1.1 ≠ i := by
      obtain ⟨v, rfl⟩ := Quotient.exists_rep q
      by_cases hvi : v.1.1 = i
      · obtain ⟨j, hj, -⟩ := hA.exists_row_ne i i
        obtain ⟨x, hx, hvx⟩ := hA.exists_conflict v j fun h ↦ hj (h.trans hvi)
        exact ⟨x, Quotient.sound (.inl (hA.symm hvx)), fun h ↦ hj (hx.symm.trans h)⟩
      · exact ⟨v, rfl, hvi⟩
    rw [← degree v.1.1 i hvi v.1.2 v.2, sum_filter, sum_filter]
    refine sum_congr rfl fun a _ ↦ ?_
    rcases (nonneg ⟨i, a⟩).eq_or_lt with h0 | h0
    · simp [← h0]
    · refine if_congr ?_ rfl rfl
      rw [hf _ h0, ← hv, eq_comm]
      exact eq_iff v ⟨⟨i, a⟩, h0⟩ hvi
  have card_eq : Fintype.card (Quotient S) = n := by
    have h := sum_fiberwise univ (fun a ↦ f ⟨i₀, a⟩) fun a ↦ w ⟨i₀, a⟩
    rw [sum_congr rfl fun q _ ↦ mass q i₀, total, ← hm, sum_const, card_univ, nsmul_eq_mul] at h
    exact_mod_cast mul_right_cancel₀ hm0.ne' h
  let e : Quotient S ≃ Fin n := Fintype.equivFinOfCardEq card_eq
  refine ⟨fun u ↦ e (f u), fun i k ↦ (sum_congr (filter_congr fun a _ ↦ ?_) fun _ _ ↦ rfl).trans
    (mass (e.symm k) i), fun u v huv hu hv ↦ ?_⟩
  · exact e.eq_symm_apply.symm
  · beta_reduce
    rw [e.apply_eq_iff_eq, hf u hu, hf v hv]
    exact (eq_iff ⟨u, hu⟩ ⟨v, hv⟩ huv).symm

open scoped Classical in
/-- The two forms are equivalent, for labels with weights. Every row has mass `W = n m`. Labels of
weight `0` are in some class, but nothing is said about their conflicts. -/
theorem weighted_iff [∀ i, Fintype (L i)] {w : (Σ i, L i) → ℝ} {W m : ℝ} (hn : 3 ≤ n)
    (nonneg : ∀ v, 0 ≤ w v) (hW : 0 < W) (hm : n * m = W) (total : ∀ i, ∑ l, w ⟨i, l⟩ = W) :
    ((∀ i j, i ≠ j → ∀ a, 0 < w ⟨i, a⟩ → ∑ b with G.Adj ⟨i, a⟩ ⟨j, b⟩, w ⟨j, b⟩ = m) ∧
      ∀ x : ∀ i, L i, (∀ i, 0 < w ⟨i, x i⟩) → ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
        G.Adj ⟨i, x i⟩ ⟨j, x j⟩ → G.Adj ⟨i, x i⟩ ⟨k, x k⟩ → G.Adj ⟨j, x j⟩ ⟨k, x k⟩) ↔
    ∃ c : (Σ i, L i) → Fin n, (∀ i k, ∑ a with c ⟨i, a⟩ = k, w ⟨i, a⟩ = m) ∧
      ∀ u v, u.1 ≠ v.1 → 0 < w u → 0 < w v → (G.Adj u v ↔ c u = c v) := by
  refine ⟨fun h ↦ exists_classes hn nonneg hW hm total h.1 h.2, ?_⟩
  rintro ⟨c, hc, h⟩
  refine ⟨fun i j hij a ha ↦ ?_, fun x hx i j k hij hik hjk h1 h2 ↦ ?_⟩
  · rw [← hc j (c ⟨i, a⟩), sum_filter, sum_filter]
    refine sum_congr rfl fun b _ ↦ ?_
    rcases (nonneg ⟨j, b⟩).eq_or_lt with h0 | h0
    · simp [← h0]
    · exact if_congr ((h _ _ hij ha h0).trans eq_comm) rfl rfl
  · exact (h _ _ hjk (hx j) (hx k)).mpr
      (((h _ _ hij (hx i) (hx j)).mp h1).symm.trans ((h _ _ hik (hx i) (hx k)).mp h2))

/-! ## Rows of `r` labels -/

variable [∀ i, Finite (L i)] {r : ℕ}

theorem isEmpty_of_size (size : ∀ i, Nat.card (L i) = 0) (i : Fin n) : IsEmpty (L i) :=
  (Nat.card_eq_zero.mp (size i)).resolve_right (not_infinite_iff_finite.mpr inferInstance)

/-- The two forms are equivalent, for rows of `r` labels. -/
theorem count_iff (hn : 3 ≤ n) (size : ∀ i, Nat.card (L i) = r) :
    ((∀ i j, i ≠ j → ∀ a, n * {b | G.Adj ⟨i, a⟩ ⟨j, b⟩}.ncard = r) ∧
      ∀ x : ∀ i, L i, ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
        G.Adj ⟨i, x i⟩ ⟨j, x j⟩ → G.Adj ⟨i, x i⟩ ⟨k, x k⟩ → G.Adj ⟨j, x j⟩ ⟨k, x k⟩) ↔
    ∃ c : (Σ i, L i) → Fin n, (∀ i k, n * {a | c ⟨i, a⟩ = k}.ncard = r) ∧
      ∀ u v, u.1 ≠ v.1 → (G.Adj u v ↔ c u = c v) := by
  classical
  have hn0 : 0 < n := by omega
  rcases r.eq_zero_or_pos with rfl | hr
  · have empty : ∀ i, IsEmpty (L i) := isEmpty_of_size size
    refine iff_of_true ⟨fun i _ _ a ↦ (empty i).elim a, fun x ↦ (empty ⟨0, hn0⟩).elim (x _)⟩
      ⟨fun _ ↦ ⟨0, hn0⟩, fun i k ↦ ?_, fun u ↦ (empty u.1).elim u.2⟩
    rw [Set.eq_empty_of_isEmpty {a : L i | _}, Set.ncard_empty, mul_zero]
  · have := fun i ↦ Fintype.ofFinite (L i)
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0.ne'
    have count : ∀ i (p : L i → Prop) [DecidablePred p],
        n * {b | p b}.ncard = r ↔ ∑ b with p b, (1 : ℝ) = r / n := fun i p _ ↦ by
      rw [sum_const, nsmul_eq_mul, mul_one, eq_div_iff hn', Set.ncard_eq_toFinset_card',
        Set.toFinset_ofPred, ← Nat.cast_mul, Nat.cast_inj, mul_comm]
    have key := weighted_iff (G := G) (w := fun _ ↦ 1) (W := r) (m := r / n) hn
      (fun _ ↦ zero_le_one) (Nat.cast_pos.mpr hr) (mul_div_cancel₀ _ hn') fun i ↦ by
        rw [sum_const, card_univ, ← Nat.card_eq_fintype_card, size, nsmul_eq_mul, mul_one]
    simp only [count]
    simpa only [zero_lt_one, implies_true, true_imp_iff] using key

/-- A theorem on the case of equality for `r > 0`, in the first form, gives the second form for
all `r`. -/
theorem equality_iff (hn : 3 ≤ n) (size : ∀ i, Nat.card (L i) = r) {s : Set (∀ i, L i)} {p q : ℕ}
    (equality : 0 < r → (p * s.ncard = q * r ^ n ↔
      (∀ i j, i ≠ j → ∀ a, n * {b | G.Adj ⟨i, a⟩ ⟨j, b⟩}.ncard = r) ∧
      ∀ x : ∀ i, L i, ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
        G.Adj ⟨i, x i⟩ ⟨j, x j⟩ → G.Adj ⟨i, x i⟩ ⟨k, x k⟩ → G.Adj ⟨j, x j⟩ ⟨k, x k⟩)) :
    p * s.ncard = q * r ^ n ↔
    ∃ c : (Σ i, L i) → Fin n, (∀ i k, n * {a | c ⟨i, a⟩ = k}.ncard = r) ∧
      ∀ u v, u.1 ≠ v.1 → (G.Adj u v ↔ c u = c v) := by
  have hn0 : 0 < n := by omega
  rcases r.eq_zero_or_pos with rfl | hr
  · have empty : ∀ i, IsEmpty (L i) := isEmpty_of_size size
    have : IsEmpty (∀ i, L i) := ⟨fun x ↦ (empty ⟨0, hn0⟩).elim (x _)⟩
    refine iff_of_true ?_ ((count_iff hn size).mp
      ⟨fun i _ _ a ↦ (empty i).elim a, fun x ↦ (empty ⟨0, hn0⟩).elim (x _)⟩)
    rw [Set.eq_empty_of_isEmpty s, Set.ncard_empty, zero_pow hn0.ne', mul_zero, mul_zero]
  · exact (equality hr).trans (count_iff hn size)

end RowClasses
