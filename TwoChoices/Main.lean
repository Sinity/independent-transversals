module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Sym.Card
import TwoChoices.Clauses
import TwoChoices.Rounding
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Two choices per row

Rounding reduces the theorem for conflicts in `[0, 1]` to the theorem for clauses: a conflict of two
labels is the clause that forbids to choose both.
-/

public section

namespace TwoChoices

open Finset

private theorem map_filter_subtype {α : Type*} [Fintype α] (P Q : α → Prop)
    {_ : Fintype {e // P e}} {_ : DecidablePred fun e : {e // P e} ↦ Q e}
    {_ : DecidablePred fun e ↦ P e ∧ Q e} :
    ({e : {e // P e} | Q e} : Finset _).map (.subtype P) = ({e | P e ∧ Q e} : Finset α) := by
  ext e
  simp only [mem_map, mem_filter_univ]
  exact ⟨fun ⟨a, ha, h⟩ ↦ h ▸ ⟨a.2, ha⟩, fun h ↦ ⟨⟨e, h.1⟩, h.2, rfl⟩⟩

private theorem sum_filter_subtype {α : Type*} [Fintype α] (P Q : α → Prop) (f : α → ℝ)
    {_ : Fintype {e // P e}} {_ : DecidablePred fun e : {e // P e} ↦ Q e}
    {_ : DecidablePred fun e ↦ P e ∧ Q e} :
    ∑ e ∈ ({e : {e // P e} | Q e} : Finset _), f e = ∑ e with P e ∧ Q e, f e := by
  rw [← map_filter_subtype P Q, sum_map]
  rfl

private theorem prod_filter_subtype {α : Type*} [Fintype α] (P Q : α → Prop) (f : α → ℝ)
    {_ : Fintype {e // P e}} {_ : DecidablePred fun e : {e // P e} ↦ Q e}
    {_ : DecidablePred fun e ↦ P e ∧ Q e} :
    ∏ e ∈ ({e : {e // P e} | Q e} : Finset _), f e = ∏ e with P e ∧ Q e, f e := by
  rw [← map_filter_subtype P Q, prod_map]
  rfl

variable {V : Type*} [Fintype V]

/-- **Clauses.** At least two solutions. -/
theorem two_le_ncard [Nonempty V] (C : Set (Sym2 (V × Bool)))
    (h2 : ∀ c ∈ C, ¬ (c.map Prod.fst).IsDiag)
    (hC : ∀ S : Finset V, {c ∈ C | ∀ l ∈ c, l.1 ∈ S}.ncard ≤ #S) :
    2 ≤ {x : V → Bool | ∀ c ∈ C, ∃ l ∈ c, x l.1 = l.2}.ncard := by
  classical
  obtain ⟨x, y, hx, hy, hxy⟩ := exists_two_solutions univ C.toFinset
    (fun c hc ↦ h2 c (Set.mem_toFinset.mp hc)) (fun _ _ _ _ ↦ mem_univ _) (fun S _ ↦ by
      refine le_trans (le_of_eq ?_) (hC S)
      rw [← Set.ncard_coe_finset]
      congr 1
      ext c
      simp)
  obtain ⟨v, -, hv⟩ := hxy univ_nonempty
  exact (Set.one_lt_ncard (Set.toFinite _)).mpr ⟨x, fun c hc ↦ hx c (Set.mem_toFinset.mpr hc),
    y, fun c hc ↦ hy c (Set.mem_toFinset.mpr hc), fun h ↦ hv (congrFun h v)⟩

open scoped Classical in
/-- **Two choices per row.** The pairs with the property `D` have conflicts in `[0, 1]`. -/
theorem two_le_sum_prod [Nonempty V] (D : Sym2 (V × Bool) → Prop)
    (hD : ∀ e, D e → ¬ (e.map Prod.fst).IsDiag) (t : Sym2 (V × Bool) → ℝ)
    (h01 : ∀ e, D e → 0 ≤ t e ∧ t e ≤ 1)
    (hS : ∀ S : Finset V, ∑ e with D e ∧ ∀ l ∈ e, l.1 ∈ S, t e ≤ #S) :
    2 ≤ ∑ x : V → Bool, ∏ e with D e ∧ ∀ l ∈ e, x l.1 = l.2, (1 - t e) := by
  let E := {e // D e}
  let rows : E → Finset V := fun e ↦ {v | ∃ l ∈ e.1, l.1 = v}
  let hit : (V → Bool) → Finset E := fun x ↦ {e | ∀ l ∈ e.1, x l.1 = l.2}
  have hrows : ∀ (e : E) (S : Finset V), rows e ⊆ S ↔ ∀ l ∈ e.1, l.1 ∈ S := fun e S ↦
    ⟨fun h l hl ↦ h ((mem_filter_univ _).mpr ⟨l, hl, rfl⟩), fun h v hv ↦ by
      obtain ⟨l, hl, rfl⟩ := (mem_filter_univ _).mp hv
      exact h l hl⟩
  have ht : Allowed rows fun e : E ↦ t e := by
    refine ⟨fun e ↦ h01 e e.2, fun S ↦ le_trans (le_of_eq ?_) (hS S)⟩
    simp only [hrows]
    exact sum_filter_subtype D (fun e ↦ ∀ l ∈ e, l.1 ∈ S) t
  obtain ⟨p, hp, hp01, hle⟩ := exists_indicator (hit := hit) ht
  have hvalue : value hit (fun e : E ↦ t e) = ∑ x : V → Bool,
      ∏ e with D e ∧ ∀ l ∈ e, x l.1 = l.2, (1 - t e) :=
    sum_congr rfl fun x _ ↦
      prod_filter_subtype D (fun e ↦ ∀ l ∈ e, x l.1 = l.2) fun e ↦ 1 - t e
  rw [← hvalue]
  refine le_trans ?_ hle
  -- The conflicts of size `1`, as clauses.
  obtain ⟨x, y, hx, hy, hxy⟩ := exists_two_solutions univ
    (({e | p e = 1} : Finset E).map (.subtype _)) (fun c hc ↦ by
      obtain ⟨e, -, rfl⟩ := mem_map.mp hc
      exact hD e e.2) (fun _ _ _ _ ↦ mem_univ _) (fun S _ ↦ by
      have h : (#{e : E | rows e ⊆ S ∧ p e = 1} : ℝ) ≤ #S := by
        refine le_trans (le_of_eq ?_) (hp.2 S)
        rw [← filter_filter, card_filter, Nat.cast_sum]
        refine sum_congr rfl fun e _ ↦ ?_
        rcases hp01 e with h | h <;> simp [h]
      refine (card_le_card (t := ({e | rows e ⊆ S ∧ p e = 1} : Finset E).map (.subtype _))
        fun c hc ↦ ?_).trans (by rw [card_map]; exact_mod_cast h)
      obtain ⟨hc, hl⟩ := (@mem_filter _ _ (_) _ _).mp hc
      obtain ⟨e, he, rfl⟩ := mem_map.mp hc
      exact mem_map.mpr ⟨e, (mem_filter_univ e).mpr
        ⟨(hrows e S).mpr hl, (mem_filter_univ e).mp he⟩, rfl⟩)
  obtain ⟨v, -, hv⟩ := hxy univ_nonempty
  have hone : ∀ z : V → Bool, (∀ c ∈ (({e | p e = 1} : Finset E).map (.subtype _)),
      Satisfies z c) → ∏ e ∈ hit fun v ↦ !z v, (1 - p e) = 1 := by
    refine fun z hz ↦ prod_eq_one fun e he ↦ ?_
    rcases hp01 e with h | h
    · rw [h, sub_zero]
    · obtain ⟨l, hl, hzl⟩ := hz e.1 (mem_map.mpr ⟨e, (mem_filter_univ e).mpr h, rfl⟩)
      have h' := (mem_filter_univ e).mp he l hl
      simp [hzl] at h'
  have hne : (fun v ↦ !x v) ≠ fun v ↦ !y v := fun h ↦ hv (Bool.not_inj (congrFun h v))
  calc (2 : ℝ) = ∑ z ∈ {fun v ↦ !x v, fun v ↦ !y v}, ∏ e ∈ hit z, (1 - p e) := by
        rw [sum_pair hne, hone x hx, hone y hy]
        norm_num
    _ ≤ value hit p := sum_le_univ_sum_of_nonneg fun z ↦
        prod_nonneg fun e _ ↦ sub_nonneg.mpr (hp.1 e).2

end TwoChoices
