module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Rows, degrees, and survivors of least degree

`G` is a graph on `ι × Fin t`: rows `i : ι` with `t` labels each. We define total degrees, degrees
into one row and the number of independent transversals. The second part is about the labels that
survive in one row: if the losses among the labels of degree less than `h` are proportional
for every `h`, then the survivors of least degree have at most their share of the total degree.
-/

namespace AverageDegree
open Finset
open scoped Classical
@[expose] public noncomputable section

variable {ι : Type} [Fintype ι] {t : ℕ}

/-- The number of neighbours of a label. -/
def deg (G : SimpleGraph (ι × Fin t)) (v : ι × Fin t) : ℕ := #{u | G.Adj v u}

/-- The number of neighbours of a label in the row `j`. -/
def ldeg (G : SimpleGraph (ι × Fin t)) (v : ι × Fin t) (j : ι) : ℕ := #{y | G.Adj v (j, y)}

/-- The number of independent transversals. -/
def count (G : SimpleGraph (ι × Fin t)) : ℕ :=
  #{f : ι → Fin t | ∀ i j, ¬ G.Adj (i, f i) (j, f j)}

/-- The number of neighbours of a label in the rows of `B`. -/
def degIn (G : SimpleGraph (ι × Fin t)) (B : Finset ι) (v : ι × Fin t) : ℕ :=
  #{u | G.Adj v u ∧ u.1 ∈ B}

/-- No edges inside a row. -/
def RowFree (G : SimpleGraph (ι × Fin t)) : Prop := ∀ u v, G.Adj u v → u.1 ≠ v.1

theorem degIn_eq_sum (G : SimpleGraph (ι × Fin t)) (B : Finset ι) (v : ι × Fin t) :
    degIn G B v = ∑ j ∈ B, ldeg G v j := by
  simp only [degIn, ldeg, card_filter, Fintype.sum_prod_type]
  rw [← sum_subset (subset_univ B)]
  · exact sum_congr rfl fun j hj => by simp [hj]
  · intro j _ hj; simp [hj]

theorem deg_eq_sum (G : SimpleGraph (ι × Fin t)) (v : ι × Fin t) :
    deg G v = ∑ j, ldeg G v j := by
  rw [← degIn_eq_sum]; simp [deg, degIn]

/-- Few labels have a neighbour in a given row. -/
theorem card_touching_le {G : SimpleGraph (ι × Fin t)} {Δ : ℕ} (hΔ : ∀ v, deg G v ≤ Δ) (i : ι) :
    #{v | ldeg G v i ≠ 0} ≤ t * Δ := by
  have h : ({v | ldeg G v i ≠ 0} : Finset (ι × Fin t)) ⊆
      univ.biUnion fun y : Fin t => {u | G.Adj (i, y) u} := by
    intro v hv
    obtain ⟨y, hy⟩ := card_ne_zero.mp (mem_filter.mp hv).2
    exact mem_biUnion.mpr ⟨y, mem_univ _, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hy).2.symm⟩⟩
  refine (card_le_card h).trans ((card_biUnion_le_card_mul _ _ Δ fun y _ => hΔ (i, y)).trans ?_)
  simp

section Survivors
variable {α : Type} [Fintype α] [DecidableEq α] (g : α → ℕ)

omit [Fintype α] in
/-- The `m` elements of `Y` with the least values of `g`. -/
theorem exists_least (Y : Finset α) {m : ℕ} (hm : m ≤ #Y) :
    ∃ S ⊆ Y, #S = m ∧ ∀ h, min m #{y ∈ Y | g y < h} ≤ #{y ∈ S | g y < h} := by
  induction m with
  | zero => exact ⟨∅, empty_subset _, rfl, by simp⟩
  | succ m ih =>
    obtain ⟨S, hS, hc, hl⟩ := ih (by omega)
    have hne : (Y \ S).Nonempty := by
      rw [← card_pos, card_sdiff_of_subset hS]; omega
    obtain ⟨y, hy, hmin⟩ := exists_min_image _ g hne
    obtain ⟨hyY, hyS⟩ := mem_sdiff.mp hy
    refine ⟨insert y S, insert_subset hyY hS, by rw [card_insert_of_notMem hyS, hc], fun h => ?_⟩
    by_cases hh : g y < h
    · rw [filter_insert, ite_eq_left hh, card_insert_of_notMem (by simp [hyS])]
      have := hl h; omega
    · rw [filter_insert, ite_eq_right hh]
      refine (min_le_right _ _).trans (card_le_card fun x hx => ?_)
      obtain ⟨hxY, hxh⟩ := mem_filter.mp hx
      refine mem_filter.mpr ⟨by_contra fun hxS => ?_, hxh⟩
      have := hmin x (mem_sdiff.mpr ⟨hxY, hxS⟩); omega

omit [Fintype α] [DecidableEq α] in
/-- A sum of bounded natural numbers, by thresholds. -/
theorem sum_eq_sum_thresholds {Δ : ℕ} (hΔ : ∀ x, g x ≤ Δ) (S : Finset α) :
    ∑ x ∈ S, g x = ∑ h ∈ Icc 1 Δ, #{x ∈ S | h ≤ g x} := by
  simp only [card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← card_filter]
  have : ({h ∈ Icc 1 Δ | h ≤ g x} : Finset ℕ) = Icc 1 (g x) := by
    ext h; have := hΔ x; simp only [mem_filter, mem_Icc]; omega
  rw [this, Nat.card_Icc]; omega

omit [DecidableEq α] in
/-- Labels of small degree have at most the average degree of the row. -/
theorem card_mul_sum_lt_le (h : ℕ) :
    Fintype.card α * ∑ x with g x < h, g x ≤ #{x | g x < h} * ∑ x, g x := by
  have h1 : ∑ x with g x < h, g x ≤ #{x | g x < h} * h := by
    rw [← smul_eq_mul]; exact sum_le_card_nsmul _ _ _ fun x hx => (mem_filter.mp hx).2.le
  have h2 : #{x | ¬ g x < h} * h ≤ ∑ x with ¬ g x < h, g x := by
    rw [← smul_eq_mul]
    exact card_nsmul_le_sum _ _ _ fun x hx => not_lt.mp (mem_filter.mp hx).2
  have h3 := sum_filter_add_sum_filter_not univ (fun x => g x < h) g
  have h4 := card_filter_add_card_filter_not (s := (univ : Finset α)) (fun x => g x < h)
  rw [← h3, ← card_univ, ← h4]
  nlinarith [Nat.mul_le_mul_left #{x | g x < h} h2, Nat.mul_le_mul_left #{x | ¬ g x < h} h1]

/-- If the losses below every threshold are at most proportional, up to `e`, then `m` survivors
of least value have a proportional share of the sum, without error. -/
theorem exists_survivors {Δ : ℕ} (hΔ : ∀ x, g x ≤ Δ) (X : Finset α) {θ e : ℝ} (hθ : θ ≤ 1)
    (hX : ∀ h ≤ Δ + 1, (#{x ∈ X | g x < h} : ℝ) ≤ θ * #{x | g x < h} + e) {m : ℕ}
    (hm : (m : ℝ) ≤ (1 - θ) * Fintype.card α - e) :
    ∃ S : Finset α, Disjoint S X ∧ #S = m ∧ (∑ x ∈ S, g x : ℝ) ≤ (1 - θ) * ∑ x, (g x : ℝ) ∧
      ∀ h, min m #{x ∈ Xᶜ | g x < h} ≤ #{x ∈ S | g x < h} := by
  have split (h : ℕ) : (#{x ∈ Xᶜ | g x < h} : ℝ) = #{x | g x < h} - #{x ∈ X | g x < h} := by
    have := card_filter_add_card_filter_not (s := ({x | g x < h} : Finset α)) (fun x => x ∈ X)
    rw [filter_filter, filter_filter] at this
    have e1 : ({x | g x < h ∧ x ∈ X} : Finset α) = {x ∈ X | g x < h} := by ext; simp [and_comm]
    have e2 : ({x | g x < h ∧ x ∉ X} : Finset α) = {x ∈ Xᶜ | g x < h} := by ext; simp [and_comm]
    rw [e1, e2] at this
    rw [← this]; push_cast; ring
  have all (S : Finset α) : ({x ∈ S | g x < Δ + 1} : Finset α) = S :=
    filter_true_of_mem fun x _ => Nat.lt_succ_of_le (hΔ x)
  have hY : m ≤ #Xᶜ := by
    have h1 := split (Δ + 1); have h2 := hX (Δ + 1) le_rfl
    rw [all, all, all, card_univ] at *
    have : (m : ℝ) ≤ #Xᶜ := by linarith
    exact_mod_cast this
  obtain ⟨S, hS, hc, hl⟩ := exists_least g Xᶜ hY
  refine ⟨S, disjoint_left.mpr fun x hx => mem_compl.mp (hS hx), hc, ?_, hl⟩
  have e1 := sum_eq_sum_thresholds g hΔ S
  have e2 := sum_eq_sum_thresholds g hΔ univ
  rw [← Nat.cast_sum, ← Nat.cast_sum, e1, e2, Nat.cast_sum, Nat.cast_sum, mul_sum]
  refine sum_le_sum fun h hh => ?_
  have hh' : h ≤ Δ + 1 := by have := (mem_Icc.mp hh).2; omega
  have a1 := card_filter_add_card_filter_not (s := S) (fun x => g x < h)
  have a2 := card_filter_add_card_filter_not (s := (univ : Finset α)) (fun x => g x < h)
  simp only [not_lt] at a1 a2
  rw [hc] at a1
  have b1 : (#{x ∈ S | g x < h} : ℝ) + #{x ∈ S | h ≤ g x} = m := by exact_mod_cast a1
  have b2 : (#{x | g x < h} : ℝ) + #{x | h ≤ g x} = Fintype.card α := by
    rw [← card_univ]; exact_mod_cast a2
  have b3 : min (m : ℝ) #{x ∈ Xᶜ | g x < h} ≤ #{x ∈ S | g x < h} := by exact_mod_cast hl h
  have b4 := split h
  have b5 := hX h hh'
  have b6 : (0 : ℝ) ≤ #{x | h ≤ g x} := Nat.cast_nonneg _
  rcases min_le_iff.mp b3 with h | h
  · nlinarith
  · nlinarith

end Survivors

end
end AverageDegree
