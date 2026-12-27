import EmptyRows.Main
import Mathlib.Combinatorics.SimpleGraph.Basic

/-!
# Soft conflicts with empty rows: statements

There are finitely many rows `r : R`, and row `r` has the labels `L r` of total mass `2`. Labels of
different rows have a cost `κ v w` between `0` and `1`, and every label has load at most `1`: the
costs with the labels of all other rows, weighted by their masses, add up to at most `1`. A choice
takes at most one label from every row. It has a factor `m v` for every chosen label, a factor `z`
for every empty row, and a factor `1 - u * κ v w` for every pair of chosen labels.

`ring_bound` compares the sum over all choices with the value of the ring, for every strength
`0 ≤ u ≤ 1` and `z = l + u / l - 2` with `l ≥ 2`. The numbers `l` and `u / l` are the roots of
`x ^ 2 - (z + 2) * x + u`. The definitions here use Mathlib only.
-/

open Finset
open scoped Classical
namespace EmptyRowsCheck

variable {R : Type*} {L : R → Type*} [Fintype R] [LinearOrder R] [∀ r, Fintype (L r)]

/-- Rows of mass `2`, symmetric costs between `0` and `1`, and loads at most `1`. Costs inside a row
play no role. -/
structure IsSystem (κ : (Σ r, L r) → (Σ r, L r) → ℝ) (m : (Σ r, L r) → ℝ) : Prop where
  nonneg : ∀ v, 0 ≤ m v
  rows : ∀ r, ∑ a, m ⟨r, a⟩ = 2
  symm : ∀ v w, κ v w = κ w v
  cost : ∀ v w, 0 ≤ κ v w ∧ κ v w ≤ 1
  load : ∀ v : Σ r, L r, ∑ w with w.1 ≠ v.1, m w * κ v w ≤ 1

/-- The factor of the rows `r` and `s`: `1` if one of them is empty, and `1 - u * κ` otherwise. -/
noncomputable def pair (κ : (Σ r, L r) → (Σ r, L r) → ℝ) (u : ℝ) (x : ∀ r, Option (L r))
    (r s : R) : ℝ :=
  (x r).elim 1 fun a => (x s).elim 1 fun b => 1 - u * κ ⟨r, a⟩ ⟨s, b⟩

/-- The sum over all choices of at most one label from every row. -/
noncomputable def total (κ : (Σ r, L r) → (Σ r, L r) → ℝ) (u : ℝ) (m : (Σ r, L r) → ℝ) (z : ℝ) : ℝ :=
  ∑ x : ∀ r, Option (L r), (∏ r, (x r).elim z fun a => m ⟨r, a⟩) *
    ∏ p : R × R with p.1 < p.2, pair κ u x p.1 p.2

/-- The costs, with `0` inside the rows. -/
noncomputable def cut (κ : (Σ r, L r) → (Σ r, L r) → ℝ) (v w : Σ r, L r) : ℝ :=
  if v.1 = w.1 then 0 else κ v w

theorem total_eq (κ : (Σ r, L r) → (Σ r, L r) → ℝ) (u : ℝ) (m : (Σ r, L r) → ℝ) (z : ℝ) :
    total κ u m z = EmptyRows.cnt (cut κ) u m (fun _ => z) univ := by
  refine sum_congr rfl fun x _ => ?_
  congr 1
  · refine prod_congr rfl fun r _ => ?_
    cases x r <;> simp [EmptyRows.factor]
  · refine prod_congr rfl fun p hp => ?_
    have := (mem_filter.mp hp).2.ne
    unfold pair EmptyRows.pairF EmptyRows.hitF
    cases x p.1 <;> cases x p.2 <;> simp [cut, this]

theorem total_zero (κ : (Σ r, L r) → (Σ r, L r) → ℝ) (m : (Σ r, L r) → ℝ)
    (h : ∀ r, ∑ a, m ⟨r, a⟩ = 2) (z : ℝ) : total κ 0 m z = (z + 2)^(Fintype.card R) := by
  have e (x : ∀ r, Option (L r)) : ∏ p : R × R with p.1 < p.2, pair κ 0 x p.1 p.2 = 1 := by
    refine prod_eq_one fun p _ => ?_
    unfold pair
    cases x p.1 <;> cases x p.2 <;> simp
  simp only [total, e, mul_one]
  have := (prod_univ_sum (fun r : R => (univ : Finset (Option (L r))))
    (fun r o => o.elim z fun a => m ⟨r, a⟩)).symm
  rw [Fintype.piFinset_univ] at this
  rw [this]
  simp [Fintype.sum_option, h]

/-- **The ring bound with empty rows, for all strengths.** -/
theorem ring_bound [Nonempty R] {κ : (Σ r, L r) → (Σ r, L r) → ℝ} {m : (Σ r, L r) → ℝ}
    (h : IsSystem κ m) {u l : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1) (hl : 2 ≤ l) :
    l^(Fintype.card R) + (u/l)^(Fintype.card R) ≤ total κ u m (l + u/l - 2) := by
  rcases hu.eq_or_lt with rfl | hu
  · rw [total_zero κ m h.rows, zero_div, zero_pow Fintype.card_ne_zero]
    simp
  have hκ : EmptyRows.Cost (cut κ) := by
    refine ⟨fun v w => ?_, fun v w => ?_, fun v w => ?_, fun v w hvw => ite_eq_left hvw⟩
    · unfold cut
      by_cases hvw : v.1 = w.1
      · rw [ite_eq_left hvw, ite_eq_left hvw.symm]
      · rw [ite_eq_right hvw, ite_eq_right (Ne.symm hvw), h.symm]
    · unfold cut; split_ifs; exacts [le_rfl, (h.cost v w).1]
    · unfold cut; split_ifs; exacts [zero_le_one, (h.cost v w).2]
  have hm : EmptyRows.Partial (cut κ) m := by
    refine ⟨h.nonneg, fun r => (h.rows r).le, fun v => le_trans (le_of_eq ?_) (h.load v)⟩
    rw [sum_filter, Fintype.sum_sigma]
    refine sum_congr rfl fun r _ => sum_congr rfl fun a _ => ?_
    by_cases hr : r = v.1
    · simp [cut, hr]
    · simp [cut, hr, Ne.symm hr]
  rw [total_eq]
  exact EmptyRows.ringV_le hu hu1 hl hκ hm h.rows

/-- The case `l = 2`: an empty row has the weight `u / 2`. -/
theorem ring_bound_two [Nonempty R] {κ : (Σ r, L r) → (Σ r, L r) → ℝ} {m : (Σ r, L r) → ℝ}
    (h : IsSystem κ m) {u : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    2^(Fintype.card R) + (u/2)^(Fintype.card R) ≤ total κ u m (u/2) := by
  have := ring_bound h hu hu1 le_rfl
  rwa [show 2 + u/2 - 2 = u/2 by ring] at this

/-- The number of empty rows of a choice. -/
def empty {n k : ℕ} (x : Fin n → Option (Fin k)) : ℕ := #{r | x r = none}

/-- The number of conflicts of a choice, one for each pair of rows with adjacent labels. -/
noncomputable def conflicts {n k : ℕ} (G : SimpleGraph (Fin n × Fin k))
    (x : Fin n → Option (Fin k)) : ℕ :=
  #{p : Fin n × Fin n | p.1 < p.2 ∧ ∃ a b, x p.1 = some a ∧ x p.2 = some b ∧
    G.Adj (p.1, a) (p.2, b)}

/-- **Graphs.** `n` rows of `2 * d` vertices, and at most `d` neighbours of each vertex in the other
rows. Choose at most one vertex from every row. An empty row has the weight `d * u / 2`, and two
adjacent chosen vertices the weight `1 - u`. -/
theorem graph_bound {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) (G : SimpleGraph (Fin n × Fin (2*d)))
    (hG : ∀ v, #{w | w.1 ≠ v.1 ∧ G.Adj v w} ≤ d) {u : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    d^n * (2^n + (u/2)^n) ≤
      ∑ x : Fin n → Option (Fin (2*d)), (d*u/2)^empty x * (1-u)^conflicts G x := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hd0 : (0:ℝ) < d := by exact_mod_cast hd
  set κ : (Σ _ : Fin n, Fin (2*d)) → (Σ _ : Fin n, Fin (2*d)) → ℝ :=
    fun v w => if G.Adj (v.1, v.2) (w.1, w.2) then 1 else 0 with hκ
  have h : IsSystem κ (fun _ => 1/(d:ℝ)) := by
    refine ⟨fun _ => by positivity, fun r => ?_, fun v w => ?_, fun v w => ?_, fun v => ?_⟩
    · simp; field_simp
    · simp only [hκ, G.adj_comm]
    · simp only [hκ]; split_ifs <;> norm_num
    · have e : ∑ w : (Σ _ : Fin n, Fin (2*d)) with w.1 ≠ v.1, 1/(d:ℝ) * κ v w =
          1/(d:ℝ) * #{w : Fin n × Fin (2*d) | w.1 ≠ v.1 ∧ G.Adj (v.1, v.2) w} := by
        rw [← mul_sum, card_filter, sum_filter, Nat.cast_sum,
          ← (Equiv.sigmaEquivProd (Fin n) (Fin (2*d))).sum_comp]
        congr 1
        refine sum_congr rfl fun w _ => ?_
        by_cases h1 : w.1 = v.1 <;> by_cases h2 : G.Adj (v.1, v.2) (w.1, w.2) <;> simp [hκ, h1, h2]
      rw [e, one_div_mul_eq_div, div_le_one hd0]
      exact_mod_cast hG (v.1, v.2)
  have key := ring_bound_two h hu hu1
  rw [Fintype.card_fin] at key
  refine (mul_le_mul_of_nonneg_left key (by positivity)).trans_eq ?_
  rw [total, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [← mul_assoc]
  congr 1
  · have : (d:ℝ)^n = ∏ _r : Fin n, (d:ℝ) := by simp
    rw [this, ← prod_mul_distrib, empty, ← prod_const, prod_filter]
    refine prod_congr rfl fun r _ => ?_
    cases hx : x r
    · simp; ring
    · simp; field_simp
  · have aux (o o' : Option (Fin (2*d))) (i j : Fin n) :
        (o.elim 1 fun a => o'.elim 1 fun b => 1 - u * κ ⟨i, a⟩ ⟨j, b⟩) =
          if ∃ a b, o = some a ∧ o' = some b ∧ G.Adj (i, a) (j, b) then 1 - u else 1 := by
      cases o <;> cases o' <;> simp [hκ]
      split_ifs <;> simp
    rw [conflicts, ← prod_const, ← filter_filter]
    refine Eq.trans (prod_congr rfl fun p _ => ?_) (prod_filter _ _).symm
    convert aux (x p.1) (x p.2) p.1 p.2
    rfl

end EmptyRowsCheck

#print axioms EmptyRowsCheck.ring_bound
#print axioms EmptyRowsCheck.ring_bound_two
#print axioms EmptyRowsCheck.graph_bound
