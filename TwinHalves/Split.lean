module

public import DenseLinks.Measured
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Deleting a row: the new graph

Let `A` be a half of the row `M` of a measured graph, and `B` the other half. A label is near `A` if
it is adjacent to a label of `A` of positive mass. To delete the row `M` we split each label `v`
near `A` into labels `(m, v)`, one for each `m` in `B`, that inherit the conflicts of `v` and of
`m`. To keep one type of labels, the other labels are split as well, into copies with the same
conflicts, and row `M` stays without conflicts.

This is again a measured graph if the labels near `A` have mass at most `1/2`, are not adjacent to
labels of `B`, and if each of them has together with each label of `B` neighbours of mass at most
`1/2` outside the row `M`.
-/

@[expose] public section

namespace DenseLinks.MeasuredGraph

open Finset

variable {R V : Type*} [Fintype R] [Fintype V] (G : MeasuredGraph R V) (M : R) (A : Set V)

/-- The label `v` of row `r` is adjacent to a label of positive mass in the half `A` of `M`. -/
def Near (r : R) (v : V) : Prop := ∃ m ∈ A, 0 < G.mass M m ∧ G.adj M m r v

open scoped Classical in
/-- The law of a random label of row `M` that lies in `A`. -/
noncomputable def inner (m : V) : ℝ := G.mass M m * if m ∈ A then 2 else 0

open scoped Classical in
/-- The law of a random label of row `M` that does not lie in `A`. -/
noncomputable def outer (m : V) : ℝ := G.mass M m * if m ∈ A then 0 else 2

open scoped Classical in
/-- The set `A` is a half of the row `M` for which the row can be deleted. -/
structure IsRemovable : Prop where
  half : ∑ m, G.inner M A m = 1
  near_le : ∑ r, ∑ v, G.mass r v * (if G.Near M A r v then 1 else 0) ≤ 1 / 2
  not_adj : ∀ {r v m}, G.Near M A r v → 0 < G.mass r v → m ∉ A → 0 < G.mass M m →
    ¬ G.adj M m r v
  room : ∀ {r v m}, G.Near M A r v → 0 < G.mass r v → m ∉ A → 0 < G.mass M m →
    ∑ s, (if s = M then 0 else
      ∑ w, G.mass s w * (if G.adj r v s w ∨ s ≠ r ∧ G.adj M m s w then 1 else 0)) ≤ 1 / 2

theorem inner_nonneg (m : V) : 0 ≤ G.inner M A m :=
  mul_nonneg (G.mass_nonneg M m) (by split_ifs <;> norm_num)

theorem outer_nonneg (m : V) : 0 ≤ G.outer M A m :=
  mul_nonneg (G.mass_nonneg M m) (by split_ifs <;> norm_num)

theorem inner_add_outer (m : V) : G.inner M A m + G.outer M A m = 2 * G.mass M m := by
  rw [inner, outer]; split_ifs <;> ring

variable {G M A}

theorem mass_pos_of_outer_ne {m : V} (h : G.outer M A m ≠ 0) : 0 < G.mass M m ∧ m ∉ A := by
  refine ⟨(G.mass_nonneg M m).lt_of_ne' fun h0 ↦ h (by rw [outer, h0, zero_mul]), fun hm ↦ h ?_⟩
  rw [outer, ite_eq_left hm, mul_zero]

theorem mass_pos_of_inner_ne {m : V} (h : G.inner M A m ≠ 0) : 0 < G.mass M m ∧ m ∈ A := by
  refine ⟨(G.mass_nonneg M m).lt_of_ne' fun h0 ↦ h (by rw [inner, h0, zero_mul]), ?_⟩
  by_contra hm
  exact h (by rw [inner, ite_eq_right hm, mul_zero])

theorem sum_outer (h : ∑ m, G.inner M A m = 1) : ∑ m, G.outer M A m = 1 := by
  have h1 : ∑ m, (G.inner M A m + G.outer M A m) = 2 := by
    simp only [inner_add_outer, ← mul_sum, G.sum_mass, mul_one]
  rw [sum_add_distrib, h] at h1
  linarith

variable (G M A) in
open scoped Classical in
/-- The masses after the deletion: the tag of a label near `A` is a random label outside `A`. -/
noncomputable def splitMass (r : R) (a : V × V) : ℝ :=
  G.mass r a.2 * if G.Near M A r a.2 then G.outer M A a.1 else G.mass M a.1

variable (G M A) in
/-- The conflicts after the deletion: labels near `A` get the conflicts of their tags. -/
def splitAdj (r : R) (a : V × V) (s : R) (b : V × V) : Prop :=
  r ≠ s ∧ r ≠ M ∧ s ≠ M ∧
    (G.adj r a.2 s b.2 ∨ (G.Near M A r a.2 ∧ G.adj M a.1 s b.2) ∨
      (G.Near M A s b.2 ∧ G.adj M b.1 r a.2))

theorem splitMass_nonneg (r : R) (a : V × V) : 0 ≤ G.splitMass M A r a :=
  mul_nonneg (G.mass_nonneg _ _) (by
    split_ifs
    exacts [G.outer_nonneg M A _, G.mass_nonneg _ _])

theorem mass_pos_of_splitMass_pos {r : R} {a : V × V} (h : 0 < G.splitMass M A r a) :
    0 < G.mass r a.2 ∧ 0 < G.mass M a.1 ∧ (G.Near M A r a.2 → a.1 ∉ A) := by
  have h1 := left_ne_zero_of_mul h.ne'
  have h2 := right_ne_zero_of_mul h.ne'
  refine ⟨(G.mass_nonneg _ _).lt_of_ne' h1, ?_⟩
  split_ifs at h2 with hn
  · exact ⟨(mass_pos_of_outer_ne h2).1, fun _ ↦ (mass_pos_of_outer_ne h2).2⟩
  · exact ⟨(G.mass_nonneg _ _).lt_of_ne' h2, fun h ↦ absurd h hn⟩

open scoped Classical in
/-- Averages over the labels of a row after the deletion. -/
theorem sum_splitMass (r : R) (g : V → V → ℝ) : ∑ a, G.splitMass M A r a * g a.1 a.2
    = ∑ v, G.mass r v * if G.Near M A r v then ∑ m, G.outer M A m * g m v
        else ∑ m, G.mass M m * g m v := by
  rw [Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun v _ ↦ ?_
  split_ifs with h <;> rw [mul_sum] <;> refine sum_congr rfl fun m _ ↦ ?_
  · rw [splitMass, ite_eq_left h]; ring
  · rw [splitMass, ite_eq_right h]; ring

/-- Without their tags the labels of any row have the old masses. -/
theorem sum_splitMass_snd (h : ∑ m, G.inner M A m = 1) (r : R) (g : V → ℝ) :
    ∑ a, G.splitMass M A r a * g a.2 = ∑ v, G.mass r v * g v := by
  refine (sum_splitMass r fun _ v ↦ g v).trans (sum_congr rfl fun v _ ↦ ?_)
  rw [← sum_mul, ← sum_mul, sum_outer h, G.sum_mass, ite_self, one_mul]

theorem outer_adj_le (r : R) (v : V) [DecidablePred fun m ↦ G.adj M m r v] :
    ∑ m, G.outer M A m * (if G.adj M m r v then 1 else 0) ≤ 2 * G.nbrMass r v M := by
  classical
  rw [nbrMass, mul_sum]
  refine sum_le_sum fun m _ ↦ ?_
  have h1 := G.inner_nonneg M A m
  have h2 := G.inner_add_outer M A m
  by_cases h : G.adj M m r v
  · rw [ite_eq_left h, ite_eq_left (G.symm h)]; linarith
  · rw [ite_eq_right h, ite_eq_right fun h' ↦ h (G.symm h')]; simp

private theorem ite_le_ite_one {p q : Prop} [Decidable p] [Decidable q] (h : p → q) :
    (if p then (1 : ℝ) else 0) ≤ if q then 1 else 0 := by
  split_ifs with h1 h2 <;> first | exact absurd (h h1) h2 | norm_num

open scoped Classical in
private theorem sum_split_nbr_near (h : G.IsRemovable M A) {r : R} {a : V × V}
    (ha : 0 < G.splitMass M A r a) (hn : G.Near M A r a.2) :
    ∑ s, ∑ b, G.splitMass M A s b * (if G.splitAdj M A r a s b then 1 else 0) ≤ 1 / 2 := by
  obtain ⟨hv, hm, hA⟩ := mass_pos_of_splitMass_pos ha
  refine le_trans (sum_le_sum fun s _ ↦ ?_) (h.room hn hv (hA hn) hm)
  split_ifs with hs
  · exact (sum_eq_zero fun b _ ↦ by
      rw [ite_eq_right fun h ↦ h.2.2.1 hs, mul_zero]).le
  rw [← sum_splitMass_snd h.half s fun w ↦
    if G.adj r a.2 s w ∨ s ≠ r ∧ G.adj M a.1 s w then (1 : ℝ) else 0]
  refine sum_le_sum fun b _ ↦ ?_
  rcases (splitMass_nonneg s b).eq_or_lt with h0 | h0
  · rw [← h0, zero_mul, zero_mul]
  refine mul_le_mul_of_nonneg_left (ite_le_ite_one fun hab ↦ ?_) h0.le
  obtain ⟨-, hm', hA'⟩ := mass_pos_of_splitMass_pos h0
  rcases hab.2.2.2 with h1 | h1 | h1
  exacts [.inl h1, .inr ⟨hab.1.symm, h1.2⟩, absurd h1.2 (h.not_adj hn hv (hA' h1.1) hm')]

open scoped Classical in
private theorem sum_split_nbr_far (h : G.IsRemovable M A) {r : R} {a : V × V}
    (ha : 0 < G.splitMass M A r a) (hn : ¬ G.Near M A r a.2) :
    ∑ s, ∑ b, G.splitMass M A s b * (if G.splitAdj M A r a s b then 1 else 0) ≤ 1 / 2 := by
  obtain ⟨hv, -, -⟩ := mass_pos_of_splitMass_pos ha
  set n := G.nbrMass r a.2 M with hn'
  have hn0 : 0 ≤ n := G.nbrMass_nonneg _ _ _
  have hs : ∀ s, ∑ b, G.splitMass M A s b * (if G.splitAdj M A r a s b then 1 else 0)
      ≤ G.nbrMass r a.2 s - (if s = M then n else 0)
        + (∑ w, G.mass s w * (if G.Near M A s w then 1 else 0)) * (2 * n) := by
    intro s
    have h2 : 0 ≤ (∑ w, G.mass s w * (if G.Near M A s w then 1 else 0)) * (2 * n) :=
      mul_nonneg (sum_nonneg fun w _ ↦ mul_nonneg (G.mass_nonneg _ _)
        (by split_ifs <;> norm_num)) (by linarith)
    by_cases hsM : s = M
    · rw [sum_eq_zero fun b _ ↦ by rw [ite_eq_right fun h ↦ h.2.2.1 hsM, mul_zero],
        ite_eq_left hsM, show G.nbrMass r a.2 s = n by rw [hn', hsM], sub_self, zero_add]
      exact h2
    rw [ite_eq_right hsM, sub_zero]
    calc ∑ b, G.splitMass M A s b * (if G.splitAdj M A r a s b then 1 else 0)
        ≤ ∑ b, (G.splitMass M A s b * (if G.adj r a.2 s b.2 then 1 else 0)
          + G.splitMass M A s b * (if G.Near M A s b.2 then
              (if G.adj M b.1 r a.2 then 1 else 0) else 0)) := by
          refine sum_le_sum fun b _ ↦ ?_
          rw [← mul_add]
          refine mul_le_mul_of_nonneg_left ?_ (splitMass_nonneg s b)
          by_cases hab : G.splitAdj M A r a s b
          · rw [ite_eq_left hab]
            rcases hab.2.2.2 with h1 | h1 | h1
            · rw [ite_eq_left h1]; split_ifs <;> norm_num
            · exact absurd h1.1 hn
            · rw [ite_eq_left h1.1, ite_eq_left h1.2]; split_ifs <;> norm_num
          · rw [ite_eq_right hab]; split_ifs <;> norm_num
      _ = G.nbrMass r a.2 s + ∑ w, G.mass s w * (if G.Near M A s w then
            ∑ m, G.outer M A m * (if G.adj M m r a.2 then 1 else 0) else 0) := by
          rw [sum_add_distrib, sum_splitMass_snd h.half s fun w ↦
              if G.adj r a.2 s w then (1 : ℝ) else 0,
            sum_splitMass s fun m w ↦ if G.Near M A s w then
              (if G.adj M m r a.2 then (1 : ℝ) else 0) else 0]
          congr 1
          refine sum_congr rfl fun w _ ↦ ?_
          split_ifs <;> simp
      _ ≤ _ := by
          rw [sum_mul]
          refine add_le_add_right (sum_le_sum fun w _ ↦ ?_) _
          rw [mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (G.mass_nonneg s w)
          split_ifs
          · rw [one_mul]; exact outer_adj_le r a.2
          · rw [zero_mul]
  refine (sum_le_sum fun s _ ↦ hs s).trans ?_
  rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, sum_ite_eq' univ M, ite_eq_left (mem_univ M)]
  have h1 : ∑ s, G.nbrMass r a.2 s ≤ 1 / 2 := G.sum_nbr_le r a.2 hv
  nlinarith [h.near_le]

/-- The measured graph after the deletion of the row `M`. -/
noncomputable def split (h : G.IsRemovable M A) : MeasuredGraph R (V × V) where
  mass := G.splitMass M A
  adj := G.splitAdj M A
  mass_nonneg := splitMass_nonneg
  sum_mass r := by simpa [G.sum_mass] using sum_splitMass_snd h.half r fun _ ↦ 1
  symm := fun ⟨h1, h2, h3, h⟩ ↦ ⟨h1.symm, h3, h2, by
    rcases h with h | h | h
    exacts [.inl (G.symm h), .inr (.inr h), .inr (.inl h)]⟩
  ne := fun h ↦ h.1
  sum_nbr_le := fun r a ha ↦ by
    by_cases hn : G.Near M A r a.2
    exacts [sum_split_nbr_near h ha hn, sum_split_nbr_far h ha hn]

end DenseLinks.MeasuredGraph
