module

public import FreeSets
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The verified statements on sets of three and four rows, from Mathlib definitions only

The rows are the elements of `I`, and `μ i v` is the probability of the label `v` in the row `i`.
Conflicts are the edges of the graph `G` on the pairs `(i, v)`, and they are between different rows.
The assumption `union` says: for every conflict `p q`, the labels in conflict with `p` or with `q`
have total weight at most `1`. A choice `x` takes one label from each row, independently, and
`freeSets G k x` is the number of sets of `k` rows without a conflict inside the set.

* `free_four_le`: for `n ≥ 5` rows, the mean of `freeSets G 4` is at least
  `n.choose 4 * (1 - 1 / n) * (1 - 2 / n) * (1 - 3 / n)`.
* `free_three_le`: for `n ≥ 4` rows, the mean of `freeSets G 3` is at least
  `n.choose 3 * (1 - 1 / n) * (1 - 2 / n)`.
* `free_four_eq_iff`, `free_three_eq_iff`: equality holds if and only if there are `n` equal
  classes.
-/

@[expose] public section

namespace FreeSetsCheck

open Finset
open scoped Classical

variable {I V : Type*} [Fintype I] [Fintype V]

/-- The number of sets of `k` rows without a conflict inside the set. -/
noncomputable def freeSets (G : SimpleGraph (I × V)) (k : ℕ) (x : I → V) : ℕ :=
  #{T ∈ powersetCard k univ | ∀ i ∈ T, ∀ j ∈ T, ¬ G.Adj (i, x i) (j, x j)}

/-- There are `n` equal classes: every label of positive weight is in conflict with weight `1 / n`
in each other row, and conflict is transitive between labels of positive weight in different
rows. -/
def EqualClasses (μ : I → V → ℝ) (G : SimpleGraph (I × V)) : Prop :=
  (∀ i j, i ≠ j → ∀ a, 0 < μ i a → ∑ b with G.Adj (i, a) (j, b), μ j b = 1 / Fintype.card I) ∧
  ∀ i j k a b c, j ≠ k → 0 < μ i a → 0 < μ j b → 0 < μ k c →
    G.Adj (i, a) (j, b) → G.Adj (i, a) (k, c) → G.Adj (j, b) (k, c)

variable (μ : I → V → ℝ) (nonneg : ∀ i v, 0 ≤ μ i v) (sum_one : ∀ i, ∑ v, μ i v = 1)
  (G : SimpleGraph (I × V)) (row_ne : ∀ p q, G.Adj p q → p.1 ≠ q.1)
  (union : ∀ p q, G.Adj p q → ∑ r with G.Adj p r ∨ G.Adj q r, μ r.1 r.2 ≤ 1)

lemma choose_four (n : ℕ) :
    (n.choose 4 : ℝ) = (n : ℝ) * (n - 1) * (n - 2) * (n - 3) / 24 := by
  rcases n with _ | _ | _ | n
  · simp
  · simp [Nat.choose]
  · simp [Nat.choose]
  have h := Nat.descFactorial_eq_factorial_mul_choose (n + 3) 4
  simp only [Nat.descFactorial, Nat.factorial] at h
  have h : (((n + 3 - 3) * ((n + 3 - 2) * ((n + 3 - 1) * ((n + 3 - 0) * 1))) : ℕ) : ℝ) =
      24 * ((n + 3).choose 4 : ℝ) := by exact_mod_cast h
  rw [show n + 3 - 3 = n by omega, show n + 3 - 2 = n + 1 by omega,
    show n + 3 - 1 = n + 2 by omega] at h
  push_cast at h ⊢
  linarith

lemma choose_three (n : ℕ) : (n.choose 3 : ℝ) = (n : ℝ) * (n - 1) * (n - 2) / 6 := by
  rcases n with _ | _ | n
  · simp
  · simp [Nat.choose]
  have h := Nat.descFactorial_eq_factorial_mul_choose (n + 2) 3
  simp only [Nat.descFactorial, Nat.factorial] at h
  have h : (((n + 2 - 2) * ((n + 2 - 1) * ((n + 2 - 0) * 1)) : ℕ) : ℝ) =
      6 * ((n + 2).choose 3 : ℝ) := by exact_mod_cast h
  rw [show n + 2 - 2 = n by omega, show n + 2 - 1 = n + 1 by omega] at h
  push_cast at h ⊢
  linarith

include union in
lemma union_ofGraph : (FreeSets.ofGraph μ nonneg sum_one G row_ne).Union := by
  intro p q h
  have h1 : G.Adj p q := by
    by_contra h2
    simp [FreeSets.System.con, FreeSets.System.e, FreeSets.ofGraph, h2] at h
  have h2 := union p q h1
  rw [sum_filter] at h2
  have h3 : ∑ r, (if G.Adj p r ∨ G.Adj q r then μ r.1 r.2 else 0) =
      1 - (FreeSets.ofGraph μ nonneg sum_one G row_ne).gap p q := by
    rw [← FreeSets.System.int_same (S := FreeSets.ofGraph μ nonneg sum_one G row_ne) p,
      FreeSets.System.gap, ← FreeSets.System.int_sub]
    refine sum_congr rfl fun r _ ↦ ?_
    simp only [FreeSets.System.con, FreeSets.System.e, FreeSets.ofGraph]
    by_cases h4 : G.Adj p r <;> by_cases h5 : G.Adj q r <;> simp [h4, h5]
  linarith

lemma target_eq (hn : 5 ≤ Fintype.card I) : FreeSets.target (Fintype.card I) =
    24 * ((Fintype.card I).choose 4 * ((1 - 1 / Fintype.card I) * (1 - 2 / Fintype.card I) *
      (1 - 3 / Fintype.card I))) := by
  have : (Fintype.card I : ℝ) ≠ 0 := by
    have : Fintype.card I ≠ 0 := by omega
    exact_mod_cast this
  rw [choose_four, FreeSets.target]
  field_simp

lemma target_three (hn : 4 ≤ Fintype.card I) :
    ((Fintype.card I : ℝ) - 1) ^ 2 * (((Fintype.card I : ℝ) - 2) ^ 2 / Fintype.card I) =
      6 * ((Fintype.card I).choose 3 * ((1 - 1 / Fintype.card I) * (1 - 2 / Fintype.card I))) := by
  have : (Fintype.card I : ℝ) ≠ 0 := by
    have : Fintype.card I ≠ 0 := by omega
    exact_mod_cast this
  rw [choose_three]
  field_simp

lemma classes_iff :
    (FreeSets.ofGraph μ nonneg sum_one G row_ne).Classes ↔ EqualClasses μ G := by
  set S := FreeSets.ofGraph μ nonneg sum_one G row_ne with hS
  have hsame (p q : I × V) : S.same p q = if p.1 = q.1 then 1 else 0 := by
    simp [FreeSets.System.same, FreeSets.System.s, hS, FreeSets.ofGraph]
  have hcon (p q : I × V) : S.con p q = if G.Adj p q then 1 else 0 := by
    simp [FreeSets.System.con, FreeSets.System.e, hS, FreeSets.ofGraph]
  have hpart (i j : I) (a b : V) :
      S.part (i, a) (j, b) = ∑ c with G.Adj (i, a) (j, c), μ j c := by
    change ∑ r : I × V, μ r.1 r.2 * (S.con (i, a) r * S.same (j, b) r) = _
    rw [Fintype.sum_prod_type, sum_eq_single j (fun k _ h ↦ by simp [hsame, h.symm]) (by simp),
      sum_filter]
    simp [hsame, hcon]
  refine ⟨fun h ↦ ?_, fun ⟨h2, h3⟩ ↦ ⟨?_, ?_⟩⟩
  · refine ⟨fun i j hij a ha ↦ ?_, fun i j k a b c hjk ha hb hc hab hac ↦ ?_⟩
    · obtain ⟨b, hb⟩ : ∃ b, 0 < μ j b := by
        by_contra h4
        push Not at h4
        have := sum_nonpos fun b (_ : b ∈ univ) ↦ h4 b
        linarith [sum_one j]
      rw [← hpart i j a b]
      exact h.part_eq (i, a) (j, b) ha hb (by simp [hsame, hij])
    · have := h.trans (i, a) (j, b) (k, c) ha hb hc (by simp [hcon, hab]) (by simp [hcon, hac])
        (by simp [hsame, hjk])
      simpa [hcon] using this
  · rintro ⟨i, a⟩ ⟨j, b⟩ ha _ hab
    rw [hpart]
    exact h2 i j (by simpa [hsame] using hab) a ha
  · rintro ⟨i, a⟩ ⟨j, b⟩ ⟨k, c⟩ ha hb hc hab hac hbc
    have := h3 i j k a b c (by simpa [hsame] using hbc) ha hb hc (by simpa [hcon] using hab)
      (by simpa [hcon] using hac)
    simp [hcon, this]

include nonneg sum_one row_ne union in
/-- **The bound for four rows.** -/
theorem free_four_le (hn : 5 ≤ Fintype.card I) :
    ((Fintype.card I).choose 4 : ℝ) * ((1 - 1 / Fintype.card I) * (1 - 2 / Fintype.card I) *
      (1 - 3 / Fintype.card I)) ≤ ∑ x : I → V, (∏ i, μ i (x i)) * (freeSets G 4 x : ℝ) := by
  have h := (FreeSets.System.target_le (union_ofGraph μ nonneg sum_one G row_ne union) hn).1
  rw [FreeSets.sum4_free4_eq, target_eq hn] at h
  unfold freeSets
  linarith

include nonneg sum_one row_ne union in
/-- **Equality for four rows.** -/
theorem free_four_eq_iff (hn : 5 ≤ Fintype.card I) :
    ∑ x : I → V, (∏ i, μ i (x i)) * (freeSets G 4 x : ℝ) = ((Fintype.card I).choose 4 : ℝ) *
      ((1 - 1 / Fintype.card I) * (1 - 2 / Fintype.card I) * (1 - 3 / Fintype.card I)) ↔
    EqualClasses μ G := by
  set S := FreeSets.ofGraph μ nonneg sum_one G row_ne with hS
  have hU : S.Union := union_ofGraph μ nonneg sum_one G row_ne union
  have h1 : ∑ x : I → V, (∏ i, μ i (x i)) * (freeSets G 4 x : ℝ) =
      ((Fintype.card I).choose 4 : ℝ) * ((1 - 1 / Fintype.card I) * (1 - 2 / Fintype.card I) *
        (1 - 3 / Fintype.card I)) ↔
      S.sum4 FreeSets.Pattern.free4 = FreeSets.target (Fintype.card I) := by
    rw [FreeSets.sum4_free4_eq, target_eq hn]
    unfold freeSets
    constructor <;> intro h <;> linarith
  rw [h1, ← classes_iff μ nonneg sum_one G row_ne]
  exact ⟨fun h ↦ .of_eq hU (by omega) ((FreeSets.System.target_le hU hn).2 h),
    fun h ↦ h.sum4_eq (by omega)⟩

include nonneg sum_one row_ne union in
/-- **The bound for three rows.** -/
theorem free_three_le (hn : 4 ≤ Fintype.card I) :
    ((Fintype.card I).choose 3 : ℝ) * ((1 - 1 / Fintype.card I) * (1 - 2 / Fintype.card I)) ≤
      ∑ x : I → V, (∏ i, μ i (x i)) * (freeSets G 3 x : ℝ) := by
  have h := (FreeSets.System.three_le (union_ofGraph μ nonneg sum_one G row_ne union) hn).1
  rw [FreeSets.sum4_free3_eq, target_three hn] at h
  unfold freeSets
  linarith

include nonneg sum_one row_ne union in
/-- **Equality for three rows.** -/
theorem free_three_eq_iff (hn : 4 ≤ Fintype.card I) :
    ∑ x : I → V, (∏ i, μ i (x i)) * (freeSets G 3 x : ℝ) =
      ((Fintype.card I).choose 3 : ℝ) * ((1 - 1 / Fintype.card I) * (1 - 2 / Fintype.card I)) ↔
    EqualClasses μ G := by
  have hU := union_ofGraph μ nonneg sum_one G row_ne union
  rw [← classes_iff μ nonneg sum_one G row_ne]
  have h1 := FreeSets.sum4_free3_eq (nonneg := nonneg) (sum_one := sum_one) (row_ne := row_ne)
  have h2 := target_three hn
  unfold freeSets
  exact ⟨fun h ↦ .of_eq hU (by omega) ((FreeSets.System.three_le hU hn).2 (by linarith)),
    fun h ↦ by linarith [h.three_eq (by omega)]⟩

end FreeSetsCheck

#print axioms FreeSetsCheck.free_four_le
#print axioms FreeSetsCheck.free_four_eq_iff
#print axioms FreeSetsCheck.free_three_le
#print axioms FreeSetsCheck.free_three_eq_iff
