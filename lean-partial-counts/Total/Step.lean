import Total.Strict

/-!
# Equality in the avoidance bound, one row at a time

Rows of mass two, marks of mass one. If the marks are avoided with the smallest possible probability,
they lie in one row, they have no conflicts, and the remaining labels of this row satisfy the same
equality with one row less.
-/

open Finset Function FreeLabel NTCoeff Neutral
open scoped Classical
namespace Total.Row

variable {R : Type*} {L : R → Type*} [Fintype R] [∀ r, Fintype (L r)]
  {G : SimpleGraph (Σ r, L r)} {m : (Σ r, L r) → ℝ}

/-- The range of `r` in the published theorems. -/
structure Range (r : ℝ) : Prop where
  pos : 0 < r
  lt_one : r < 1
  log : rate (r/(1-r)) ≤ Real.log (1+r/(1-r))

/-- Both ranges of the published bound in one form. The gain is larger than the correction. -/
theorem avoid_gain {r : ℝ} (hr : Range r) {A : Finset R} (hA : A.Nonempty) :
    ∃ γ, del r #A < γ ∧ ∀ (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ), Partial G m →
      ∀ S : Set (Σ r, L r), ∑ i ∈ A, mark S m i ≤ 1 →
        ((1-r) + del r #A * room G m A + γ * (1 - ∑ i ∈ A, mark S m i)) *
          FreeLabel.count G m (vac (r/(1-r)) m) A ≤
            FreeLabel.count G (off S m) (vac (r/(1-r)) m) A := by
  have hd := del_pos hr.pos #A
  rcases le_total r (1/2) with h2 | h2
  · exact ⟨2 * del r #A, by linarith, ring_avoid hr.pos h2 hA⟩
  · refine ⟨(1-r)*(r - del r #A), ?_, up_avoid h2 hr.lt_one hr.log hA⟩
    have h1 := upper_bound hr.pos hr.lt_one hr.log
    have h3 := (del_anti hr.pos hr.lt_one.le hA.card_pos).trans (upper_del h2 h1).1
    have h4 := mul_le_mul h3 (show 2-r ≤ 3/2 by linarith) (by linarith) (by norm_num)
    nlinarith

/-- Equality for marks of mass one in the rows of `A`. -/
def Eq1 (r : ℝ) (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ) (A : Finset R)
    (S : Set (Σ r, L r)) : Prop :=
  FreeLabel.count G (off S m) (vac (r/(1-r)) m) A ≤
    ((1-r) + del r #A) * FreeLabel.count G m (vac (r/(1-r)) m) A

/-- **Equality in the deletion of one row.** All labels of the row have load one, and their
neighbourhoods are avoided with the smallest probability. -/
theorem deletion_eq {r : ℝ} (hr : Range r) {A : Finset R} {i : R} (hi : i ∈ A)
    (hB : (A.erase i).Nonempty) (h : Partial G m) (hx : 0 < mass m i)
    (hroom : ∑ k ∈ A.erase i, lk G m i k ≤ mass m i * room G m (A.erase i))
    (heq : FreeLabel.count G m (vac (r/(1-r)) m) A ≤
      (1/r - r + del r #(A.erase i) * mass m i) *
        FreeLabel.count G m (vac (r/(1-r)) m) (A.erase i)) :
    ((1/r - r + del r #(A.erase i) * mass m i) *
        FreeLabel.count G m (vac (r/(1-r)) m) (A.erase i) ≤
      FreeLabel.count G m (vac (r/(1-r)) m) A) ∧ room G m (A.erase i) = 1 ∧ ∀ a, 0 < m ⟨i, a⟩ →
      ∑ k ∈ A.erase i, mark (nbr G ⟨i, a⟩) m k = 1 ∧ Eq1 r G m (A.erase i) (nbr G ⟨i, a⟩) := by
  obtain ⟨γ, hγ, hav⟩ := avoid_gain (L := L) hr hB
  have hd := del_pos hr.pos #(A.erase i)
  have hK := FreeLabel.count_pos (G := G) h.nonneg
    (vac_pos (div_pos hr.pos (sub_pos.mpr hr.lt_one)) h.rows) (A.erase i)
  rw [count_row hi, vac_eq hr.pos hr.lt_one] at heq ⊢
  unfold Eq1
  set d := del r #(A.erase i)
  set K := FreeLabel.count G m (vac (r/(1-r)) m) (A.erase i)
  set ρ := room G m (A.erase i)
  set ld := fun a ↦ ∑ k ∈ A.erase i, mark (nbr G ⟨i, a⟩) m k with hld
  set C := fun a ↦ FreeLabel.count G (off (nbr G ⟨i, a⟩) m) (vac (r/(1-r)) m) (A.erase i) with hC
  have hC' (a) : ((1-r) + d*ρ + γ*(1 - ld a)) * K ≤ C a := hav G m h _ (load_part_le h _ _)
  have hl (a) : ld a ≤ 1 := load_part_le h _ _
  have e1 : ∑ a, m ⟨i, a⟩ * ld a = ∑ k ∈ A.erase i, lk G m i k := sum_load _ _
  have e2 : ∑ a, m ⟨i, a⟩ = mass m i := rfl
  have ρ1 : ρ ≤ 1 := (room_bounds h.rows _).2
  set cr := ∑ k ∈ A.erase i, lk G m i k
  -- the sum of nonnegative terms
  have f0 (a) : 0 ≤ m ⟨i, a⟩ * (C a - ((1-r) + d*ρ + γ*(1 - ld a)) * K) :=
    mul_nonneg (h.nonneg _) (sub_nonneg.mpr (hC' a))
  have g0 (a) : 0 ≤ m ⟨i, a⟩ * (1 - ld a) := mul_nonneg (h.nonneg _) (sub_nonneg.mpr (hl a))
  have g1 : ∑ a, m ⟨i, a⟩ * (1 - ld a) = mass m i - cr := by
    rw [← e1, ← e2, ← sum_sub_distrib]; exact sum_congr rfl fun a _ ↦ by ring
  have f1 : ∑ a, m ⟨i, a⟩ * (C a - ((1-r) + d*ρ + γ*(1 - ld a)) * K) =
      ∑ a, m ⟨i, a⟩ * C a - ((1-r) + d*ρ) * mass m i * K - γ * (mass m i - cr) * K := by
    rw [← g1, ← e2, mul_sum, mul_sum, sum_mul, sum_mul, ← sum_sub_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun a _ ↦ by ring
  have F0 := sum_nonneg fun a (_ : a ∈ univ) ↦ f0 a
  have G0 := sum_nonneg fun a (_ : a ∈ univ) ↦ g0 a
  rw [g1] at G0
  rw [f1] at F0
  have t1 : 0 ≤ d * (mass m i * ρ - cr) * K :=
    mul_nonneg (mul_nonneg hd.le (sub_nonneg.mpr hroom)) hK.le
  have t2 : 0 ≤ (γ - d) * (mass m i - cr) * K :=
    mul_nonneg (mul_nonneg (sub_pos.mpr hγ).le G0) hK.le
  have z1 : (γ - d) * (mass m i - cr) * K = 0 := by linarith
  have z2 : ∑ a, m ⟨i, a⟩ * C a - ((1-r) + d*ρ) * mass m i * K -
      γ * (mass m i - cr) * K = 0 := by linarith
  have hcr : mass m i - cr = 0 := by
    rcases mul_eq_zero.mp z1 with h' | h'
    · exact (mul_eq_zero.mp h').resolve_left (sub_pos.mpr hγ).ne'
    · exact absurd h' hK.ne'
  have hρ : ρ = 1 := by
    refine le_antisymm ρ1 ?_
    have : mass m i * 1 ≤ mass m i * ρ := by linarith
    exact le_of_mul_le_mul_left this hx
  refine ⟨by linarith, hρ, fun a ha ↦ ?_⟩
  rw [← g1] at hcr
  rw [← f1] at z2
  have a1 := (sum_eq_zero_iff_of_nonneg fun a _ ↦ g0 a).mp hcr a (mem_univ a)
  have a2 := (sum_eq_zero_iff_of_nonneg fun a _ ↦ f0 a).mp z2 a (mem_univ a)
  have b1 := (mul_eq_zero.mp a1).resolve_left ha.ne'
  have b2 := (mul_eq_zero.mp a2).resolve_left ha.ne'
  refine ⟨by linarith, ?_⟩
  rw [b1, hρ] at b2
  change C a ≤ _
  linarith

end Total.Row
