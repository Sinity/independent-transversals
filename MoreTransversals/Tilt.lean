module

public import ConstantTen.Basic

@[expose] public section

/-!
# A local bound at a member of least potential

`Q` is any nonnegative weight on the choices of one label in every row. The potential of `X` is the
sum of `Q τ * (1 + s) ^ (number of rows where X and τ agree)`. In a closed family of independent
transversals, let `X` have the least potential. Leaving out one row lowers its potential. The mean
of the remaining parts over the rows is at least `d (4 d + 3 s) / (3 (d + s) (2 d + s))`.
-/

namespace Potential

open Finset Function
open ConstantTen (bl mem_bl bl_eq_empty deg Closed)

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The weight `(1 + s) ^ k`, where `k` is the number of rows of `S` in which `X` and `τ` agree. -/
def agr (s : ℝ) (S : Finset ι) (X τ : ι → κ) : ℝ := ∏ i ∈ S, if X i = τ i then 1 + s else 1

/-- The potential of `X` on the rows of `S`. -/
def pot (Q : (ι → κ) → ℝ) (s : ℝ) (S : Finset ι) (X : ι → κ) : ℝ := ∑ τ, Q τ * agr s S X τ

variable {Q : (ι → κ) → ℝ} {s : ℝ} {S : Finset ι} {X τ : ι → κ} {i j : ι}

omit [Fintype ι] [DecidableEq ι] [Fintype κ] in
theorem agr_nonneg (hs : 0 ≤ s) : 0 ≤ agr s S X τ :=
  prod_nonneg fun _ _ ↦ by split_ifs <;> linarith

theorem pot_nonneg (hQ : ∀ τ, 0 ≤ Q τ) (hs : 0 ≤ s) : 0 ≤ pot Q s S X :=
  sum_nonneg fun τ _ ↦ mul_nonneg (hQ τ) (agr_nonneg hs)

omit [Fintype κ] in
theorem agr_univ (i : ι) :
    agr s univ X τ = (if X i = τ i then 1 + s else 1) * agr s (univ.erase i) X τ :=
  (mul_prod_erase univ _ (mem_univ i)).symm

omit [Fintype ι] [Fintype κ] in
theorem agr_update (hi : i ∉ S) (a : κ) : agr s S (update X i a) τ = agr s S X τ :=
  prod_congr rfl fun j hj ↦ by rw [update_of_ne (ne_of_mem_of_not_mem hj hi)]

theorem pot_update (hi : i ∉ S) (a : κ) : pot Q s S (update X i a) = pot Q s S X := by
  simp only [pot, agr_update hi]

theorem pot_erase_le (hQ : ∀ τ, 0 ≤ Q τ) (hs : 0 ≤ s) (i : ι) :
    pot Q s (univ.erase i) X ≤ pot Q s univ X := by
  refine sum_le_sum fun τ _ ↦ mul_le_mul_of_nonneg_left ?_ (hQ τ)
  rw [agr_univ i]
  refine le_mul_of_one_le_left (agr_nonneg hs) ?_
  split_ifs <;> linarith

/-- The sum of the potentials over the labels in `B` written into row `i`. -/
theorem sum_pot_update (B : Finset κ) (i : ι) : ∑ a ∈ B, pot Q s univ (update X i a) =
    ∑ τ, Q τ * ((#B + if τ i ∈ B then s else 0) * agr s (univ.erase i) X τ) := by
  simp only [pot]
  rw [sum_comm]
  refine sum_congr rfl fun τ _ ↦ ?_
  rw [← mul_sum]
  congr 1
  have e (a : κ) : agr s univ (update X i a) τ =
      (1 + if a = τ i then s else 0) * agr s (univ.erase i) X τ := by
    rw [agr_univ i, agr_update (notMem_erase i _), update_self]
    split_ifs <;> simp
  simp only [e]
  rw [← sum_mul, sum_add_distrib, sum_ite_eq']
  simp

theorem sum_pot_update_le (hQ : ∀ τ, 0 ≤ Q τ) (hs : 0 ≤ s) (B : Finset κ) (i : ι) :
    ∑ a ∈ B, pot Q s univ (update X i a) ≤ (#B + s) * pot Q s (univ.erase i) X := by
  rw [sum_pot_update, pot, mul_sum]
  refine sum_le_sum fun τ _ ↦ ?_
  have h1 := mul_nonneg (hQ τ) (agr_nonneg (S := univ.erase i) (X := X) (τ := τ) hs)
  split_ifs <;> nlinarith

theorem sum_pot_update_univ (i : ι) : ∑ a, pot Q s univ (update X i a) =
    (Fintype.card κ + s) * pot Q s (univ.erase i) X := by
  rw [sum_pot_update, pot, mul_sum]
  refine sum_congr rfl fun τ _ ↦ ?_
  simp only [mem_univ, if_true, card_univ]
  ring

/-- The inequality between numbers behind the bound. Here `f` is a number of free labels. -/
theorem scalar {d s f : ℝ} (hd : 0 < d) (hs : 0 < s) (h0 : 0 ≤ f) (h2 : f ≤ 2 * d) :
    d * (1 + (2 * d + s) / (2 * (d + s))) ≤
      2 * d - d * (s / (s + max (f - d) 0)) - (2 * d + s) / (2 * (d + s)) * (f - d) +
        (2 * d + s) / 2 * (f / (s + f)) := by
  rcases le_total f d with h | h
  · rw [max_eq_right (by linarith), add_zero, div_self hs.ne']
    have h1 : (2 * d + s) / (2 * (d + s)) * f ≤ (2 * d + s) / 2 * (f / (s + f)) := by
      have e1 : (2 * d + s) / (2 * (d + s)) * f = (2 * d + s) * f / 2 * (1 / (d + s)) := by
        field_simp
      have e2 : (2 * d + s) / 2 * (f / (s + f)) = (2 * d + s) * f / 2 * (1 / (s + f)) := by
        field_simp
      rw [e1, e2]
      have : 1 / (d + s) ≤ 1 / (s + f) := one_div_le_one_div_of_le (by linarith) (by linarith)
      gcongr
    linarith
  · obtain ⟨g, rfl⟩ : ∃ g, f = d + g := ⟨f - d, by ring⟩
    have hg : 0 ≤ g := by linarith
    have hg' : 0 ≤ d - g := by linarith
    rw [show d + g - d = g by ring, max_eq_left hg]
    have e : 2 * d - d * (s / (s + g)) - (2 * d + s) / (2 * (d + s)) * g +
        (2 * d + s) / 2 * ((d + g) / (s + (d + g))) -
        d * (1 + (2 * d + s) / (2 * (d + s))) =
        g * (d - g) * (2 * d ^ 2 + 2 * d * s + s ^ 2 + (2 * d + s) * g) /
          (2 * (d + s) * (s + (d + g)) * (s + g)) := by
      field_simp
      ring
    have : 0 ≤ g * (d - g) * (2 * d ^ 2 + 2 * d * s + s ^ 2 + (2 * d + s) * g) /
        (2 * (d + s) * (s + (d + g)) * (s + g)) := by positivity
    linarith

section

variable {G : SimpleGraph (ι × κ)} [DecidableRel G.Adj] {d : ℕ} {F : Finset (ι → κ)}

/-- The number of labels of row `i` that `X` does not block. -/
def free (G : SimpleGraph (ι × κ)) [DecidableRel G.Adj] (X : ι → κ) (i : ι) : ℕ :=
  #{a | bl G X (i, a) = ∅}

variable (h : Closed G d F) (hX : X ∈ F) (hQ : ∀ τ, 0 ≤ Q τ) (hs : 0 ≤ s)
  (hmin : ∀ Y ∈ F, pot Q s univ X ≤ pot Q s univ Y)

omit [DecidableEq κ] in
include h in
theorem free_le (i : ι) : free G X i ≤ 2 * d := by
  rw [← h.size]
  exact card_le_univ _

include h hX hQ hs hmin

theorem row_le (i : ι) : free G X i * pot Q s univ X ≤
    (s + free G X i) * pot Q s (univ.erase i) X := by
  set v := pot Q s univ X
  set r := pot Q s (univ.erase i) X
  have h1 (a : κ) : (if bl G X (i, a) = ∅ then v - r else 0) + r ≤
      pot Q s univ (update X i a) := by
    split_ifs with ha
    · have := hmin _ (h.move X hX (i, a) ha)
      simpa using this
    · rw [zero_add]
      calc
        r = pot Q s (univ.erase i) (update X i a) := (pot_update (notMem_erase i _) a).symm
        _ ≤ _ := pot_erase_le hQ hs i
  have h2 := sum_le_sum fun a (_ : a ∈ univ) ↦ h1 a
  rw [sum_pot_update_univ, sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul,
    nsmul_eq_mul, card_univ] at h2
  change (free G X i : ℝ) * (v - r) + _ ≤ _ at h2
  linarith

/-- A label with one blocker `j`: first change row `j`. -/
theorem single_le {u : ι × κ} (hu : bl G X u = {j}) :
    max ((free G X j : ℝ) - d) 0 * pot Q s univ X ≤
      (max ((free G X j : ℝ) - d) 0 + s) * pot Q s univ (update X u.1 u.2) := by
  set v := pot Q s univ X
  set w := pot Q s univ (update X u.1 u.2)
  have hw : 0 ≤ w := pot_nonneg hQ hs
  have hj : j ≠ u.1 := by
    rintro rfl
    exact h.self_notMem X u (by simp [hu])
  let Y : Finset κ := {b | bl G X (j, b) = ∅ ∧ ¬ G.Adj u (j, b)}
  have hY : (free G X j : ℝ) - d ≤ #Y := by
    have h1 : free G X j ≤ #Y + deg G u j := by
      refine (card_le_card fun b hb ↦ ?_).trans (card_union_le _ _)
      simp only [mem_filter, mem_univ, true_and, mem_union, Y] at hb ⊢
      tauto
    have h2 : (free G X j : ℝ) ≤ #Y + deg G u j := by exact_mod_cast h1
    have h3 : (deg G u j : ℝ) ≤ d := by exact_mod_cast h.deg_le u j
    linarith
  have h1 : #Y * v ≤ (#Y + s) * w := by
    calc
      #Y * v = ∑ _b ∈ Y, v := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ b ∈ Y, pot Q s univ (update (update X u.1 u.2) j b) := by
        refine sum_le_sum fun b hb ↦ ?_
        obtain ⟨hb1, hb2⟩ := (mem_filter.1 hb).2
        rw [update_comm hj.symm]
        exact hmin _ (h.move_two hX (y := (j, b)) hb1 (by simp [hu]) hb2)
      _ ≤ (#Y + s) * pot Q s (univ.erase j) (update X u.1 u.2) := sum_pot_update_le hQ hs Y j
      _ ≤ _ := by
        gcongr
        exact pot_erase_le hQ hs j
  have h2 : max ((free G X j : ℝ) - d) 0 ≤ #Y := max_le hY (Nat.cast_nonneg _)
  have h3 : 0 ≤ max ((free G X j : ℝ) - d) 0 := le_max_right _ _
  rcases le_total v w with hvw | hvw
  · nlinarith
  · nlinarith

/-- The bound at a member of least potential. -/
theorem local_bound (hs' : 0 < s) :
    Fintype.card ι * (d * (4 * d + 3 * s)) * pot Q s univ X ≤
      3 * (d + s) * (2 * d + s) * ∑ i, pot Q s (univ.erase i) X := by
  have hd := h.d_pos
  set v := pot Q s univ X with hv
  have hv0 : 0 ≤ v := pot_nonneg hQ hs
  set f : ι → ℝ := fun i ↦ free G X i
  set r : ι → ℝ := fun i ↦ pot Q s (univ.erase i) X
  set B : ι → ℝ := fun j ↦ s / (s + max (f j - d) 0)
  set l : ℝ := (2 * d + s) / (2 * (d + s))
  have hf0 (j) : 0 ≤ f j := Nat.cast_nonneg _
  have hf2 (j) : f j ≤ 2 * d := by
    have : (free G X j : ℝ) ≤ ((2 * d : ℕ) : ℝ) := Nat.cast_le.2 (free_le h j)
    simpa using this
  have hm (j) : 0 ≤ max (f j - d) 0 := le_max_right _ _
  have hl : 0 < l := by positivity
  have hB (j) : s / (s + d) ≤ B j := by
    refine div_le_div_of_nonneg_left hs (by linarith [hm j]) ?_
    have : max (f j - d) 0 ≤ d := max_le (by linarith [hf2 j]) hd.le
    linarith
  -- one label
  have one (u : ι × κ) : v - pot Q s univ (update X u.1 u.2) ≤
      v * (∑ j ∈ bl G X u, B j + l * (#(bl G X u) - 1 + if bl G X u = ∅ then 1 else 0)) := by
    have hw : 0 ≤ pot Q s univ (update X u.1 u.2) := pot_nonneg hQ hs
    rcases Nat.lt_or_ge #(bl G X u) 2 with hb | hb
    · interval_cases hc : #(bl G X u)
      · have h0 := card_eq_zero.1 hc
        have := hmin _ (h.move X hX u h0)
        simp [h0]
        linarith
      · obtain ⟨j, hj⟩ := card_eq_one.1 hc
        have h1 := single_le h hX hQ hs hmin hj
        simp only [hj, sum_singleton, singleton_ne_empty, if_false, Nat.cast_one, sub_self,
          add_zero, mul_zero, B]
        have hp : 0 < s + max (f j - d) 0 := by linarith [hm j]
        rw [mul_div_assoc', le_div_iff₀ hp]
        change max (f j - d) 0 * v ≤ (max (f j - d) 0 + s) * _ at h1
        linarith
    · have hne : bl G X u ≠ ∅ := by rintro e; simp [e] at hb
      have hb' : (2 : ℝ) ≤ #(bl G X u) := by exact_mod_cast hb
      have h1 : #(bl G X u) * (s / (s + d)) ≤ ∑ j ∈ bl G X u, B j := by
        rw [← nsmul_eq_mul, ← sum_const]
        exact sum_le_sum fun j _ ↦ hB j
      have h2 : 1 ≤ 2 * (s / (s + d)) + l := by
        have e : 2 * (s / (s + d)) + l - 1 = 3 * s / (2 * (d + s)) := by
          simp only [l]
          field_simp
          ring
        have : 0 ≤ 3 * s / (2 * (d + s)) := by positivity
        linarith
      have h3 : 0 ≤ s / (s + d) := by positivity
      rw [if_neg hne, add_zero]
      have h4 : 1 ≤ ∑ j ∈ bl G X u, B j + l * (#(bl G X u) - 1) := by nlinarith
      nlinarith
  -- all labels
  have two := sum_le_sum fun u (_ : u ∈ univ) ↦ one u
  have hblocked (c : ι → ℝ) (hc : ∀ j, 0 ≤ c j) :
      ∑ u, ∑ j ∈ bl G X u, c j ≤ ∑ j, d * c j := by
    have e (u : ι × κ) : ∑ j ∈ bl G X u, c j = ∑ j, if j ∈ bl G X u then c j else 0 := by
      rw [sum_ite_mem, univ_inter]
    simp only [e]
    rw [sum_comm]
    refine sum_le_sum fun j _ ↦ ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have : (#{u | j ∈ bl G X u} : ℝ) ≤ d := by exact_mod_cast h.blocked_le X j
    exact mul_le_mul_of_nonneg_right this (hc j)
  have b1 := hblocked B fun j ↦ (by positivity : (0 : ℝ) ≤ s / (s + d)).trans (hB j)
  have b2 := hblocked (fun _ ↦ 1) fun _ ↦ zero_le_one
  have b3 : ∑ u : ι × κ, (if bl G X u = ∅ then (1 : ℝ) else 0) = ∑ i, f i := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ ↦ ?_
    simp only [f, free, sum_boole]
  have left : ∑ u : ι × κ, (v - pot Q s univ (update X u.1 u.2)) =
      ∑ i, (2 * d * v - (2 * d + s) * r i) := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [sum_sub_distrib, sum_pot_update_univ, sum_const, card_univ, nsmul_eq_mul, h.size]
    push_cast
    rfl
  have right : ∑ u, (∑ j ∈ bl G X u, B j +
      l * (#(bl G X u) - 1 + if bl G X u = ∅ then 1 else 0)) ≤
      ∑ j, (d * B j + l * (f j - d)) := by
    rw [sum_add_distrib, ← mul_sum, sum_add_distrib, sum_sub_distrib, b3, sum_add_distrib,
      ← mul_sum univ (fun i ↦ f i - (d : ℝ)) l, sum_sub_distrib f, ← mul_sum univ B (d : ℝ)]
    rw [← mul_sum] at b1
    simp only [sum_const, card_univ, nsmul_eq_mul, mul_one, Fintype.card_prod, h.size] at b2 ⊢
    push_cast
    have : ∑ u, (#(bl G X u) : ℝ) ≤ Fintype.card ι * d := by simpa using b2
    have := mul_le_mul_of_nonneg_left this hl.le
    linarith
  rw [left, ← mul_sum] at two
  have three := two.trans (mul_le_mul_of_nonneg_left right hv0)
  -- one row
  have row (i : ι) : v * (d * (1 + l)) ≤
      v * (2 * d - (d * B i + l * (f i - d))) + (2 * d + s) / 2 * r i := by
    have h1 := mul_le_mul_of_nonneg_left (scalar hd hs' (hf0 i) (hf2 i)) hv0
    have h2 : v * (f i / (s + f i)) ≤ r i := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith [hf0 i])]
      linarith [row_le h hX hQ hs hmin i]
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ (2 * d + s) / 2)
    simp only [B, l]
    linarith
  have four := sum_le_sum fun i (_ : i ∈ univ) ↦ row i
  rw [sum_const, card_univ, nsmul_eq_mul, sum_add_distrib, ← mul_sum, ← mul_sum,
    sum_sub_distrib] at four
  rw [sum_sub_distrib, ← mul_sum univ r (2 * d + s)] at three
  have five : Fintype.card ι * (v * (d * (1 + l))) ≤ 3 / 2 * (2 * d + s) * ∑ i, r i := by
    simp only [sum_const, card_univ, nsmul_eq_mul] at three four
    linarith
  have e : d * (1 + l) * (2 * (d + s)) = d * (4 * d + 3 * s) := by
    simp only [l]
    field_simp
    ring
  have six := mul_le_mul_of_nonneg_left five (by positivity : (0 : ℝ) ≤ 2 * (d + s))
  calc
    _ = 2 * (d + s) * (Fintype.card ι * (v * (d * (1 + l)))) := by rw [← e]; ring
    _ ≤ _ := six
    _ = _ := by ring

end

end Potential
