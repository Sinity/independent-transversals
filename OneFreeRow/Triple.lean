module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Estimates for three rows

Three rows of labels with masses, and for each pair of rows a function with values in `[0, 1]` that
is `1` for conflicts. Every label has conflicts of mass at most `1` with the two other rows. The
rows are arranged in a cycle, and `Triple.rot` starts the cycle with the next row. So a definition
or an estimate is needed for one row or one pair of rows only.

* `Triple.count_eq`: inclusion and exclusion for the mass of the choices without conflicts.
* `Triple.le_count`: a lower bound for that mass, from the choice in one row.
* `Triple.edge_mul_le`: a lower bound for the wedges at two rows.
* `Triple.sum_edge_mul_le`: a lower bound for all wedges.
-/

@[expose] public section

namespace OneFreeRow

open Finset

/-- Masses of the labels in three rows and conflicts between them. The conflicts `c₁` are between
the second and the third row, `c₂` between the third and the first, `c₃` between the first and the
second. -/
structure Triple (V : Type*) where
  /-- The masses in the first row. -/
  m₁ : V → ℝ
  /-- The masses in the second row. -/
  m₂ : V → ℝ
  /-- The masses in the third row. -/
  m₃ : V → ℝ
  /-- The conflicts between the second and the third row. -/
  c₁ : V → V → ℝ
  /-- The conflicts between the third and the first row. -/
  c₂ : V → V → ℝ
  /-- The conflicts between the first and the second row. -/
  c₃ : V → V → ℝ

namespace Triple

variable {V : Type*}

/-- The same rows, starting with the second. -/
def rot (S : Triple V) : Triple V := ⟨S.m₂, S.m₃, S.m₁, S.c₂, S.c₃, S.c₁⟩

variable [Fintype V] (S : Triple V)

/-- The mass of the first row. -/
def mass : ℝ := ∑ x, S.m₁ x

/-- The conflicts of a label of the first row with the second row. -/
def next (x : V) : ℝ := ∑ y, S.m₂ y * S.c₃ x y

/-- The conflicts of a label of the first row with the third row. -/
def prev (x : V) : ℝ := ∑ z, S.m₃ z * S.c₂ z x

/-- The mass of the conflicts between the first and the second row. -/
def edge : ℝ := ∑ x, S.m₁ x * S.next x

/-- The mass of the pairs of conflicts that meet in the first row. -/
def wedge : ℝ := ∑ x, S.m₁ x * (S.next x * S.prev x)

/-- The mass of the triangles that contain a label of the first row. -/
def cone (x : V) : ℝ := ∑ y, ∑ z, S.m₂ y * S.m₃ z * (S.c₃ x y * S.c₁ y z * S.c₂ z x)

/-- The mass of the triangles. -/
def triangles : ℝ := ∑ x, S.m₁ x * S.cone x

/-- The integral of `1` minus the degree over the first row. -/
def gap : ℝ := ∑ x, S.m₁ x * (1 - S.next x - S.prev x)

/-- The mass of the choices without conflicts. -/
def count : ℝ := ∑ x, ∑ y, ∑ z,
  S.m₁ x * S.m₂ y * S.m₃ z * ((1 - S.c₃ x y) * (1 - S.c₁ y z) * (1 - S.c₂ z x))

/-- The masses are nonnegative and the conflicts between `0` and `1`; the labels of the first row
have degree at most `1`, and its mass is at most `2`. -/
structure Good : Prop where
  m_nonneg : ∀ x, 0 ≤ S.m₁ x
  c_nonneg : ∀ y z, 0 ≤ S.c₁ y z
  c_le_one : ∀ y z, S.c₁ y z ≤ 1
  degree_le : ∀ x, S.next x + S.prev x ≤ 1
  mass_le : S.mass ≤ 2

/-- The conditions for all three rows. -/
structure Valid : Prop where
  first : S.Good
  second : S.rot.Good
  third : S.rot.rot.Good

variable {S}

theorem Valid.rot (h : S.Valid) : S.rot.Valid := ⟨h.second, h.third, h.first⟩

theorem Valid.m₂_nonneg (h : S.Valid) (y : V) : 0 ≤ S.m₂ y := h.second.m_nonneg y

theorem Valid.m₃_nonneg (h : S.Valid) (z : V) : 0 ≤ S.m₃ z := h.third.m_nonneg z

theorem Valid.c₂_nonneg (h : S.Valid) (z x : V) : 0 ≤ S.c₂ z x := h.second.c_nonneg z x

theorem Valid.c₃_nonneg (h : S.Valid) (x y : V) : 0 ≤ S.c₃ x y := h.third.c_nonneg x y

theorem Valid.c₂_le_one (h : S.Valid) (z x : V) : S.c₂ z x ≤ 1 := h.second.c_le_one z x

theorem Valid.c₃_le_one (h : S.Valid) (x y : V) : S.c₃ x y ≤ 1 := h.third.c_le_one x y

theorem Valid.next_nonneg (h : S.Valid) (x : V) : 0 ≤ S.next x :=
  sum_nonneg fun y _ ↦ mul_nonneg (h.m₂_nonneg y) (h.c₃_nonneg x y)

theorem Valid.prev_nonneg (h : S.Valid) (x : V) : 0 ≤ S.prev x :=
  sum_nonneg fun z _ ↦ mul_nonneg (h.m₃_nonneg z) (h.c₂_nonneg z x)

theorem Valid.next_le_one (h : S.Valid) (x : V) : S.next x ≤ 1 := by
  linarith [h.first.degree_le x, h.prev_nonneg x]

theorem Valid.prev_le_one (h : S.Valid) (x : V) : S.prev x ≤ 1 := by
  linarith [h.first.degree_le x, h.next_nonneg x]

theorem Valid.edge_nonneg (h : S.Valid) : 0 ≤ S.edge :=
  sum_nonneg fun x _ ↦ mul_nonneg (h.first.m_nonneg x) (h.next_nonneg x)

theorem Valid.gap_nonneg (h : S.Valid) : 0 ≤ S.gap :=
  sum_nonneg fun x _ ↦ mul_nonneg (h.first.m_nonneg x) (by linarith [h.first.degree_le x])

theorem Valid.cone_nonneg (h : S.Valid) (x : V) : 0 ≤ S.cone x :=
  sum_nonneg fun y _ ↦ sum_nonneg fun z _ ↦
    mul_nonneg (mul_nonneg (h.m₂_nonneg y) (h.m₃_nonneg z))
      (mul_nonneg (mul_nonneg (h.c₃_nonneg x y) (h.first.c_nonneg y z))
        (h.c₂_nonneg z x))

theorem Valid.triangles_nonneg (h : S.Valid) : 0 ≤ S.triangles :=
  sum_nonneg fun x _ ↦ mul_nonneg (h.first.m_nonneg x) (h.cone_nonneg x)

variable (S)

theorem sum_rot (f : V → V → V → ℝ) : ∑ y, ∑ z, ∑ x, f x y z = ∑ x, ∑ y, ∑ z, f x y z := by
  rw [sum_comm (s := univ) (t := univ) (f := fun x y ↦ ∑ z, f x y z)]
  exact sum_congr rfl fun y _ ↦ sum_comm

/-- The conflicts between the first two rows, seen from the second. -/
theorem sum_prev_rot : ∑ y, S.m₂ y * S.rot.prev y = S.edge := by
  simp only [edge, next, prev, rot, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ by ring

theorem gap_eq : S.gap = S.mass - S.edge - S.rot.rot.edge := by
  rw [← S.rot.rot.sum_prev_rot]
  change _ = _ - _ - ∑ x, S.m₁ x * S.prev x
  simp only [gap, mass, edge, ← sum_sub_distrib]
  exact sum_congr rfl fun x _ ↦ by ring

theorem triangles_eq : S.triangles = ∑ x, ∑ y, ∑ z,
    S.m₁ x * S.m₂ y * S.m₃ z * (S.c₃ x y * S.c₁ y z * S.c₂ z x) := by
  simp only [triangles, cone, mul_sum]
  exact sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ sum_congr rfl fun z _ ↦ by ring

theorem triangles_rot : S.rot.triangles = S.triangles := by
  rw [triangles_eq, triangles_eq]
  refine Eq.trans ?_ (sum_rot _)
  exact sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ sum_congr rfl fun z _ ↦ by
    simp only [rot]; ring

theorem count_rot : S.rot.count = S.count := by
  rw [count, count]
  refine Eq.trans ?_ (sum_rot _)
  exact sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ sum_congr rfl fun z _ ↦ by
    simp only [rot]; ring

private theorem wedge_eq : S.wedge = ∑ x, ∑ y, ∑ z,
    S.m₁ x * S.m₂ y * S.m₃ z * (S.c₃ x y * S.c₂ z x) := by
  refine sum_congr rfl fun x _ ↦ ?_
  rw [next, prev, sum_mul_sum, mul_sum]
  refine sum_congr rfl fun y _ ↦ ?_
  rw [mul_sum]
  exact sum_congr rfl fun z _ ↦ by ring

private theorem edge_mul_mass_eq : S.edge * S.rot.rot.mass = ∑ x, ∑ y, ∑ z,
    S.m₁ x * S.m₂ y * S.m₃ z * S.c₃ x y := by
  change (∑ x, S.m₁ x * ∑ y, S.m₂ y * S.c₃ x y) * (∑ z, S.m₃ z) = _
  rw [sum_mul]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [mul_assoc, sum_mul_sum, mul_sum]
  refine sum_congr rfl fun y _ ↦ ?_
  rw [mul_sum]
  exact sum_congr rfl fun z _ ↦ by ring

/-- **Inclusion and exclusion.** -/
theorem count_eq : S.count = S.mass * S.rot.mass * S.rot.rot.mass
    - S.edge * S.rot.rot.mass - S.rot.edge * S.mass - S.rot.rot.edge * S.rot.mass
    + S.wedge + S.rot.wedge + S.rot.rot.wedge - S.triangles := by
  have hm : S.mass * S.rot.mass * S.rot.rot.mass
      = ∑ x, ∑ y, ∑ z, S.m₁ x * S.m₂ y * S.m₃ z := by
    change (∑ x, S.m₁ x) * (∑ y, S.m₂ y) * (∑ z, S.m₃ z) = _
    rw [sum_mul_sum, sum_mul]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [sum_mul]
    exact sum_congr rfl fun y _ ↦ mul_sum _ _ _
  have e₂ : S.rot.edge * S.mass
      = ∑ x, ∑ y, ∑ z, S.m₂ y * S.m₃ z * S.m₁ x * S.c₁ y z := by
    rw [← sum_rot]; exact S.rot.edge_mul_mass_eq
  have e₃ : S.rot.rot.edge * S.rot.mass
      = ∑ x, ∑ y, ∑ z, S.m₃ z * S.m₁ x * S.m₂ y * S.c₂ z x :=
    S.rot.rot.edge_mul_mass_eq.trans
      ((sum_rot fun y z x ↦ S.m₃ z * S.m₁ x * S.m₂ y * S.c₂ z x).trans
        (sum_rot fun x y z ↦ S.m₃ z * S.m₁ x * S.m₂ y * S.c₂ z x))
  have w₂ : S.rot.wedge
      = ∑ x, ∑ y, ∑ z, S.m₂ y * S.m₃ z * S.m₁ x * (S.c₁ y z * S.c₃ x y) := by
    rw [← sum_rot]; exact S.rot.wedge_eq
  have w₃ : S.rot.rot.wedge
      = ∑ x, ∑ y, ∑ z, S.m₃ z * S.m₁ x * S.m₂ y * (S.c₂ z x * S.c₁ y z) :=
    S.rot.rot.wedge_eq.trans
      ((sum_rot fun y z x ↦ S.m₃ z * S.m₁ x * S.m₂ y * (S.c₂ z x * S.c₁ y z)).trans
        (sum_rot fun x y z ↦ S.m₃ z * S.m₁ x * S.m₂ y * (S.c₂ z x * S.c₁ y z)))
  rw [hm, S.edge_mul_mass_eq, e₂, e₃, S.wedge_eq, w₂, w₃, triangles_eq, count]
  simp only [← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ sum_congr rfl fun z _ ↦ by ring

/-- The integral of `r (1 - r)` over the first row, where `r` is the degree into the second row. -/
def varNext : ℝ := ∑ x, S.m₁ x * (S.next x * (1 - S.next x))

/-- The integral of `r (1 - r)` over the first row, where `r` is the degree into the third row. -/
def varPrev : ℝ := ∑ x, S.m₁ x * (S.prev x * (1 - S.prev x))

/-- The conflicts between the first two rows, weighted with `1` minus the degrees into this pair. -/
def blocked : ℝ :=
  ∑ x, ∑ y, S.m₁ x * S.m₂ y * (S.c₃ x y * ((1 - S.next x) * (1 - S.rot.prev y)))

/-- The other pairs from the first two rows, weighted with the degrees into this pair of rows. -/
def unblocked : ℝ :=
  ∑ x, ∑ y, S.m₁ x * S.m₂ y * ((1 - S.c₃ x y) * (S.next x * S.rot.prev y))

/-- The triangles, weighted with the degree of the first label into the second row. -/
def coneNext : ℝ := ∑ x, S.m₁ x * (S.next x * S.cone x)

/-- The triangles, weighted with the degree of the first label into the third row. -/
def conePrev : ℝ := ∑ x, S.m₁ x * (S.prev x * S.cone x)

/-- The wedges, weighted with the degree into the second row. -/
def wedgeNext : ℝ := ∑ x, S.m₁ x * (S.next x * S.prev x * S.next x)

/-- The wedges, weighted with the degree into the third row. -/
def wedgePrev : ℝ := ∑ x, S.m₁ x * (S.next x * S.prev x * S.prev x)

variable {S} (h : S.Valid)
include h

/-- The triangles at a label are among the pairs of conflicts at this label. -/
theorem Valid.triangles_le_wedge : S.triangles ≤ S.wedge := by
  rw [triangles_eq, wedge_eq]
  refine sum_le_sum fun x _ ↦ sum_le_sum fun y _ ↦ sum_le_sum fun z _ ↦
    mul_le_mul_of_nonneg_left ?_ (mul_nonneg (mul_nonneg (h.first.m_nonneg x)
      (h.m₂_nonneg y)) (h.m₃_nonneg z))
  have h1 := mul_nonneg (h.c₃_nonneg x y) (h.c₂_nonneg z x)
  nlinarith [mul_le_mul_of_nonneg_left (h.first.c_le_one y z) h1]

/-- The Cauchy–Schwarz inequality for the degrees in the first row. -/
theorem Valid.sum_degree_mul_le :
    ∑ x, S.m₁ x * ((S.next x + S.prev x) * (1 - S.next x - S.prev x))
      ≤ S.gap - S.gap ^ 2 / 2 := by
  set f : V → ℝ := fun x ↦ 1 - S.next x - S.prev x with hf
  have h1 : 0 ≤ ∑ x, S.m₁ x * (f x - S.gap / 2) ^ 2 :=
    sum_nonneg fun x _ ↦ mul_nonneg (h.first.m_nonneg x) (sq_nonneg _)
  have h2 : ∑ x, S.m₁ x * (f x - S.gap / 2) ^ 2
      = ∑ x, S.m₁ x * f x ^ 2 - S.gap * S.gap + S.gap ^ 2 / 4 * S.mass := by
    have h3 : S.gap * S.gap = ∑ x, S.gap * (S.m₁ x * f x) := by rw [← mul_sum]; rfl
    rw [h3, mass, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun x _ ↦ by ring
  have h4 : ∑ x, S.m₁ x * ((S.next x + S.prev x) * (1 - S.next x - S.prev x))
      = S.gap - ∑ x, S.m₁ x * f x ^ 2 := by
    rw [gap, ← sum_sub_distrib]
    exact sum_congr rfl fun x _ ↦ by simp only [hf]; ring
  rw [h4]
  nlinarith [mul_le_mul_of_nonneg_left h.first.mass_le (sq_nonneg S.gap)]

/-! ### Two rows and the conflicts between them -/

omit h in
/-- The quantity `p (1 - p)` for the mass `p` of the conflicts between two rows. -/
private theorem edge_mul_eq (S : Triple V) :
    S.edge * (1 - S.edge) = S.varNext + S.rot.varPrev - S.blocked - S.unblocked := by
  change _ = ∑ x, S.m₁ x * (S.next x * (1 - S.next x))
      + ∑ y, S.m₂ y * (S.rot.prev y * (1 - S.rot.prev y))
      - ∑ x, ∑ y, S.m₁ x * S.m₂ y * (S.c₃ x y * ((1 - S.next x) * (1 - S.rot.prev y)))
      - ∑ x, ∑ y, S.m₁ x * S.m₂ y * ((1 - S.c₃ x y) * (S.next x * S.rot.prev y))
  have h1 : S.edge * S.edge = ∑ x, ∑ y, S.m₁ x * S.m₂ y * (S.next x * S.rot.prev y) := by
    nth_rw 2 [← S.sum_prev_rot]
    rw [edge, sum_mul_sum]
    exact sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ by ring
  have h2 : ∀ g : V → ℝ, ∑ x, S.m₁ x * (S.next x * g x)
      = ∑ x, ∑ y, S.m₁ x * S.m₂ y * (S.c₃ x y * g x) := by
    intro g
    refine sum_congr rfl fun x _ ↦ ?_
    rw [next, sum_mul, mul_sum]
    exact sum_congr rfl fun y _ ↦ by ring
  have h3 : ∀ g : V → ℝ, ∑ y, S.m₂ y * (S.rot.prev y * g y)
      = ∑ x, ∑ y, S.m₁ x * S.m₂ y * (S.c₃ x y * g y) := by
    intro g
    rw [sum_comm]
    refine sum_congr rfl fun y _ ↦ ?_
    change S.m₂ y * ((∑ x, S.m₁ x * S.c₃ x y) * g y) = _
    rw [sum_mul, mul_sum]
    exact sum_congr rfl fun x _ ↦ by ring
  have h4 : S.edge = ∑ x, ∑ y, S.m₁ x * S.m₂ y * S.c₃ x y := by
    rw [edge]
    simpa only [mul_one] using h2 fun _ ↦ 1
  rw [h2, h3, mul_sub, mul_one, h1]
  rw [h4]
  simp only [← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ by ring

/-- **The second estimate.** -/
theorem Valid.edge_mul_le : S.edge * (1 - S.edge)
    ≤ S.wedge + S.rot.wedge + (S.gap - S.gap ^ 2 / 2) + (S.rot.gap - S.rot.gap ^ 2 / 2) := by
  have h1 : S.varNext
      ≤ S.wedge + ∑ x, S.m₁ x * ((S.next x + S.prev x) * (1 - S.next x - S.prev x)) := by
    rw [varNext, wedge, ← sum_add_distrib]
    refine sum_le_sum fun x _ ↦ ?_
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (h.first.m_nonneg x)
    nlinarith [mul_nonneg (h.prev_nonneg x)
      (show 0 ≤ 1 - S.next x - S.prev x by linarith [h.first.degree_le x])]
  have h2 : S.rot.varPrev
      ≤ S.rot.wedge
        + ∑ y, S.m₂ y * ((S.rot.next y + S.rot.prev y) * (1 - S.rot.next y - S.rot.prev y)) := by
    change ∑ y, S.m₂ y * (S.rot.prev y * (1 - S.rot.prev y))
      ≤ ∑ y, S.m₂ y * (S.rot.next y * S.rot.prev y) + _
    rw [← sum_add_distrib]
    refine sum_le_sum fun y _ ↦ ?_
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (h.m₂_nonneg y)
    nlinarith [mul_nonneg (h.rot.next_nonneg y)
      (show 0 ≤ 1 - S.rot.next y - S.rot.prev y by linarith [h.second.degree_le y])]
  have h3 : 0 ≤ S.blocked :=
    sum_nonneg fun x _ ↦ sum_nonneg fun y _ ↦
      mul_nonneg (mul_nonneg (h.first.m_nonneg x) (h.m₂_nonneg y))
        (mul_nonneg (h.c₃_nonneg x y) (mul_nonneg (sub_nonneg.mpr (h.next_le_one x))
          (sub_nonneg.mpr (h.rot.prev_le_one y))))
  have h4 : 0 ≤ S.unblocked :=
    sum_nonneg fun x _ ↦ sum_nonneg fun y _ ↦
      mul_nonneg (mul_nonneg (h.first.m_nonneg x) (h.m₂_nonneg y))
        (mul_nonneg (sub_nonneg.mpr (h.c₃_le_one x y)) (mul_nonneg (h.next_nonneg x)
          (h.rot.prev_nonneg y)))
  have h5 := h.sum_degree_mul_le
  have h6 : ∑ y, S.m₂ y * ((S.rot.next y + S.rot.prev y) * (1 - S.rot.next y - S.rot.prev y))
      ≤ S.rot.gap - S.rot.gap ^ 2 / 2 := h.rot.sum_degree_mul_le
  rw [edge_mul_eq]
  linarith

/-- A lower bound for `blocked`, seen from the first row. -/
private theorem Valid.le_blocked_left : S.triangles - S.coneNext ≤ S.blocked := by
  rw [triangles, coneNext, blocked, ← sum_sub_distrib]
  refine sum_le_sum fun x _ ↦ ?_
  have h1 : S.cone x ≤ ∑ y, S.m₂ y * (S.c₃ x y * (1 - S.rot.prev y)) := by
    rw [cone]
    refine sum_le_sum fun y _ ↦ ?_
    have h2 : ∑ z, S.m₃ z * (S.c₁ y z * S.c₂ z x) ≤ 1 - S.rot.prev y := by
      refine le_trans (sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_right (h.first.c_nonneg y z) (h.c₂_le_one z x))
        (h.m₃_nonneg z)) ?_
      have h3 : S.rot.next y + S.rot.prev y ≤ 1 := h.second.degree_le y
      have h4 : S.rot.next y = ∑ z, S.m₃ z * S.c₁ y z := rfl
      linarith
    calc ∑ z, S.m₂ y * S.m₃ z * (S.c₃ x y * S.c₁ y z * S.c₂ z x)
        = S.m₂ y * (S.c₃ x y * ∑ z, S.m₃ z * (S.c₁ y z * S.c₂ z x)) := by
          rw [mul_sum, mul_sum]
          exact sum_congr rfl fun z _ ↦ by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (h.c₃_nonneg x y))
          (h.m₂_nonneg y)
  calc S.m₁ x * S.cone x - S.m₁ x * (S.next x * S.cone x)
      = S.m₁ x * (1 - S.next x) * S.cone x := by ring
    _ ≤ S.m₁ x * (1 - S.next x) * ∑ y, S.m₂ y * (S.c₃ x y * (1 - S.rot.prev y)) :=
        mul_le_mul_of_nonneg_left h1
          (mul_nonneg (h.first.m_nonneg x) (sub_nonneg.mpr (h.next_le_one x)))
    _ = _ := by
        rw [mul_sum]
        exact sum_congr rfl fun y _ ↦ by ring

/-- A lower bound for `blocked`, seen from the second row. -/
private theorem Valid.le_blocked_right : S.triangles - S.rot.conePrev ≤ S.blocked := by
  rw [← S.triangles_rot, blocked, sum_comm]
  change ∑ y, S.m₂ y * S.rot.cone y - ∑ y, S.m₂ y * (S.rot.prev y * S.rot.cone y) ≤ _
  rw [← sum_sub_distrib]
  refine sum_le_sum fun y _ ↦ ?_
  have h1 : S.rot.cone y ≤ ∑ x, S.m₁ x * (S.c₃ x y * (1 - S.next x)) := by
    change ∑ z, ∑ x, S.m₃ z * S.m₁ x * (S.c₁ y z * S.c₂ z x * S.c₃ x y) ≤ _
    rw [sum_comm]
    refine sum_le_sum fun x _ ↦ ?_
    have h2 : ∑ z, S.m₃ z * (S.c₂ z x * S.c₁ y z) ≤ 1 - S.next x := by
      refine le_trans (sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_right (h.c₂_nonneg z x) (h.first.c_le_one y z))
        (h.m₃_nonneg z)) ?_
      have h3 := h.first.degree_le x
      have h4 : S.prev x = ∑ z, S.m₃ z * S.c₂ z x := rfl
      linarith
    calc ∑ z, S.m₃ z * S.m₁ x * (S.c₁ y z * S.c₂ z x * S.c₃ x y)
        = S.m₁ x * (S.c₃ x y * ∑ z, S.m₃ z * (S.c₂ z x * S.c₁ y z)) := by
          rw [mul_sum, mul_sum]
          exact sum_congr rfl fun z _ ↦ by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (h.c₃_nonneg x y))
          (h.first.m_nonneg x)
  calc S.m₂ y * S.rot.cone y - S.m₂ y * (S.rot.prev y * S.rot.cone y)
      = S.m₂ y * (1 - S.rot.prev y) * S.rot.cone y := by ring
    _ ≤ S.m₂ y * (1 - S.rot.prev y) * ∑ x, S.m₁ x * (S.c₃ x y * (1 - S.next x)) :=
        mul_le_mul_of_nonneg_left h1
          (mul_nonneg (h.m₂_nonneg y) (sub_nonneg.mpr (h.rot.prev_le_one y)))
    _ = _ := by
        rw [mul_sum]
        exact sum_congr rfl fun x _ ↦ by ring

/-- A lower bound for `unblocked`. -/
private theorem Valid.le_unblocked :
    S.wedge * S.edge - S.wedgeNext + (S.rot.wedge * S.edge - S.rot.wedgePrev)
        - S.wedge * S.rot.wedge ≤ S.unblocked := by
  have hmm : ∀ x y, 0 ≤ S.m₁ x * S.m₂ y := fun x y ↦
    mul_nonneg (h.first.m_nonneg x) (h.m₂_nonneg y)
  have hc : ∀ x y, 0 ≤ 1 - S.c₃ x y := fun x y ↦ sub_nonneg.mpr (h.c₃_le_one x y)
  have h1 : S.wedge * S.edge - S.wedgeNext
      ≤ ∑ x, ∑ y, S.m₁ x * S.m₂ y
        * ((1 - S.c₃ x y) * (S.next x * S.prev x * S.rot.prev y)) := by
    rw [wedge, wedgeNext, sum_mul, ← sum_sub_distrib]
    refine sum_le_sum fun x _ ↦ ?_
    have h2 : S.edge - S.next x ≤ ∑ y, S.m₂ y * ((1 - S.c₃ x y) * S.rot.prev y) := by
      rw [← S.sum_prev_rot, next, ← sum_sub_distrib]
      refine sum_le_sum fun y _ ↦ ?_
      rw [← mul_sub]
      refine mul_le_mul_of_nonneg_left ?_ (h.m₂_nonneg y)
      nlinarith [mul_le_mul_of_nonneg_left (h.rot.prev_le_one y) (h.c₃_nonneg x y)]
    calc S.m₁ x * (S.next x * S.prev x) * S.edge - S.m₁ x * (S.next x * S.prev x * S.next x)
        = S.m₁ x * (S.next x * S.prev x) * (S.edge - S.next x) := by ring
      _ ≤ S.m₁ x * (S.next x * S.prev x)
          * ∑ y, S.m₂ y * ((1 - S.c₃ x y) * S.rot.prev y) :=
          mul_le_mul_of_nonneg_left h2 (mul_nonneg (h.first.m_nonneg x)
            (mul_nonneg (h.next_nonneg x) (h.prev_nonneg x)))
      _ = _ := by
          rw [mul_sum]
          exact sum_congr rfl fun y _ ↦ by ring
  have h3 : S.rot.wedge * S.edge - S.rot.wedgePrev
      ≤ ∑ x, ∑ y, S.m₁ x * S.m₂ y
        * ((1 - S.c₃ x y) * (S.next x * (S.rot.next y * S.rot.prev y))) := by
    change (∑ y, S.m₂ y * (S.rot.next y * S.rot.prev y)) * S.edge
      - ∑ y, S.m₂ y * (S.rot.next y * S.rot.prev y * S.rot.prev y) ≤ _
    rw [sum_mul, ← sum_sub_distrib, sum_comm]
    refine sum_le_sum fun y _ ↦ ?_
    have h2 : S.edge - S.rot.prev y ≤ ∑ x, S.m₁ x * ((1 - S.c₃ x y) * S.next x) := by
      change S.edge - ∑ x, S.m₁ x * S.c₃ x y ≤ _
      rw [edge, ← sum_sub_distrib]
      refine sum_le_sum fun x _ ↦ ?_
      rw [← mul_sub]
      refine mul_le_mul_of_nonneg_left ?_ (h.first.m_nonneg x)
      nlinarith [mul_le_mul_of_nonneg_left (h.next_le_one x) (h.c₃_nonneg x y)]
    calc S.m₂ y * (S.rot.next y * S.rot.prev y) * S.edge
          - S.m₂ y * (S.rot.next y * S.rot.prev y * S.rot.prev y)
        = S.m₂ y * (S.rot.next y * S.rot.prev y) * (S.edge - S.rot.prev y) := by ring
      _ ≤ S.m₂ y * (S.rot.next y * S.rot.prev y)
          * ∑ x, S.m₁ x * ((1 - S.c₃ x y) * S.next x) :=
          mul_le_mul_of_nonneg_left h2 (mul_nonneg (h.m₂_nonneg y)
            (mul_nonneg (h.rot.next_nonneg y) (h.rot.prev_nonneg y)))
      _ = _ := by
          rw [mul_sum]
          exact sum_congr rfl fun x _ ↦ by ring
  have h4 : S.wedge * S.rot.wedge = ∑ x, ∑ y, S.m₁ x * S.m₂ y
      * (S.next x * S.prev x * (S.rot.next y * S.rot.prev y)) := by
    change (∑ x, S.m₁ x * (S.next x * S.prev x))
      * (∑ y, S.m₂ y * (S.rot.next y * S.rot.prev y)) = _
    rw [sum_mul_sum]
    exact sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ by ring
  refine le_trans (sub_le_sub_right (add_le_add h1 h3) _) ?_
  rw [h4, unblocked]
  simp only [← sum_add_distrib, ← sum_sub_distrib]
  refine sum_le_sum fun x _ ↦ sum_le_sum fun y _ ↦ ?_
  rw [← mul_add, ← mul_sub]
  refine mul_le_mul_of_nonneg_left ?_ (hmm x y)
  have h5 := mul_nonneg (h.next_nonneg x) (h.rot.prev_nonneg y)
  have h6 := mul_nonneg (mul_nonneg (hc x y) h5) (mul_nonneg
    (sub_nonneg.mpr (h.prev_le_one x)) (sub_nonneg.mpr (h.rot.next_le_one y)))
  have h7 := mul_nonneg (mul_nonneg (h.c₃_nonneg x y) h5)
    (mul_nonneg (h.prev_nonneg x) (h.rot.next_nonneg y))
  linarith

/-- The parts of the last estimates that belong to the first row. -/
private theorem Valid.row_le :
    S.varNext + S.varPrev + (S.coneNext + S.conePrev) / 2 + (S.wedgeNext + S.wedgePrev)
      ≤ 3 * S.wedge + (S.gap - S.gap ^ 2 / 2) + S.triangles / 2 := by
  have h1 : S.varNext + S.varPrev
      = 2 * S.wedge
        + ∑ x, S.m₁ x * ((S.next x + S.prev x) * (1 - S.next x - S.prev x)) := by
    rw [varNext, varPrev, wedge, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun x _ ↦ by ring
  have h2 : S.coneNext + S.conePrev ≤ S.triangles := by
    rw [coneNext, conePrev, triangles, ← sum_add_distrib]
    refine sum_le_sum fun x _ ↦ ?_
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (h.first.m_nonneg x)
    nlinarith [mul_le_mul_of_nonneg_right (h.first.degree_le x) (h.cone_nonneg x)]
  have h3 : S.wedgeNext + S.wedgePrev ≤ S.wedge := by
    rw [wedgeNext, wedgePrev, wedge, ← sum_add_distrib]
    refine sum_le_sum fun x _ ↦ ?_
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (h.first.m_nonneg x)
    nlinarith [mul_le_mul_of_nonneg_left (h.first.degree_le x)
      (mul_nonneg (h.next_nonneg x) (h.prev_nonneg x))]
  linarith [h.sum_degree_mul_le]

/-- **The third estimate.** -/
theorem Valid.sum_edge_mul_le :
    S.edge * (1 - S.edge) + S.rot.edge * (1 - S.rot.edge)
        + S.rot.rot.edge * (1 - S.rot.rot.edge)
      ≤ (3 - S.mass + S.gap) * S.wedge + (3 - S.rot.mass + S.rot.gap) * S.rot.wedge
        + (3 - S.rot.rot.mass + S.rot.rot.gap) * S.rot.rot.wedge
        + (S.wedge * S.rot.wedge + S.rot.wedge * S.rot.rot.wedge + S.rot.rot.wedge * S.wedge)
        - 3 / 2 * S.triangles
        + (S.gap - S.gap ^ 2 / 2) + (S.rot.gap - S.rot.gap ^ 2 / 2)
        + (S.rot.rot.gap - S.rot.rot.gap ^ 2 / 2) := by
  have t₂ : S.rot.triangles = S.triangles := S.triangles_rot
  have t₃ : S.rot.rot.triangles = S.triangles := S.rot.triangles_rot.trans t₂
  have r₁ := h.row_le
  have r₂ := h.rot.row_le
  have r₃ := h.rot.rot.row_le
  have l₁ := h.le_blocked_left
  have l₂ := h.rot.le_blocked_left
  have l₃ := h.rot.rot.le_blocked_left
  have m₁ := h.le_blocked_right
  have m₂ := h.rot.le_blocked_right
  have m₃ : S.rot.rot.triangles - S.conePrev ≤ S.rot.rot.blocked := h.rot.rot.le_blocked_right
  have f₁ := h.le_unblocked
  have f₂ := h.rot.le_unblocked
  have f₃ : S.rot.rot.wedge * S.rot.rot.edge - S.rot.rot.wedgeNext
      + (S.wedge * S.rot.rot.edge - S.wedgePrev) - S.rot.rot.wedge * S.wedge
        ≤ S.rot.rot.unblocked := h.rot.rot.le_unblocked
  have e₁ := S.edge_mul_eq
  have e₂ := S.rot.edge_mul_eq
  have e₃ : S.rot.rot.edge * (1 - S.rot.rot.edge)
      = S.rot.rot.varNext + S.varPrev - S.rot.rot.blocked - S.rot.rot.unblocked :=
    S.rot.rot.edge_mul_eq
  have g₁ : S.gap * S.wedge = (S.mass - S.edge - S.rot.rot.edge) * S.wedge := by rw [S.gap_eq]
  have g₂ : S.rot.gap * S.rot.wedge = (S.rot.mass - S.rot.edge - S.edge) * S.rot.wedge :=
    congrArg (· * S.rot.wedge) S.rot.gap_eq
  have g₃ : S.rot.rot.gap * S.rot.rot.wedge
      = (S.rot.rot.mass - S.rot.rot.edge - S.rot.edge) * S.rot.rot.wedge :=
    congrArg (· * S.rot.rot.wedge) S.rot.rot.gap_eq
  linarith

/-! ### The choice in one row -/

omit h [Fintype V] in
/-- The choices for the other two rows, for one label of the first row. Here `p` is the mass of all
conflicts between these rows, `n` that of the remaining ones, `r` and `t` the degrees. -/
private theorem pointwise {M M' p n r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) (hrt : r + t ≤ 1)
    (hp : p ≤ M) (hp' : p ≤ M') (h0 : n ≤ p) (h1 : n ≤ M - r) (h2 : n ≤ M' - t) :
    M * M' - p - min (M - p) 1 * min (M' - p) 1 - (M - min (M - p) 1) * t
        - (M' - min (M' - p) 1) * r ≤ (M - r) * (M' - t) - n := by
  have ha0 : 0 ≤ min (M - p) 1 := le_min (by linarith) zero_le_one
  have hb0 : 0 ≤ min (M' - p) 1 := le_min (by linarith) zero_le_one
  have ha1 := min_le_right (M - p) 1
  have hb1 := min_le_right (M' - p) 1
  have ha : r ≤ min (M - p) 1 ∨ min (M - p) 1 = M - p := by
    rcases le_total (M - p) 1 with h | h
    · exact .inr (min_eq_left h)
    · left; rw [min_eq_right h]; linarith
  have hb : t ≤ min (M' - p) 1 ∨ min (M' - p) 1 = M' - p := by
    rcases le_total (M' - p) 1 with h | h
    · exact .inr (min_eq_left h)
    · left; rw [min_eq_right h]; linarith
  generalize min (M - p) 1 = a at *
  generalize min (M' - p) 1 = b at *
  suffices h : 0 ≤ (r - a) * (t - b) + (p - n) by linarith
  rcases le_total r a with h3 | h3 <;> rcases le_total t b with h4 | h4
  · nlinarith [mul_nonneg (sub_nonneg.mpr h3) (sub_nonneg.mpr h4)]
  · rcases hb with hb | hb
    · obtain rfl : t = b := le_antisymm hb h4
      linarith [sub_self t]
    · have h5 := mul_nonneg (sub_nonneg.mpr h4) (show 0 ≤ 1 - a + r by linarith)
      linarith
  · rcases ha with ha | ha
    · obtain rfl : r = a := le_antisymm ha h3
      linarith [sub_self r]
    · have h5 := mul_nonneg (sub_nonneg.mpr h3) (show 0 ≤ 1 - b + t by linarith)
      linarith
  · nlinarith [mul_nonneg (sub_nonneg.mpr h3) (sub_nonneg.mpr h4)]

/-- **The first estimate**, before the conditions on the masses are used. -/
theorem Valid.le_count :
    S.mass * (S.rot.mass * S.rot.rot.mass - S.rot.edge
        - min (S.rot.mass - S.rot.edge) 1 * min (S.rot.rot.mass - S.rot.edge) 1)
      - (S.rot.mass - min (S.rot.mass - S.rot.edge) 1) * S.rot.rot.edge
      - (S.rot.rot.mass - min (S.rot.rot.mass - S.rot.edge) 1) * S.edge ≤ S.count := by
  have hp : S.rot.edge ≤ S.rot.mass := by
    have h1 := h.rot.gap_nonneg
    have h2 := h.edge_nonneg
    rw [gap_eq] at h1
    change 0 ≤ _ - _ - S.edge at h1
    linarith
  have hp' : S.rot.edge ≤ S.rot.rot.mass := by
    have h1 := h.rot.rot.gap_nonneg
    have h2 := h.rot.rot.edge_nonneg
    rw [gap_eq] at h1
    change 0 ≤ _ - _ - S.rot.edge at h1
    linarith
  set M := S.rot.mass with hM
  set M' := S.rot.rot.mass with hM'
  set p := S.rot.edge with hpdef
  set a := min (M - p) 1
  set b := min (M' - p) 1
  have hsum : S.mass * (M * M' - p - a * b) - (M - a) * S.rot.rot.edge - (M' - b) * S.edge
      = ∑ x, S.m₁ x * (M * M' - p - a * b - (M - a) * S.prev x - (M' - b) * S.next x) := by
    rw [← S.rot.rot.sum_prev_rot]
    change _ - (M - a) * ∑ x, S.m₁ x * S.prev x - _ = _
    rw [mass, edge, sum_mul, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun x _ ↦ by ring
  rw [hsum, count]
  refine sum_le_sum fun x _ ↦ ?_
  obtain ⟨n, hn⟩ : ∃ n, n = ∑ y, ∑ z, S.m₂ y * S.m₃ z
      * ((1 - S.c₃ x y) * (1 - S.c₂ z x) * S.c₁ y z) := ⟨_, rfl⟩
  have hm₂ := h.m₂_nonneg
  have hm₃ := h.m₃_nonneg
  have e₁ : M - S.next x = ∑ y, S.m₂ y * (1 - S.c₃ x y) := by
    rw [hM]
    change ∑ y, S.m₂ y - _ = _
    rw [next, ← sum_sub_distrib]
    exact sum_congr rfl fun y _ ↦ by ring
  have e₂ : M' - S.prev x = ∑ z, S.m₃ z * (1 - S.c₂ z x) := by
    rw [hM']
    change ∑ z, S.m₃ z - _ = _
    rw [prev, ← sum_sub_distrib]
    exact sum_congr rfl fun z _ ↦ by ring
  have h₃ : ∀ y, 0 ≤ 1 - S.c₃ x y := fun y ↦ sub_nonneg.mpr (h.c₃_le_one x y)
  have h₂ : ∀ z, 0 ≤ 1 - S.c₂ z x := fun z ↦ sub_nonneg.mpr (h.c₂_le_one z x)
  have h₃' : ∀ y, 1 - S.c₃ x y ≤ 1 := fun y ↦ by linarith [h.c₃_nonneg x y]
  have h₂' : ∀ z, 1 - S.c₂ z x ≤ 1 := fun z ↦ by linarith [h.c₂_nonneg z x]
  have h₁ : ∀ y z, 0 ≤ S.c₁ y z := h.first.c_nonneg
  have n₀ : n ≤ p := by
    rw [hn, hpdef]
    change _ ≤ ∑ y, S.m₂ y * ∑ z, S.m₃ z * S.c₁ y z
    refine sum_le_sum fun y _ ↦ ?_
    rw [mul_sum]
    refine sum_le_sum fun z _ ↦ ?_
    exact (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (h₁ y z) ((mul_le_of_le_one_left (h₂ z) (h₃' y)).trans (h₂' z)))
      (mul_nonneg (hm₂ y) (hm₃ z))).trans_eq (by ring)
  have n₁ : n ≤ M - S.next x := by
    rw [e₁, hn]
    refine sum_le_sum fun y _ ↦ ?_
    calc ∑ z, S.m₂ y * S.m₃ z * ((1 - S.c₃ x y) * (1 - S.c₂ z x) * S.c₁ y z)
        ≤ ∑ z, S.m₂ y * (1 - S.c₃ x y) * (S.m₃ z * S.c₁ y z) := by
          refine sum_le_sum fun z _ ↦ ?_
          have h5 := mul_nonneg (mul_nonneg (hm₂ y) (h₃ y)) (mul_nonneg (hm₃ z) (h₁ y z))
          nlinarith [mul_le_mul_of_nonneg_left (h₂' z) h5]
      _ = S.m₂ y * (1 - S.c₃ x y) * S.rot.next y := by rw [← mul_sum]; rfl
      _ ≤ _ := mul_le_of_le_one_right (mul_nonneg (hm₂ y) (h₃ y)) (h.rot.next_le_one y)
  have n₂ : n ≤ M' - S.prev x := by
    rw [e₂, hn, sum_comm]
    refine sum_le_sum fun z _ ↦ ?_
    calc ∑ y, S.m₂ y * S.m₃ z * ((1 - S.c₃ x y) * (1 - S.c₂ z x) * S.c₁ y z)
        ≤ ∑ y, S.m₃ z * (1 - S.c₂ z x) * (S.m₂ y * S.c₁ y z) := by
          refine sum_le_sum fun y _ ↦ ?_
          have h5 := mul_nonneg (mul_nonneg (hm₃ z) (h₂ z)) (mul_nonneg (hm₂ y) (h₁ y z))
          nlinarith [mul_le_mul_of_nonneg_left (h₃' y) h5]
      _ = S.m₃ z * (1 - S.c₂ z x) * S.rot.rot.prev z := by rw [← mul_sum]; rfl
      _ ≤ _ := mul_le_of_le_one_right (mul_nonneg (hm₃ z) (h₂ z)) (h.rot.rot.prev_le_one z)
  have key := pointwise (h.next_nonneg x) (h.prev_nonneg x) (h.first.degree_le x) hp hp' n₀ n₁ n₂
  calc _ ≤ S.m₁ x * ((M - S.next x) * (M' - S.prev x) - n) :=
        mul_le_mul_of_nonneg_left key (h.first.m_nonneg x)
    _ = _ := by
        rw [e₁, e₂, hn, sum_mul_sum, ← sum_sub_distrib, mul_sum]
        refine sum_congr rfl fun y _ ↦ ?_
        rw [← sum_sub_distrib, mul_sum]
        exact sum_congr rfl fun z _ ↦ by ring

end Triple

end OneFreeRow
