module

public import FreeSets.Identity
public import FreeSets.Mass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The terms of the identity as weighted sums

`deg a` is the mass of the labels in conflict with `a`, and `part a c` is its part in the row of
`c`. For a conflict `a b`, `gap a b` is the slack of the union condition, and `lone a b` is the mass
of the labels in conflict with `b` that are not in the row of `a` and not in conflict with `a`.
-/

@[expose] public section

open Finset

namespace FreeSets.System

variable {I L : Type*} [Fintype L] [DecidableEq I] (S : System I L)

/-- The conflict mass of `a`. -/
noncomputable def deg (a : L) : ℝ := S.int (S.con a)

/-- The conflict mass of `a` in the row of `c`. -/
noncomputable def part (a c : L) : ℝ := S.avg (S.con a) c

/-- The sum of the squares of the conflict masses of `a` in the rows. -/
noncomputable def squares (a : L) : ℝ := S.int fun c ↦ S.part a c ^ 2

/-- The mass of the common neighbours. -/
noncomputable def common (a b : L) : ℝ := S.int fun c ↦ S.con a c * S.con b c

/-- The slack of the union condition. -/
noncomputable def gap (a b : L) : ℝ :=
  S.int fun c ↦ S.same a c - S.con a c - S.con b c + S.con a c * S.con b c

/-- The mass of the neighbours of `b` outside the row of `a` that are not neighbours of `a`. -/
noncomputable def lone (a b : L) : ℝ := S.int fun c ↦ S.con b c * (1 - S.same a c - S.con a c)

/-- The sum over all conflicts, in both orders. -/
noncomputable def edges (F : L → L → ℝ) : ℝ := S.int fun a ↦ S.int fun b ↦ S.con a b * F a b

variable {S}

lemma int_con_mul_same (a c : L) : S.int (fun d ↦ S.con a d * S.same c d) = S.part a c := rfl

lemma sq_squares (a : L) : S.int (fun c ↦ S.con a c * S.part a c) = S.squares a := by
  unfold part squares
  rw [int_mul_avg]
  exact int_congr fun c ↦ (sq _).symm

lemma gap_eq (a b : L) : S.gap a b = 1 - S.deg a - S.deg b + S.common a b := by
  unfold gap deg common
  rw [int_add, int_sub, int_sub, int_same]

lemma lone_eq (a b : L) : S.lone a b = S.deg b - S.part b a - S.common a b := by
  have h (c : L) : S.con b c * (1 - S.same a c - S.con a c) =
      S.con b c - S.con b c * S.same a c - S.con a c * S.con b c := by ring
  unfold lone
  rw [int_congr h, int_sub, int_sub]
  rfl

/-- **The union condition for one conflict.** -/
lemma deg_add (a b : L) : S.deg a + S.part b a + S.lone a b + S.gap a b = 1 := by
  rw [gap_eq, lone_eq]
  ring

lemma sum4_eq (G : Pattern → ℤ) : S.sum4 G = S.int fun a ↦ S.int fun b ↦ S.int fun c ↦
    S.int fun d ↦ (G (S.pattern a b c d) : ℝ) := by
  simp only [sum4, int, mul_sum]
  exact sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ sum_congr rfl fun c _ ↦
    sum_congr rfl fun d _ ↦ by ring

lemma edges_add (F G : L → L → ℝ) :
    S.edges (fun a b ↦ F a b + G a b) = S.edges F + S.edges G := by
  simp only [edges, mul_add, int_add]

lemma edges_mul (k : ℝ) (F : L → L → ℝ) : S.edges (fun a b ↦ k * F a b) = k * S.edges F := by
  simp only [edges, mul_left_comm _ k, int_mul]

lemma edges_mono {F G : L → L → ℝ} (h : ∀ a b, S.con a b = 1 → F a b ≤ G a b) :
    S.edges F ≤ S.edges G := by
  refine int_mono fun a ↦ int_mono fun b ↦ ?_
  rcases S.con_eq a b with h1 | h1
  · simp [h1]
  · simpa [h1] using h a b h1

lemma edges_left (f : L → ℝ) : S.edges (fun a _ ↦ f a) = S.int fun a ↦ S.deg a * f a := by
  simp only [edges, int_mul_right, deg]

lemma edges_right (f : L → ℝ) : S.edges (fun _ b ↦ f b) = S.int fun a ↦ S.deg a * f a := by
  rw [← edges_left, edges, int_comm]
  simp only [edges, S.con_comm]

variable [Fintype I]

local notation "n" => (Fintype.card I : ℝ)

/-- The sum over the last label. -/
lemma int_last (a b c : L) (A B C D E F : ℝ) :
    S.int (fun d ↦ A + B * S.same a d + C * S.same b d + D * S.same c d + E * S.con a d +
      F * (S.con a d * S.same b d)) = n * A + B + C + D + E * S.deg a + F * S.part a b := by
  simp only [int_add, int_mul, int_const, int_same, mul_one]
  rfl

theorem sum4_counts : S.sum4 Pattern.counts = n * (n - 1) * (n - 2) * (n - 3) -
    (6 * n ^ 2 - 22 * n + 21) * S.int S.deg := by
  rw [sum4_eq]
  have h1 (a b c : L) : S.int (fun d ↦ (Pattern.counts (S.pattern a b c d) : ℝ)) =
      (n * (1 - 6 * S.same a b - 6 * S.con a b) + 3 * S.same a b + 6 * S.con a b) +
      (n * (8 * S.same a b + 16 * S.con a b) - 6 * S.same a b - 21 * S.con a b) * S.same a c := by
    refine (int_congr fun d ↦ ?_).trans ((int_last a b c
      (1 - 6 * S.same a b - 6 * S.con a b + (8 * S.same a b + 16 * S.con a b) * S.same a c)
      (-6 * (S.same a b * S.same a c) - 9 * (S.con a b * S.same a c))
      (-12 * (S.con a b * S.same a c)) (3 * S.same a b + 6 * S.con a b) 0 0).trans ?_)
    · simp only [Pattern.counts, pattern, same, con]
      push_cast
      ring
    · ring
  have h2 (a b : L) : S.int (fun c ↦
      (n * (1 - 6 * S.same a b - 6 * S.con a b) + 3 * S.same a b + 6 * S.con a b) +
      (n * (8 * S.same a b + 16 * S.con a b) - 6 * S.same a b - 21 * S.con a b) * S.same a c) =
      n ^ 2 + (-6 * n ^ 2 + 11 * n - 6) * S.same a b + (-6 * n ^ 2 + 22 * n - 21) * S.con a b := by
    rw [int_add, int_const, int_mul, int_same]
    ring
  simp only [h1, h2, int_add, int_mul, int_const, int_same]
  change _ + (-6 * n ^ 2 + 22 * n - 21) * S.int S.deg = _
  ring

theorem sum4_stars : S.sum4 Pattern.stars = (16 * n - 30) * S.int (fun a ↦ S.deg a ^ 2) -
    15 * S.int (fun a ↦ S.deg a ^ 3) + 15 * S.int fun a ↦ S.deg a * S.squares a := by
  rw [sum4_eq]
  have h1 (a b c : L) : S.int (fun d ↦ (Pattern.stars (S.pattern a b c d) : ℝ)) =
      S.con a b * ((16 * n - 30 - 15 * S.deg a) * S.con a c +
        15 * (S.con a c * S.part a c)) := by
    refine (int_congr fun d ↦ ?_).trans ((int_last a c b (16 * (S.con a b * S.con a c))
      (-15 * (S.con a b * S.con a c)) 0 (-15 * (S.con a b * S.con a c))
      (-15 * (S.con a b * S.con a c)) (15 * (S.con a b * S.con a c))).trans ?_)
    · simp only [Pattern.stars, pattern, same, con]
      push_cast
      ring
    · ring
  have h2 (a : L) : S.int (fun b ↦ S.int fun c ↦
      S.con a b * ((16 * n - 30 - 15 * S.deg a) * S.con a c + 15 * (S.con a c * S.part a c))) =
      (16 * n - 30) * S.deg a ^ 2 + -15 * S.deg a ^ 3 + 15 * (S.deg a * S.squares a) := by
    simp only [int_mul, int_mul_right, int_add, sq_squares]
    change S.deg a * (_ * S.deg a + _) = _
    ring
  simp only [h1, h2]
  rw [int_add, int_add, int_mul, int_mul, int_mul]
  ring

/-- The conflict mass of the row of `a`. -/
noncomputable def rowDeg (S : System I L) (a : L) : ℝ := S.avg S.deg a

/-- The mass of the conflicts between the row of `a` and the label `b`. -/
noncomputable def toRow (S : System I L) (a b : L) : ℝ := S.avg (fun c ↦ S.con c b) a

omit [Fintype I] in
lemma avg_toRow (a b : L) : S.avg (S.toRow a) b = S.int fun c ↦ S.same a c * S.part c b := by
  simp only [avg, toRow, part, ← int_mul_right, ← int_mul]
  rw [int_comm]
  exact int_congr fun c ↦ int_congr fun d ↦ by ring

omit [Fintype I] in
theorem sum4_pairs : S.sum4 Pattern.pairs = 3 * S.int S.deg ^ 2 -
    12 * S.int (fun a ↦ S.deg a * S.rowDeg a) + 6 * S.edges (fun a b ↦ S.avg (S.toRow a) b) +
    3 * S.edges fun a b ↦ S.int fun c ↦ S.con a c * S.part b c := by
  rw [sum4_eq]
  have h1 (a b c : L) : S.int (fun d ↦ (Pattern.pairs (S.pattern a b c d) : ℝ)) =
      S.con a b * (3 * S.deg c + -12 * (S.deg c * S.same a c) +
        6 * (S.same a c * S.part c b) + 3 * (S.con a c * S.part b c)) := by
    have h (d : L) : (Pattern.pairs (S.pattern a b c d) : ℝ) =
        S.con a b * (3 - 12 * S.same a c) * S.con c d +
        6 * S.con a b * S.same a c * (S.con c d * S.same b d) +
        3 * S.con a b * S.con a c * (S.con b d * S.same c d) := by
      simp only [Pattern.pairs, pattern, same, con]
      push_cast
      ring
    rw [int_congr h, int_add, int_add, int_mul, int_mul, int_mul, int_con_mul_same,
      int_con_mul_same]
    change _ * S.deg c + _ + _ = _
    ring
  simp only [h1, int_mul, int_add, ← avg_toRow]
  have h2 (a : L) : S.int (fun c ↦ S.deg c * S.same a c) = S.rowDeg a := rfl
  simp only [h2]
  have h3 := S.edges_add (fun a b ↦ 3 * S.int S.deg + -12 * S.rowDeg a + 6 * S.avg (S.toRow a) b)
    fun a b ↦ 3 * S.int fun c ↦ S.con a c * S.part b c
  refine h3.trans ?_
  rw [edges_add, edges_add, edges_mul, edges_mul, edges_mul, edges_mul,
    edges_left fun _ ↦ S.int S.deg, edges_left S.rowDeg, int_mul_right]
  ring

theorem sum4_slack : S.sum4 Pattern.slack =
    S.edges fun a b ↦ S.gap a b * (8 * n - 15 - 9 * S.deg a + 9 * S.part a b) := by
  rw [sum4_eq]
  refine int_congr fun a ↦ int_congr fun b ↦ ?_
  have h1 (c : L) : S.int (fun d ↦ (Pattern.slack (S.pattern a b c d) : ℝ)) =
      (S.same a c - S.con a c - S.con b c + S.con a c * S.con b c) *
        (S.con a b * (8 * n - 15 - 9 * S.deg a + 9 * S.part a b)) := by
    let k := S.con a b * (S.same a c - S.con a c - S.con b c + S.con a c * S.con b c)
    refine (int_congr fun d ↦ ?_).trans ((int_last a b c (8 * k) (-15 * k) 0 0 (-9 * k)
      (9 * k)).trans ?_)
    · simp only [Pattern.slack, pattern, same, con, k]
      push_cast
      ring
    · simp only [k]
      ring
  rw [int_congr h1, int_mul_right]
  change S.gap a b * _ = _
  ring

theorem sum4_open3 : S.sum4 Pattern.open3 =
    S.edges fun a b ↦ S.lone a b * (9 * n - 18 - 15 * S.deg a) := by
  rw [sum4_eq]
  refine int_congr fun a ↦ int_congr fun b ↦ ?_
  have h1 (c : L) : S.int (fun d ↦ (Pattern.open3 (S.pattern a b c d) : ℝ)) =
      S.con b c * (1 - S.same a c - S.con a c) *
        (S.con a b * (9 * n - 18 - 15 * S.deg a)) := by
    let k := S.con a b * (S.con b c * (1 - S.same a c - S.con a c))
    refine (int_congr fun d ↦ ?_).trans ((int_last a b c (9 * k) (-18 * k) 0 0 (-15 * k)
      0).trans ?_)
    · simp only [Pattern.open3, pattern, same, con, k]
      push_cast
      ring
    · simp only [k]
      ring
  rw [int_congr h1, int_mul_right]
  change S.lone a b * _ = _
  ring

end FreeSets.System
