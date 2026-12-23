module

public import FreeSets.Terms
public import FreeSets.Numeric
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The bound for four rows

The union condition says that the labels in conflict with one of the two labels of a conflict have
total mass at most `1`. For `n ≥ 5` rows, `target_le` bounds the weighted number of choices of four
labels from different rows without conflict.
-/

@[expose] public section

open Finset

namespace FreeSets.System

variable {I L : Type*} [Fintype L] [DecidableEq I] {S : System I L}

/-- **The union condition.** -/
def Union (S : System I L) : Prop := ∀ a b, S.con a b = 1 → 0 ≤ S.gap a b

lemma part_nonneg (a c : L) : 0 ≤ S.part a c := avg_nonneg (S.con_nonneg a) c

lemma deg_nonneg (a : L) : 0 ≤ S.deg a := int_nonneg (S.con_nonneg a)

lemma lone_term_nonneg (a b c : L) : 0 ≤ S.con b c * (1 - S.same a c - S.con a c) := by
  refine mul_nonneg (S.con_nonneg b c) ?_
  have := S.con_mul_same a c
  rcases S.same_eq a c with h | h <;> rcases S.con_eq a c with h' | h' <;> simp_all

lemma lone_nonneg (a b : L) : 0 ≤ S.lone a b := int_nonneg (S.lone_term_nonneg a b)

lemma deg_le_one (hS : S.Union) (a : L) : S.deg a ≤ 1 := by
  by_cases h : ∃ b, S.con a b = 1
  · obtain ⟨b, h⟩ := h
    linarith [S.deg_add a b, hS a b h, S.lone_nonneg a b, S.part_nonneg b a]
  · push Not at h
    have : S.deg a = 0 := by
      simp [deg, int, fun b ↦ (S.con_eq a b).resolve_right (h b)]
    linarith

/-- The total slack of the union condition. -/
noncomputable def gaps (S : System I L) : ℝ := S.edges S.gap

/-- The total mass of the open triples. -/
noncomputable def lones (S : System I L) : ℝ := S.edges S.lone

lemma edges_nonneg {F : L → L → ℝ} (h : ∀ a b, S.con a b = 1 → 0 ≤ F a b) : 0 ≤ S.edges F := by
  have h1 := S.edges_mono (F := fun _ _ ↦ 0) h
  simpa [edges, int] using h1

lemma gaps_nonneg (hS : S.Union) : 0 ≤ S.gaps := edges_nonneg hS

lemma lones_nonneg : 0 ≤ S.lones := edges_nonneg fun a b _ ↦ S.lone_nonneg a b

/-- The union condition for all conflicts together. -/
lemma int_deg_eq : S.int S.deg =
    S.int (fun a ↦ S.deg a ^ 2) + S.int S.squares + S.gaps + S.lones := by
  have h1 := S.edges_add (fun a b ↦ S.deg a + S.part b a + S.lone a b) S.gap
  simp only [deg_add] at h1
  have h2 := S.edges_add (fun a b ↦ S.deg a + S.part b a) S.lone
  have h3 := S.edges_add (fun a _ ↦ S.deg a) fun a b ↦ S.part b a
  have h4 : S.edges (fun a b ↦ S.part b a) = S.int S.squares := by
    rw [edges, int_comm]
    refine int_congr fun b ↦ ?_
    rw [← sq_squares]
    exact int_congr fun a ↦ by rw [con_comm]
  have h5 := S.edges_left fun _ ↦ 1
  have h6 := S.edges_left S.deg
  simp only [mul_one] at h5
  have h7 : S.int (fun a ↦ S.deg a * S.deg a) = S.int fun a ↦ S.deg a ^ 2 :=
    int_congr fun a ↦ (sq _).symm
  change S.int S.deg = _ + S.edges S.gap + S.edges S.lone
  linarith

variable [Fintype I]

local notation "n" => (Fintype.card I : ℝ)

/-- How unevenly the conflicts of `a` are spread over the other rows. -/
noncomputable def spread (S : System I L) (a : L) : ℝ := S.squares a - S.deg a ^ 2 / (n - 1)

lemma spread_nonneg (hn : 1 < Fintype.card I) (a : L) : 0 ≤ S.spread a :=
  sub_nonneg.mpr (sq_int_le (S.con_mul_same a) hn)

/-- The variance of the conflict masses. -/
noncomputable def variance (S : System I L) : ℝ :=
  S.int fun a ↦ (S.deg a - S.int S.deg / n) ^ 2

lemma variance_nonneg : 0 ≤ S.variance := int_nonneg fun _ ↦ sq_nonneg _

lemma variance_eq (hn : 0 < Fintype.card I) :
    S.variance = S.int (fun a ↦ S.deg a ^ 2) - S.int S.deg ^ 2 / n := by
  have hn : n ≠ 0 := by exact_mod_cast hn.ne'
  have h (a : L) : (S.deg a - S.int S.deg / n) ^ 2 =
      S.deg a ^ 2 + -2 * (S.int S.deg / n) * S.deg a + (S.int S.deg / n) ^ 2 := by ring
  rw [variance, int_congr h, int_add, int_add, int_mul, int_const]
  field_simp
  ring

/-- The third moment. -/
lemma int_deg_cube_le (hS : S.Union) (hn : 0 < Fintype.card I) :
    S.int (fun a ↦ S.deg a ^ 3) ≤
      S.int S.deg ^ 3 / n ^ 2 + (1 + 2 * S.int S.deg / n) * S.variance := by
  have hn : n ≠ 0 := by exact_mod_cast hn.ne'
  set d := S.int S.deg / n with hd
  have h (a : L) : S.deg a ^ 3 ≤
      3 * d ^ 2 * S.deg a + (1 + 2 * d) * (S.deg a - d) ^ 2 + -2 * d ^ 3 := by
    have := mul_nonneg (sub_nonneg.mpr (S.deg_le_one hS a)) (sq_nonneg (S.deg a - d))
    linear_combination this
  refine (int_mono h).trans (le_of_eq ?_)
  rw [int_add, int_add, int_mul, int_mul, int_const]
  change _ + _ * S.variance + _ = _
  rw [hd]
  field_simp
  ring

/-- The mass of the pairs of conflicts between the same two rows. -/
lemma le_edges_avg (hn : 1 < Fintype.card I) :
    S.int (fun a ↦ S.rowDeg a ^ 2) / (n - 1) ≤ S.edges fun a b ↦ S.avg (S.toRow a) b := by
  have h1 : S.edges (fun a b ↦ S.avg (S.toRow a) b) =
      S.int fun a ↦ S.int fun b ↦ S.avg (S.toRow a) b ^ 2 := by
    have h (b : L) : S.int (fun a ↦ S.con a b * S.avg (S.toRow a) b) =
        S.int fun a ↦ S.toRow a b * S.avg (S.toRow a) b := by
      have e (a : L) : S.avg (S.toRow a) b = S.avg (fun c ↦ S.part c b) a := by
        rw [avg_toRow]
        exact int_congr fun c ↦ mul_comm _ _
      simp only [e]
      exact int_mul_avg _ _
    rw [edges, int_comm, int_congr h, int_comm]
    refine int_congr fun a ↦ ?_
    rw [int_mul_avg]
    exact int_congr fun b ↦ (sq _).symm
  have h2 (a : L) : S.int (S.toRow a) = S.rowDeg a := by
    unfold toRow rowDeg avg deg
    rw [int_comm]
    exact int_congr fun c ↦ int_mul_right _
  have h3 (a x : L) : S.toRow a x * S.same a x = 0 := by
    unfold toRow avg
    rw [← int_mul_right]
    refine (int_congr fun c ↦ ?_).trans ((int_mul (f := fun _ ↦ 0) 0).trans (zero_mul _))
    rcases S.same_eq a c with h | h
    · simp [h]
    · rcases S.same_eq a x with h' | h'
      · simp [h']
      · have h'' : S.same c x = 1 := by
          simp [same, s, ← row_eq h, row_eq h']
        have := S.con_mul_same c x
        rw [h'', mul_one] at this
        simp [this]
  rw [h1, div_eq_mul_inv, ← int_mul_right]
  refine int_mono fun a ↦ ?_
  rw [← div_eq_mul_inv, ← h2]
  exact sq_int_le (h3 a) hn

/-- Conflicts at both ends of a conflict. -/
lemma le_ends (hn : 0 < Fintype.card I) {a b : L} (h : S.con a b = 1) :
    2 / n * (S.deg a + S.deg b - 1 + S.gap a b) - (n - 2) / n ^ 2 ≤
      S.int fun c ↦ S.con a c * S.part b c := by
  have hn : n ≠ 0 := by exact_mod_cast hn.ne'
  let k (c : L) : ℝ := S.avg (fun d ↦ S.con a d * S.con b d) c
  have ka (c : L) : k c ≤ S.part a c := avg_mono (fun d ↦ by
    rcases S.con_eq b d with h | h <;> simp [h, S.con_nonneg]) c
  have kb (c : L) : k c ≤ S.part b c := avg_mono (fun d ↦ by
    rcases S.con_eq a d with h | h <;> simp [h, S.con_nonneg]) c
  have k0 (c : L) : 0 ≤ k c :=
    avg_nonneg (fun d ↦ mul_nonneg (S.con_nonneg a d) (S.con_nonneg b d)) c
  have sa (c : L) : k c * S.same a c = 0 := avg_mul_same (fun x ↦ by
    rw [mul_right_comm, con_mul_same, zero_mul]) c
  have sb (c : L) : k c * S.same b c = 0 := avg_mul_same (fun x ↦ by
    rw [mul_assoc, con_mul_same, mul_zero]) c
  have hk : S.int k = S.deg a + S.deg b - 1 + S.gap a b := by
    rw [gap_eq]
    change S.int (S.avg _) = _
    rw [int_avg]
    change S.common a b = _
    ring
  have hab : S.same a b = 0 := by
    have := S.con_mul_same a b
    rwa [h, one_mul] at this
  have h1 : 0 ≤ S.int fun c ↦ (1 - S.same a c - S.same b c) * (k c - 1 / n) ^ 2 := by
    refine int_nonneg fun c ↦ mul_nonneg ?_ (sq_nonneg _)
    rcases S.same_eq a c with h1 | h1 <;> rcases S.same_eq b c with h2 | h2
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
    · exfalso
      have : S.same a b = 1 := by simp [same, s, row_eq h1, row_eq h2]
      linarith
  have h2 (c : L) : (1 - S.same a c - S.same b c) * (k c - 1 / n) ^ 2 =
      k c ^ 2 + (-2 / n) * k c + (1 / n ^ 2 + (-1 / n ^ 2) * S.same a c +
        (-1 / n ^ 2) * S.same b c) := by
    linear_combination (2 / n - k c) * (sa c + sb c)
  rw [int_congr h2, int_add, int_add, int_mul, hk, int_add, int_add, int_const, int_mul, int_mul,
    int_same, int_same] at h1
  have h3 : S.int (fun c ↦ k c ^ 2) ≤ S.int fun c ↦ S.con a c * S.part b c := by
    rw [show S.int (fun c ↦ S.con a c * S.part b c) = S.int fun c ↦ S.part a c * S.part b c from
      int_mul_avg _ _]
    refine int_mono fun c ↦ ?_
    rw [sq]
    exact mul_le_mul (ka c) (kb c) (k0 c) (S.part_nonneg a c)
  have h4 : n * (1 / n ^ 2) + -1 / n ^ 2 * 1 + -1 / n ^ 2 * 1 = (n - 2) / n ^ 2 := by
    field_simp
    ring
  have h5 : -2 / n * (S.deg a + S.deg b - 1 + S.gap a b) =
      -(2 / n * (S.deg a + S.deg b - 1 + S.gap a b)) := by ring
  linarith

/-- The bound with all terms that are needed for equality. -/
theorem main_le (hS : S.Union) (hn : 5 ≤ Fintype.card I) :
    main n (S.int S.deg) + factor n (S.int S.deg) * S.variance +
      15 * S.int (fun a ↦ S.deg a * S.spread a) + (8 * n - 24) * S.gaps + (9 * n - 33) * S.lones ≤
      S.sum4 Pattern.free4 := by
  have hn' : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have n0 : 0 < n := by linarith
  have n1 : 0 < n - 1 := by linarith
  have h1 : (8 * n - 24) * S.gaps ≤ S.sum4 Pattern.slack := by
    rw [sum4_slack, gaps, ← edges_mul]
    refine edges_mono fun a b h ↦ ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith [S.deg_le_one hS a, S.part_nonneg a b]) (hS a b h)
  have h2 : (9 * n - 33) * S.lones ≤ S.sum4 Pattern.open3 := by
    rw [sum4_open3, lones, ← edges_mul]
    refine edges_mono fun a b h ↦ ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith [S.deg_le_one hS a]) (S.lone_nonneg a b)
  have h3 := le_edges_avg (S := S) (by omega)
  have h4 : 2 / n * (2 * S.int (fun a ↦ S.deg a ^ 2) - S.int S.deg) -
      (n - 2) / n ^ 2 * S.int S.deg ≤
      S.edges fun a b ↦ S.int fun c ↦ S.con a c * S.part b c := by
    have h := S.edges_mono (fun a b h ↦ le_ends (S := S) (by omega) h)
    have e (a b : L) : 2 / n * (S.deg a + S.deg b - 1 + S.gap a b) - (n - 2) / n ^ 2 =
        2 / n * S.deg a + 2 / n * S.deg b + 2 / n * S.gap a b +
          (-(2 / n) - (n - 2) / n ^ 2) * 1 := by
      ring
    simp only [e, edges_add, edges_mul] at h
    rw [edges_left, edges_right, edges_left fun _ ↦ 1] at h
    simp only [mul_one, ← sq] at h
    have := mul_nonneg (div_nonneg zero_le_two n0.le) (S.gaps_nonneg hS)
    change _ + 2 / n * S.gaps + _ ≤ _ at h
    linarith
  have h5 := S.int_deg_cube_le hS (by omega)
  have h6 : S.int (fun a ↦ S.deg a * S.rowDeg a) = S.int fun a ↦ S.rowDeg a ^ 2 := by
    refine (int_mul_avg S.deg S.deg).trans (int_congr fun a ↦ (sq _).symm)
  have h7 : S.int (fun a ↦ S.rowDeg a ^ 2) ≤ S.int fun a ↦ S.deg a ^ 2 := by
    have h : 0 ≤ S.int fun a ↦ (S.deg a - S.rowDeg a) ^ 2 := int_nonneg fun _ ↦ sq_nonneg _
    have e (a : L) : (S.deg a - S.rowDeg a) ^ 2 =
        S.deg a ^ 2 + -2 * (S.deg a * S.rowDeg a) + S.rowDeg a ^ 2 := by ring
    rw [int_congr e, int_add, int_add, int_mul, h6] at h
    linarith
  have h8 : S.int (fun a ↦ S.deg a * S.squares a) =
      1 / (n - 1) * S.int (fun a ↦ S.deg a ^ 3) + S.int fun a ↦ S.deg a * S.spread a := by
    rw [← int_mul, ← int_add]
    refine int_congr fun a ↦ ?_
    unfold spread
    ring
  have hV := S.variance_eq (by omega)
  have hR := S.sum4_rest_nonneg
  rw [sum4_free4, sum4_counts, sum4_stars, sum4_pairs, h6, h8]
  set t := S.int S.deg
  set I2 := S.int fun a ↦ S.deg a ^ 2
  set I3 := S.int fun a ↦ S.deg a ^ 3
  set S2 := S.int fun a ↦ S.rowDeg a ^ 2
  have g : 0 ≤ 15 * (n - 2) / (n - 1) := div_nonneg (by linarith) n1.le
  have h5 := mul_nonneg g (sub_nonneg.mpr h5)
  have h7 : 0 ≤ (12 - 6 / (n - 1)) * (I2 - S2) := by
    refine mul_nonneg ?_ (sub_nonneg.mpr h7)
    have : 6 / (n - 1) ≤ 12 := (div_le_iff₀ n1).mpr (by linarith)
    linarith
  have key : n * (n - 1) * (n - 2) * (n - 3) - (6 * n ^ 2 - 22 * n + 21) * t +
      ((16 * n - 30) * I2 - 15 * I3 + 15 * (1 / (n - 1) * I3)) +
      (3 * t ^ 2 - 12 * S2 + 6 * (S2 / (n - 1)) +
        3 * (2 / n * (2 * I2 - t) - (n - 2) / n ^ 2 * t)) =
      main n t + factor n t * S.variance + (12 - 6 / (n - 1)) * (I2 - S2) +
        15 * (n - 2) / (n - 1) *
          (t ^ 3 / n ^ 2 + (1 + 2 * t / n) * S.variance - I3) := by
    rw [hV]
    unfold main factor
    field_simp
    ring
  linarith

end FreeSets.System
