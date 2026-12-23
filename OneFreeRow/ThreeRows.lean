module

public import OneFreeRow.Triple
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import OneFreeRow.Scalar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Three rows after deletions

If the three masses have sum at least `5`, then the mass of the choices without conflicts is at
least `2 ^ (M - 3 - e)`. Here `M` is the sum of the masses and `e` the mass of the conflicts. First
let the sum be `5`. For a larger sum, one row is made smaller, or the conflicts have so little mass
that the simplest bound is enough.
-/

@[expose] public section

namespace OneFreeRow.Triple

open Finset

variable {V : Type*} [Fintype V]

/-- The sum of the masses. -/
def size (S : Triple V) : ℝ := S.mass + S.rot.mass + S.rot.rot.mass

/-- The mass of the conflicts. -/
def conflicts (S : Triple V) : ℝ := S.edge + S.rot.edge + S.rot.rot.edge

theorem size_rot (S : Triple V) : S.rot.size = S.size := by
  change S.rot.mass + S.rot.rot.mass + S.mass = _
  rw [size]; ring

theorem conflicts_rot (S : Triple V) : S.rot.conflicts = S.conflicts := by
  change S.rot.edge + S.rot.rot.edge + S.edge = _
  rw [conflicts]; ring

variable {S : Triple V}

theorem Valid.wedge_nonneg (h : S.Valid) : 0 ≤ S.wedge :=
  h.triangles_nonneg.trans h.triangles_le_wedge

/-- The bound for masses with sum `5`. -/
private theorem Valid.two_rpow_le_count_of_eq (h : S.Valid) (hsize : S.size = 5) :
    (2 : ℝ) ^ (S.size - 3 - S.conflicts) ≤ S.count := by
  have hZ := S.count_eq
  have hL₁ := h.le_count
  have hL₂ : _ ≤ S.rot.count := h.rot.le_count
  have hL₃ : _ ≤ S.rot.rot.count := h.rot.rot.le_count
  rw [S.rot.count_rot, S.count_rot] at hL₃
  rw [S.count_rot] at hL₂
  have hW₃ := h.edge_mul_le
  have hW₁ := h.rot.edge_mul_le
  have hW₂ := h.rot.rot.edge_mul_le
  have hP := h.sum_edge_mul_le
  have g₁ := S.gap_eq
  have g₂ := S.rot.gap_eq
  have g₃ := S.rot.rot.gap_eq
  have ha₁ := h.first.mass_le
  have ha₂ := h.second.mass_le
  have ha₃ := h.third.mass_le
  have hc₁ := h.gap_nonneg
  have hc₂ := h.rot.gap_nonneg
  have hc₃ := h.rot.rot.gap_nonneg
  have hp₃ := h.edge_nonneg
  have hp₁ := h.rot.edge_nonneg
  have hp₂ := h.rot.rot.edge_nonneg
  have ht₁ := h.triangles_le_wedge
  have ht₂ := h.rot.triangles_le_wedge
  have ht₃ := h.rot.rot.triangles_le_wedge
  rw [S.triangles_rot] at ht₂
  rw [S.rot.triangles_rot, S.triangles_rot] at ht₃
  have hD := h.triangles_nonneg
  rw [size] at hsize
  rw [size, hsize, conflicts]
  -- From here on only numbers matter.
  simp only [show S.rot.rot.rot = S from rfl] at *
  generalize S.count = Z at *
  generalize S.triangles = D at *
  generalize S.wedge = w₁ at *
  generalize S.rot.wedge = w₂ at *
  generalize S.rot.rot.wedge = w₃ at *
  generalize S.gap = c₁ at *
  generalize S.rot.gap = c₂ at *
  generalize S.rot.rot.gap = c₃ at *
  generalize S.edge = p₃ at *
  generalize S.rot.edge = p₁ at *
  generalize S.rot.rot.edge = p₂ at *
  generalize S.mass = M₁ at *
  generalize S.rot.mass = M₂ at *
  generalize S.rot.rot.mass = M₃ at *
  obtain ⟨a₁, rfl⟩ : ∃ a, M₁ = 2 - a := ⟨2 - M₁, by ring⟩
  obtain ⟨a₂, rfl⟩ : ∃ a, M₂ = 2 - a := ⟨2 - M₂, by ring⟩
  obtain ⟨a₃, rfl⟩ : ∃ a, M₃ = 2 - a := ⟨2 - M₃, by ring⟩
  obtain ⟨u, hu⟩ : ∃ u, u = p₁ + p₂ + p₃ - 2 := ⟨_, rfl⟩
  obtain rfl : p₁ = u + a₁ + c₁ := by linarith
  obtain rfl : p₂ = u + a₂ + c₂ := by linarith
  obtain rfl : p₃ = u + a₃ + c₃ := by linarith
  have ha : a₁ + a₂ + a₃ = 1 := by linarith
  have hc : c₁ + c₂ + c₃ = 1 - 2 * u := by linarith
  have ha₁' : 0 ≤ a₁ := by linarith
  have ha₂' : 0 ≤ a₂ := by linarith
  have ha₃' : 0 ≤ a₃ := by linarith
  have hZ' : Z = 1 - u - a₁ * a₂ * a₃ + (a₁ * c₁ + a₂ * c₂ + a₃ * c₃) + (w₁ + w₂ + w₃ - D) := by
    obtain rfl : a₃ = 1 - a₁ - a₂ := by linarith
    obtain rfl : c₃ = 1 - 2 * u - c₁ - c₂ := by linarith
    rw [hZ]; ring
  have hexp : (5 : ℝ) - 3 - (u + a₃ + c₃ + (u + a₁ + c₁) + (u + a₂ + c₂)) = -u := by linarith
  rw [hexp]
  have hK : 0 ≤ w₁ + w₂ + w₃ - D := by linarith
  rcases le_total 0 u with hu0 | hu0
  · refine (two_rpow_neg_le hu0 (by linarith)).trans ?_
    refine le_of_estimates (t₁ := w₁ - D) (t₂ := w₂ - D) (t₃ := w₃ - D) (D := D) ha₁' ha₂' ha₃'
      hc₁ hc₂ hc₃ (by linarith) (by linarith) (by linarith) hD ha hc hu0 (by rw [hZ']; ring)
      ?_ ?_ ?_ (by linarith) (by linarith) (by linarith) (by linarith)
    · exact link_mul_le ha₂' ha₃' hc₁ hc₂ hc₃ hu0 ha hc hL₁
    · exact link_mul_le ha₃' ha₁' hc₂ hc₃ hc₁ hu0 (by linarith) (by linarith) hL₂
    · exact link_mul_le ha₁' ha₂' hc₃ hc₁ hc₂ hu0 (by linarith) (by linarith) hL₃
  rcases le_total (-1) u with hu1 | hu1
  · refine (two_rpow_le_one_add (y := -u) (by linarith) (by linarith)).trans ?_
    linarith [one_sub_le ha₁' ha₂' ha₃' hc₁ hc₂ hc₃ hK ha hc hu0 hZ']
  · refine (two_rpow_le_two_mul (y := -u) (by linarith) (by linarith)).trans ?_
    linarith [neg_two_mul_le ha₁' ha₂' ha₃' hp₁ hp₂ hp₃ hK ha hZ']

/-- The first row with all masses multiplied by `t`. -/
private def scale (S : Triple V) (t : ℝ) : Triple V := { S with m₁ := fun x ↦ t * S.m₁ x }

private theorem Valid.scale (h : S.Valid) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    (S.scale t).Valid := by
  have hm : ∀ x, t * S.m₁ x ≤ S.m₁ x := fun x ↦ mul_le_of_le_one_left (h.first.m_nonneg x) h1
  refine ⟨⟨fun x ↦ mul_nonneg h0 (h.first.m_nonneg x), h.first.c_nonneg, h.first.c_le_one,
    h.first.degree_le, (sum_le_sum fun x _ ↦ hm x).trans h.first.mass_le⟩,
    ⟨h.second.m_nonneg, h.second.c_nonneg, h.second.c_le_one, fun y ↦ ?_, h.second.mass_le⟩,
    ⟨h.third.m_nonneg, h.third.c_nonneg, h.third.c_le_one, fun z ↦ ?_, h.third.mass_le⟩⟩
  · refine le_trans ?_ (h.second.degree_le y)
    exact add_le_add le_rfl (sum_le_sum fun x _ ↦
      mul_le_mul_of_nonneg_right (hm x) (h.third.c_nonneg x y))
  · refine le_trans ?_ (h.third.degree_le z)
    exact add_le_add (sum_le_sum fun x _ ↦
      mul_le_mul_of_nonneg_right (hm x) (h.second.c_nonneg z x)) le_rfl

/-- The bound if the integral of `1` minus the degree over the first row is at most `1`. -/
private theorem Valid.two_rpow_le_count_of_gap_le (h : S.Valid) (hsize : 5 ≤ S.size)
    (hgap : S.gap ≤ 1) : (2 : ℝ) ^ (S.size - 3 - S.conflicts) ≤ S.count := by
  have h₁ := h.first.mass_le
  have h₂ := h.second.mass_le
  have h₃ := h.third.mass_le
  have hsz : S.size = S.mass + S.rot.mass + S.rot.rot.mass := rfl
  have hM : 0 < S.mass := by linarith
  obtain ⟨s, hs⟩ : ∃ s, s = (S.size - 5) / S.mass := ⟨_, rfl⟩
  have hsM : s * S.mass = S.size - 5 := by rw [hs]; field_simp
  have hs0 : 0 ≤ s := by rw [hs]; exact div_nonneg (by linarith) hM.le
  have hs1 : s < 1 := by rw [hs, div_lt_one hM]; linarith
  have hgap0 := h.gap_nonneg
  have hv := h.scale (t := 1 - s) (by linarith) (by linarith)
  have e₁ : (S.scale (1 - s)).mass = (1 - s) * S.mass := by
    rw [mass, mass, mul_sum]; rfl
  have e₂ : (S.scale (1 - s)).edge = (1 - s) * S.edge := by
    rw [edge, edge, mul_sum]
    exact sum_congr rfl fun x _ ↦ mul_assoc _ _ _
  have e₃ : (S.scale (1 - s)).rot.rot.edge = (1 - s) * S.rot.rot.edge := by
    rw [← (S.scale (1 - s)).rot.rot.sum_prev_rot, ← S.rot.rot.sum_prev_rot, mul_sum]
    exact sum_congr rfl fun x _ ↦ mul_assoc _ _ _
  have e₄ : (S.scale (1 - s)).count = (1 - s) * S.count := by
    simp only [count, mul_sum]
    exact sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ sum_congr rfl fun z _ ↦ by
      simp only [Triple.scale]; ring
  have e₅ : (S.scale (1 - s)).size = 5 := by
    change (S.scale (1 - s)).mass + S.rot.mass + S.rot.rot.mass = 5
    rw [e₁]; linarith
  have e₆ : (S.scale (1 - s)).conflicts = S.conflicts - s * (S.edge + S.rot.rot.edge) := by
    change (S.scale (1 - s)).edge + S.rot.edge + (S.scale (1 - s)).rot.rot.edge = _
    rw [e₂, e₃, conflicts]; ring
  have key := hv.two_rpow_le_count_of_eq e₅
  have hexp : (S.scale (1 - s)).size - 3 - (S.scale (1 - s)).conflicts
      = (S.size - 3 - S.conflicts) + -(s * S.gap) := by
    rw [e₅, e₆, S.gap_eq]; linarith
  rw [hexp, Real.rpow_add two_pos, e₄] at key
  have hsg : s * S.gap ≤ s := mul_le_of_le_one_right hs0 hgap
  have h4 := one_sub_le_two_rpow_neg (mul_nonneg hs0 hgap0) (hsg.trans hs1.le)
  have hpos : (0 : ℝ) < 2 ^ (S.size - 3 - S.conflicts) := Real.rpow_pos_of_pos two_pos _
  refine le_of_mul_le_mul_left ?_ (show 0 < 1 - s by linarith)
  calc (1 - s) * (2 : ℝ) ^ (S.size - 3 - S.conflicts)
      ≤ (2 : ℝ) ^ (-(s * S.gap)) * (2 : ℝ) ^ (S.size - 3 - S.conflicts) :=
        mul_le_mul_of_nonneg_right (by linarith) hpos.le
    _ ≤ (1 - s) * S.count := by rw [mul_comm]; exact key

/-- The bound if the conflicts have little mass. -/
private theorem Valid.two_rpow_le_count_of_le_gap (h : S.Valid) (h₁ : 1 ≤ S.gap)
    (h₂ : 1 ≤ S.rot.gap) (h₃ : 1 ≤ S.rot.rot.gap) :
    (2 : ℝ) ^ (S.size - 3 - S.conflicts) ≤ S.count := by
  have hZ := S.count_eq
  have hw₁ := h.triangles_le_wedge
  have hw₂ := h.rot.wedge_nonneg
  have hw₃ := h.rot.rot.wedge_nonneg
  have g₁ := S.gap_eq
  have g₂ := S.rot.gap_eq
  have g₃ := S.rot.rot.gap_eq
  have ha₁ := h.first.mass_le
  have ha₂ := h.second.mass_le
  have ha₃ := h.third.mass_le
  have hp₃ := h.edge_nonneg
  have hp₁ := h.rot.edge_nonneg
  have hp₂ := h.rot.rot.edge_nonneg
  rw [size, conflicts]
  simp only [show S.rot.rot.rot = S from rfl] at *
  generalize S.edge = p₃ at *
  generalize S.rot.edge = p₁ at *
  generalize S.rot.rot.edge = p₂ at *
  generalize S.mass = M₁ at *
  generalize S.rot.mass = M₂ at *
  generalize S.rot.rot.mass = M₃ at *
  have hx := two_rpow_sub_one_le (y := M₁) (by linarith) ha₁
  have hy := two_rpow_sub_one_le (y := M₂ - p₃) (by linarith) (by linarith)
  have hz := two_rpow_sub_one_le (y := M₃ - p₁ - p₂) (by linarith) (by linarith)
  have hpos : ∀ y : ℝ, (0 : ℝ) ≤ 2 ^ y := fun y ↦ (Real.rpow_pos_of_pos two_pos y).le
  calc (2 : ℝ) ^ (M₁ + M₂ + M₃ - 3 - (p₃ + p₁ + p₂))
      = 2 ^ (M₁ - 1) * 2 ^ (M₂ - p₃ - 1) * 2 ^ (M₃ - p₁ - p₂ - 1) := by
        rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
        congr 1; ring
    _ ≤ M₁ * (M₂ - p₃) * (M₃ - p₁ - p₂) :=
        mul_le_mul (mul_le_mul hx hy (hpos _) (by linarith)) hz (hpos _)
          (mul_nonneg (by linarith) (by linarith))
    _ ≤ S.count := by
        have h4 : 0 ≤ p₁ * M₁ * (M₂ - 1 - p₁ - p₃) :=
          mul_nonneg (mul_nonneg hp₁ (by linarith)) (by linarith)
        have h5 : 0 ≤ p₂ * M₂ * (M₁ - 1 - p₂ - p₃) :=
          mul_nonneg (mul_nonneg hp₂ (by linarith)) (by linarith)
        have h6 : 0 ≤ p₃ * M₃ * (M₁ - 1 - p₂ - p₃) :=
          mul_nonneg (mul_nonneg hp₃ (by linarith)) (by linarith)
        have h7 : 0 ≤ p₂ * p₃ * (M₂ + M₃ - M₁) :=
          mul_nonneg (mul_nonneg hp₂ hp₃) (by linarith)
        have h8 : 0 ≤ p₁ * p₁ * M₁ := mul_nonneg (mul_nonneg hp₁ hp₁) (by linarith)
        have h9 : 0 ≤ p₂ * p₂ * M₂ := mul_nonneg (mul_nonneg hp₂ hp₂) (by linarith)
        have h10 : 0 ≤ p₃ * p₃ * M₃ := mul_nonneg (mul_nonneg hp₃ hp₃) (by linarith)
        rw [hZ]
        linarith

/-- **Three rows after deletions.** -/
theorem Valid.two_rpow_le_count (h : S.Valid) (hsize : 5 ≤ S.size) :
    (2 : ℝ) ^ (S.size - 3 - S.conflicts) ≤ S.count := by
  rcases le_total S.gap 1 with h₁ | h₁
  · exact h.two_rpow_le_count_of_gap_le hsize h₁
  rcases le_total S.rot.gap 1 with h₂ | h₂
  · have := h.rot.two_rpow_le_count_of_gap_le (by rwa [size_rot]) h₂
    rwa [size_rot, conflicts_rot, count_rot] at this
  rcases le_total S.rot.rot.gap 1 with h₃ | h₃
  · have := h.rot.rot.two_rpow_le_count_of_gap_le (by rwa [size_rot, size_rot]) h₃
    rwa [size_rot, size_rot, conflicts_rot, conflicts_rot, count_rot, count_rot] at this
  exact h.two_rpow_le_count_of_le_gap h₁ h₂ h₃

end OneFreeRow.Triple
