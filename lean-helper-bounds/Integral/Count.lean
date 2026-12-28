import Integral.Profile
import Integral.Balance

/-! The interface for the graph argument. Palette start and agreement
estimates are hypotheses, everything after them is proved. -/
noncomputable section
namespace Integral
open Filter Set Finset Balance
open scoped Topology Classical

/-- Unnormalized potential of a word for the target proportional to product mass. -/
abbrev potential {X I Y : Type*} [Fintype X] (w : X → I → Y) (μ : I → Y → ℝ) (J : Finset I) :=
  pot (mass w μ J) (matchRate w μ) J

/-- Start at a and profile g from a on, for a system of words w with label masses μ. -/
structure InputsAt {X I Y : Type*} [Fintype X] (w : X → I → Y) (μ : I → Y → ℝ)
    (J : Finset I) (a Z : ℚ) (loss : List (ℚ × ℚ)) (g : ℝ → ℝ) : Prop where
  pos : ∀ i ∈ J, ∀ y, 0 < μ i (w y i)
  start : ∃ x, pot (mass w μ J) (matchRate w μ) J x (a : ℝ) ≤
    (Real.exp (value loss) * (1 + Z * (a : ℝ))) ^ J.card * ∑ y, mass w μ J y
  profile : ∀ t : ℝ, (a : ℝ) ≤ t → ∃ x,
    (∀ y, pot (mass w μ J) (matchRate w μ) J x t ≤ pot (mass w μ J) (matchRate w μ) J y t) ∧
    J.card * g t * pot (mass w μ J) (matchRate w μ) J x t ≤
      ∑ i ∈ J, pot (mass w μ J) (matchRate w μ) (J.erase i) x t

/-- The start used with three helpers. -/
abbrev Inputs {X I Y : Type*} [Fintype X] (w : X → I → Y) (μ : I → Y → ℝ)
    (J : Finset I) (Z : ℚ) (loss : List (ℚ × ℚ)) (g : ℝ → ℝ) : Prop :=
  InputsAt w μ J (1/(4*Z-10)) Z loss g

/-- The two-helper estimates at one minimizing word, with r_i the omitted potential
divided by the minimum. -/
def Two {X I Y : Type*} [Fintype X] (w : X → I → Y) (μ : I → Y → ℝ) (J : Finset I)
    (t : ℝ) : Prop :=
  ∃ x, (∀ y, pot (mass w μ J) (matchRate w μ) J x t ≤ pot (mass w μ J) (matchRate w μ) J y t) ∧
    0 ≤ pot (mass w μ J) (matchRate w μ) J x t ∧
    ∃ (m : ℕ) (R : Rows J (Fin m)), R.Helped t ∧ ∀ i : J,
      R.r i * pot (mass w μ J) (matchRate w μ) J x t =
        pot (mass w μ J) (matchRate w μ) (J.erase i) x t

variable {X I Y : Type*} [Fintype X] [Nonempty X] {w : X → I → Y} {μ : I → Y → ℝ}
  {J : Finset I} {n : ℕ} {a Z : ℚ} {loss : List (ℚ × ℚ)} {P : List (ℚ × List Atom)} {D : ℚ}

/-- Product mass at least base^(-n). -/
theorem mass_base (h : cert n a Z loss P D) (H : InputsAt w μ J a Z loss (profile last P)) :
    1 ≤ base a Z loss P ^ J.card * ∑ y, ∏ i ∈ J, μ i (w y i) := by
  obtain ⟨hv, _, _⟩ := cert_base h
  exact count_from_tail w μ J H.pos (tail last P) (profile last P)
    (by exact_mod_cast valid_pos hv) (tail_cont hv)
    (fun t ht => tail_deriv hv ht) (tail_limit hv) H.start H.profile

theorem mass_lt (h : cert n a Z loss P D) (hJ : J.card ≠ 0)
    (H : InputsAt w μ J a Z loss (profile last P)) :
    ((D:ℝ) ^ J.card)⁻¹ < ∑ y, ∏ i ∈ J, μ i (w y i) := by
  obtain ⟨_, hp, hD⟩ := cert_base h
  have b := mass_base h H
  have c := pow_lt_pow_left₀ hD hp.le hJ
  have pp := pow_pos hp J.card
  calc ((D:ℝ) ^ J.card)⁻¹ < (base a Z loss P ^ J.card)⁻¹ :=
        (inv_lt_inv₀ (pp.trans c) pp).mpr c
    _ ≤ _ := by rw [inv_le_iff_one_le_mul₀' pp]; exact b

theorem count_lt (h : cert n a Z loss P D) (hJ : J.card ≠ 0) {d : ℝ} (hd : 0 < d)
    (H : InputsAt w (fun _ _ => 1/d) J a Z loss (profile last P)) :
    (d / D) ^ J.card < (Fintype.card X : ℝ) := by
  obtain ⟨_, hp, hD⟩ := cert_base h
  exact strict_count J hJ hd hp hD (mass_base (w := w) (μ := fun _ _ => 1/d) h H)

omit [Nonempty X] in
/-- A pointwise lower bound for the mean row gives the profile inequality. -/
theorem Two.profile {t : ℝ} (H : Two w μ J t) {v : ℝ}
    (hv : ∀ (m : ℕ) (R : Rows J (Fin m)), R.Helped t →
      (Fintype.card J : ℝ) * v ≤ ∑ i, R.r i) : ∃ x,
    (∀ y, pot (mass w μ J) (matchRate w μ) J x t ≤ pot (mass w μ J) (matchRate w μ) J y t) ∧
    J.card * v * pot (mass w μ J) (matchRate w μ) J x t ≤
      ∑ i ∈ J, pot (mass w μ J) (matchRate w μ) (J.erase i) x t := by
  obtain ⟨x, hx, h0, m, R, h, e⟩ := H
  refine ⟨x, hx, ?_⟩
  have q := mul_le_mul_of_nonneg_right (hv m R h) h0
  rw [Fintype.card_coe, sum_mul, sum_congr rfl fun i _ => e i] at q
  exact q.trans_eq (sum_coe_sort J fun i => pot (mass w μ J) (matchRate w μ) (J.erase i) x t)

/-- Start, three helpers below 299/5000, two helpers from there on. -/
structure Estimates {X I Y : Type*} [Fintype X] (w : X → I → Y) (μ : I → Y → ℝ)
    (J : Finset I) (Z : ℚ) (loss : List (ℚ × ℚ)) : Prop where
  pos : ∀ i ∈ J, ∀ y, 0 < μ i (w y i)
  start : ∃ x, pot (mass w μ J) (matchRate w μ) J x ((1/(4*Z-10) : ℚ) : ℝ) ≤
    (Real.exp (value loss) * (1 + Z * ((1/(4*Z-10) : ℚ) : ℝ))) ^ J.card * ∑ y, mass w μ J y
  three : ∀ t : ℝ, ((1/(4*Z-10) : ℚ) : ℝ) ≤ t → t < 299/5000 → ∃ x,
    (∀ y, pot (mass w μ J) (matchRate w μ) J x t ≤ pot (mass w μ J) (matchRate w μ) J y t) ∧
    J.card * (4/(5+10*t)) * pot (mass w μ J) (matchRate w μ) J x t ≤
      ∑ i ∈ J, pot (mass w μ J) (matchRate w μ) (J.erase i) x t
  two : ∀ t : ℝ, 299/5000 ≤ t → Two w μ J t

/-- Start at 1/200 and two helpers throughout. -/
structure Estimates2 {X I Y : Type*} [Fintype X] (w : X → I → Y) (μ : I → Y → ℝ)
    (J : Finset I) (Z : ℚ) (loss : List (ℚ × ℚ)) : Prop where
  pos : ∀ i ∈ J, ∀ y, 0 < μ i (w y i)
  start : ∃ x, pot (mass w μ J) (matchRate w μ) J x ((1/200 : ℚ) : ℝ) ≤
    (Real.exp (value loss) * (1 + Z * ((1/200 : ℚ) : ℝ))) ^ J.card * ∑ y, mass w μ J y
  two : ∀ t : ℝ, 1/200 ≤ t → Two w μ J t

/-- The slope 4/(5+(37/3)t) below 42/1000, two helpers from there on. -/
structure Estimates3 {X I Y : Type*} [Fintype X] (w : X → I → Y) (μ : I → Y → ℝ)
    (J : Finset I) (Z : ℚ) (loss : List (ℚ × ℚ)) : Prop where
  pos : ∀ i ∈ J, ∀ y, 0 < μ i (w y i)
  start : ∃ x, pot (mass w μ J) (matchRate w μ) J x ((1/(4*Z-10) : ℚ) : ℝ) ≤
    (Real.exp (value loss) * (1 + Z * ((1/(4*Z-10) : ℚ) : ℝ))) ^ J.card * ∑ y, mass w μ J y
  three : ∀ t : ℝ, ((1/(4*Z-10) : ℚ) : ℝ) ≤ t → t < 42/1000 → ∃ x,
    (∀ y, pot (mass w μ J) (matchRate w μ) J x t ≤ pot (mass w μ J) (matchRate w μ) J y t) ∧
    J.card * (4/(5+37/3*t)) * pot (mass w μ J) (matchRate w μ) J x t ≤
      ∑ i ∈ J, pot (mass w μ J) (matchRate w μ) (J.erase i) x t
  two : ∀ t : ℝ, 42/1000 ≤ t → Two w μ J t

omit [Nonempty X] in
theorem Estimates3.inputs (H : Estimates3 w μ J Z loss) : Inputs w μ J Z loss g3 := by
  refine ⟨H.pos, H.start, fun t ht => ?_⟩
  rcases lt_or_ge t (42/1000) with c | c
  · rw [g3_early c]
    exact H.three t ht c
  · rw [g3_late c]
    exact (H.two t c).profile fun _ _ h => h.mean_profile2 (by linarith)

omit [Nonempty X] in
theorem Estimates.inputs (H : Estimates w μ J Z loss) : Inputs w μ J Z loss g := by
  refine ⟨H.pos, H.start, fun t ht => ?_⟩
  rcases lt_or_ge t (299/5000) with c | c
  · rw [g_early c]
    exact H.three t ht c
  · exact (H.two t c).profile fun _ _ h => h.mean_profile c

omit [Nonempty X] in
theorem Estimates2.inputs (H : Estimates2 w μ J Z loss) : InputsAt w μ J (1/200) Z loss g2 := by
  refine ⟨H.pos, H.start, fun t ht => ?_⟩
  have ht' : (1/200:ℝ) ≤ t := by push_cast at ht; exact ht
  exact (H.two t ht').profile fun _ _ h => h.mean_profile2 (by linarith)

/-- Denominator 4.71 with this start. -/
theorem mass_471 (hJ : J.card ≠ 0) (H : Inputs w μ J startZ startLoss g) :
    ((4.71:ℝ) ^ J.card)⁻¹ < ∑ y, ∏ i ∈ J, μ i (w y i) := by
  have := mass_lt cert_main hJ H
  norm_num at this ⊢
  exact this

theorem count_471 (hJ : J.card ≠ 0) {d : ℝ} (hd : 0 < d)
    (H : Inputs w (fun _ _ => 1/d) J startZ startLoss g) :
    (d / 4.71) ^ J.card < (Fintype.card X : ℝ) := by
  have := count_lt cert_main hJ hd H
  norm_num at this ⊢
  exact this

/-- The start without conditioning on the number of arrivals. -/
theorem count_4717 (hJ : J.card ≠ 0) {d : ℝ} (hd : 0 < d)
    (H : Inputs w (fun _ _ => 1/d) J plainZ startLoss g) :
    (d / 4.717) ^ J.card < (Fintype.card X : ℝ) := by
  have := count_lt cert_plain hJ hd H
  norm_num at this ⊢
  exact this

/-- An earlier start. -/
theorem count_5871 (hJ : J.card ≠ 0) {d : ℝ} (hd : 0 < d)
    (H : Inputs w (fun _ _ => 1/d) J oldZ oldLoss g) :
    (d / 5.871) ^ J.card < (Fintype.card X : ℝ) := by
  have := count_lt cert_old hJ hd H
  norm_num at this ⊢
  exact this

theorem Estimates.mass_471 (hJ : J.card ≠ 0) (H : Estimates w μ J startZ startLoss) :
    ((4.71:ℝ) ^ J.card)⁻¹ < ∑ y, ∏ i ∈ J, μ i (w y i) := Integral.mass_471 hJ H.inputs

theorem Estimates.count_471 (hJ : J.card ≠ 0) {d : ℝ} (hd : 0 < d)
    (H : Estimates w (fun _ _ => 1/d) J startZ startLoss) :
    (d / 4.71) ^ J.card < (Fintype.card X : ℝ) := Integral.count_471 hJ hd H.inputs

theorem Estimates.count_4717 (hJ : J.card ≠ 0) {d : ℝ} (hd : 0 < d)
    (H : Estimates w (fun _ _ => 1/d) J plainZ startLoss) :
    (d / 4.717) ^ J.card < (Fintype.card X : ℝ) := Integral.count_4717 hJ hd H.inputs

theorem Estimates.count_5871 (hJ : J.card ≠ 0) {d : ℝ} (hd : 0 < d)
    (H : Estimates w (fun _ _ => 1/d) J oldZ oldLoss) :
    (d / 5.871) ^ J.card < (Fintype.card X : ℝ) := Integral.count_5871 hJ hd H.inputs

/-- Two helpers only: denominator 5.1. -/
theorem Estimates2.count_51 (hJ : J.card ≠ 0) {d : ℝ} (hd : 0 < d)
    (H : Estimates2 w (fun _ _ => 1/d) J startZ startLoss) :
    (d / 5.1) ^ J.card < (Fintype.card X : ℝ) := by
  have := count_lt cert_two hJ hd H.inputs
  norm_num at this ⊢
  exact this

/-- Two helpers only, start without conditioning: denominator 5.11. -/
theorem Estimates2.count_511 (hJ : J.card ≠ 0) {d : ℝ} (hd : 0 < d)
    (H : Estimates2 w (fun _ _ => 1/d) J plainZ startLoss) :
    (d / 5.11) ^ J.card < (Fintype.card X : ℝ) := by
  have := count_lt cert_two_plain hJ hd H.inputs
  norm_num at this ⊢
  exact this

/-- The unconditioned start and the slope 4/(5+(37/3)t): denominator 4.79. -/
theorem Estimates3.count_479 (hJ : J.card ≠ 0) {d : ℝ} (hd : 0 < d)
    (H : Estimates3 w (fun _ _ => 1/d) J plainZ startLoss) :
    (d / 4.79) ^ J.card < (Fintype.card X : ℝ) := by
  have := count_lt cert_three_plain hJ hd H.inputs
  norm_num at this ⊢
  exact this

theorem Estimates3.mass_479 (hJ : J.card ≠ 0) (H : Estimates3 w μ J plainZ startLoss) :
    ((4.79:ℝ) ^ J.card)⁻¹ < ∑ y, ∏ i ∈ J, μ i (w y i) := by
  have := mass_lt cert_three_plain hJ H.inputs
  norm_num at this ⊢
  exact this

theorem Estimates3.count_4782 (hJ : J.card ≠ 0) {d : ℝ} (hd : 0 < d)
    (H : Estimates3 w (fun _ _ => 1/d) J startZ startLoss) :
    (d / 4.782) ^ J.card < (Fintype.card X : ℝ) := by
  have := count_lt cert_three hJ hd H.inputs
  norm_num at this ⊢
  exact this

/-- Below 5.973 with the earlier start and this early slope. -/
theorem Estimates3.count_5966 (hJ : J.card ≠ 0) {d : ℝ} (hd : 0 < d)
    (H : Estimates3 w (fun _ _ => 1/d) J oldZ oldLoss) :
    (d / 5.966) ^ J.card < (Fintype.card X : ℝ) := by
  have := count_lt cert_three_old hJ hd H.inputs
  norm_num at this ⊢
  exact this

theorem startLoss_eq : value startLoss = 9 * Real.log ((101/100)^2) := by
  simp only [value, startLoss, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [Real.log_pow]
  push_cast
  ring

theorem oldLoss_eq : value oldLoss =
    493/5000 * (20 * Real.log (277/250) - Real.log (96/125)) := by
  simp only [value, oldLoss, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  push_cast
  ring

end Integral
