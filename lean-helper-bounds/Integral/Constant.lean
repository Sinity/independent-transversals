import Integral.Logs
import Integral.Table

/-! The certified constants. The profile has the three-helper bound first,
then the certified levels of Table.lean, then the level 2(1+t)/(1+3t). -/
noncomputable section
namespace Integral
open Filter Set Finset
open scoped Topology

def early : List Atom := [⟨4, 5, 10⟩]
/-- (l/2)/(1+t) + (1-l/2)/(2+t). -/
def level (l : ℚ) : List Atom := [⟨l/2, 1, 1⟩, ⟨1-l/2, 2, 1⟩]
/-- (1+1/(1+3t))/(2+t), see rate_last. -/
def last : List Atom := [⟨3/5, 1, 3⟩, ⟨4/5, 2, 1⟩]

def pieces : List (ℚ × List Atom) :=
  (299/5000, early) :: grid.map fun p => ((p.1/10000 : ℚ), level (p.2.1/100000))

/-- The same with two helpers only, level one from the start. -/
def pieces2 : List (ℚ × List Atom) :=
  (299/5000, level 1) :: grid.map fun p => ((p.1/10000 : ℚ), level (p.2.1/100000))

/-- The slope 4/(5+(37/3)t) up to 42/1000, then two helpers. -/
def early3 : List Atom := [⟨4, 5, 37/3⟩]
def pieces3 : List (ℚ × List Atom) := (42/1000, early3) :: pieces2

/-- The lower bound for the mean omitted potential, and its tail integral. -/
def g : ℝ → ℝ := profile last pieces
def G : ℝ → ℝ := tail last pieces
def g2 : ℝ → ℝ := profile last pieces2
def G2 : ℝ → ℝ := tail last pieces2
def g3 : ℝ → ℝ := profile last pieces3
def G3 : ℝ → ℝ := tail last pieces3

theorem rate_early3 (t : ℝ) : rate early3 t = 4 / (5 + 37/3*t) := by
  simp [rate, early3]

theorem rate_early (t : ℝ) : rate early t = 4 / (5 + 10*t) := by
  simp [rate, early]

theorem rate_level (l : ℚ) (t : ℝ) :
    rate (level l) t = (l/2) / (1+t) + (1-l/2) / (2+t) := by
  simp [rate, level]

/-- The last piece is the bound at level l = 2(1+t)/(1+3t). -/
theorem rate_last {t : ℝ} (ht : 0 < t) : rate last t =
    ((2*(1+t)/(1+3*t))/2)/(1+t) + (1-(2*(1+t)/(1+3*t))/2)/(2+t) := by
  simp only [rate, last, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  push_cast
  field_simp
  ring

/-- Checked data for a start a, a palette constant Z with loss given by logarithms, and pieces P. -/
def cert (n : ℕ) (a Z : ℚ) (loss : List (ℚ × ℚ)) (P : List (ℚ × List Atom)) (D : ℚ) : Bool :=
  let c := loss ++ [(1, Z + 1/a), (-1, D)] ++ costs last a P
  valid last a P && decide (0 < Z) && decide (0 < D) && (c.all fun p => good p.2) &&
    decide (valueUpper n c < 0)

/-- The base C = exp(L-G(a))(1+Za)/a. -/
def base (a Z : ℚ) (loss : List (ℚ × ℚ)) (P : List (ℚ × List Atom)) : ℝ :=
  Real.exp (-tail last P a) / a * (Real.exp (value loss) * (1 + Z * a))

theorem cert_base {n a Z loss P D} (h : cert n a Z loss P D) :
    valid last a P ∧ 0 < base a Z loss P ∧ base a Z loss P < D := by
  simp only [cert, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hv, hZ⟩, hD⟩, hg⟩, hc⟩ := h
  have ha0 : (0:ℝ) < a := by exact_mod_cast valid_pos hv
  have hZ' : (0:ℝ) < Z := by exact_mod_cast hZ
  have hD' : (0:ℝ) < D := by exact_mod_cast hD
  have v := (value_le n _ hg).trans_lt (by exact_mod_cast hc : _ < ((0:ℚ):ℝ))
  rw [value_append, value_append, value_costs hv] at v
  simp only [value, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at v
  push_cast at v
  have e : base a Z loss P = Real.exp (value loss + Real.log (Z + 1/a) - tail last P a) := by
    simp only [base]
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_add, Real.exp_log (by positivity)]
    field_simp
    ring
  refine ⟨hv, by rw [e]; exact Real.exp_pos _, ?_⟩
  rw [e, ← Real.exp_log hD']
  apply Real.exp_lt_exp.mpr
  unfold value
  linarith

/-- The start (Section 3 of the paper): Z = 2199223/33500, L = 9 log(1.01^2). -/
def startZ : ℚ := 2199223/33500
def startLoss : List (ℚ × ℚ) := [(18, 101/100)]
/-- The same without conditioning on the number of arrivals. -/
def plainZ : ℚ := 1107819/16750
/-- Palette start of an earlier paper. -/
def oldZ : ℚ := 39340659122/259133125
def oldLoss : List (ℚ × ℚ) := [(493/250, 277/250), (-493/5000, 96/125)]

theorem cert_main : cert 14 (1/(4*startZ-10)) startZ startLoss pieces (471/100) := by
  decide +kernel
theorem cert_plain : cert 14 (1/(4*plainZ-10)) plainZ startLoss pieces (4717/1000) := by
  decide +kernel
theorem cert_old : cert 14 (1/(4*oldZ-10)) oldZ oldLoss pieces (5871/1000) := by decide +kernel
theorem cert_two : cert 14 (1/200) startZ startLoss pieces2 (51/10) := by decide +kernel
theorem cert_two_plain : cert 14 (1/200) plainZ startLoss pieces2 (511/100) := by decide +kernel
theorem cert_three : cert 14 (1/(4*startZ-10)) startZ startLoss pieces3 (4782/1000) := by
  decide +kernel
theorem cert_three_plain : cert 14 (1/(4*plainZ-10)) plainZ startLoss pieces3 (479/100) := by
  decide +kernel
theorem cert_three_old : cert 14 (1/(4*oldZ-10)) oldZ oldLoss pieces3 (5966/1000) := by
  decide +kernel

end Integral
