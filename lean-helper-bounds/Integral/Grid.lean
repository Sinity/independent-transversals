import Integral.Rows
import Integral.Bern
import Integral.Polys
import Integral.Table

/-! The levels of the table are certified by exact rational arithmetic in the kernel. -/
namespace Integral

/-- All knot inequalities for the price q0 + q1 f on [fa,fb]/100 × [ta,tb]/10000.
Levels, prices and multipliers are in units of 1/100000. -/
def Region.ok (l ta tb fa : ℤ) (R : Region) : Bool :=
  decide (fa < R.fb) &&
  decide (0 ≤ 100*R.q0 + R.q1*fa) && decide (0 ≤ 100*R.q0 + R.q1*R.fb) &&
  decide (100*R.q0 + R.q1*fa ≤ 100*(3*l-200000)) &&
  decide (100*R.q0 + R.q1*R.fb ≤ 100*(3*l-200000)) &&
  decide (0 ≤ R.c1) && decide (0 ≤ R.c2) && decide (0 ≤ R.c3) &&
  box (oneP 100000 l R.q0 R.q1) fa R.fb ta tb && box (midP 100000 l R.q0 R.q1) fa R.fb ta tb &&
  (decide (1000000 < (20000+ta)*fa) || box (zlowP 100000 l R.q0 R.q1 R.c1) fa R.fb ta tb) &&
  (decide ((20000+tb)*R.fb < 1000000) ||
    (box (zhighP 100000 l R.q0 R.q1 R.c2) fa R.fb ta tb &&
      box (x0P 100000 l R.q0 R.q1 R.c3) fa R.fb ta tb))

def covers (l ta tb : ℤ) : ℤ → List Region → Bool
  | s, [] => decide (100 ≤ s)
  | s, R :: r => R.ok l ta tb s && covers l ta tb R.fb r

def Piece (ta tb l : ℤ) (R : List Region) : Bool :=
  decide (0 < ta) && decide (ta < tb) && decide (200000 ≤ 3*l) && decide (l ≤ 100000) &&
    decide ((3*l-200000)*(10000+tb) ≤ 2000000000) && covers l ta tb 0 R

theorem clear_cross (p l t f g h H : ℝ) (hh : h ≠ 0) (hH : H ≠ 0) :
    (p*((2-f)*(g/h)-(1+t)*(1-f)) - ((2-f)*(2*l*(g/h) + (3*l-2)*(1-g/h) - 2*(1+t)*(f/h)
      - 2*t*(g*(h-g)/(h*H))) + l*f))*(h*H) =
    (p*((2-f)*g-(1+t)*(1-f)*h) - l*f*h)*H
      - (2-f)*((2*l*g+(3*l-2)*(h-g)-2*(1+t)*f)*H - 2*t*(g*(h-g))) := by
  field_simp
  ring

theorem cross_bump {t f x : ℝ} (h1 : f+t ≠ 0) (h2 : (1+t)*(f+t) + ((2+t)*f-1) ≠ 0)
    (hx : x = ((2+t)*f-1)/(f+t)) : x*(1-x)/(1+t+x) =
      ((2+t)*f-1)*((f+t)-((2+t)*f-1))/((f+t)*((1+t)*(f+t) + ((2+t)*f-1))) := by
  have : 1+t+x = ((1+t)*(f+t) + ((2+t)*f-1))/(f+t) := by rw [hx]; field_simp
  rw [this, hx]
  field_simp

theorem region_sound {l ta tb fa : ℤ} {R : Region} (h : R.ok l ta tb fa) (hta : 0 < ta)
    (htt : ta < tb) (hfa : 0 ≤ fa) {t f : ℝ} (t1 : ta ≤ 10000*t) (t2 : 10000*t ≤ tb)
    (f1 : fa ≤ 100*f) (f2 : 100*f ≤ R.fb) :
    ∃ p, 0 ≤ p ∧ p ≤ 3*((l:ℝ)/100000)-2 ∧ Knots t (l/100000) p f := by
  simp only [Region.ok, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hf, a1⟩, a2⟩, a3⟩, a4⟩, c1⟩, c2⟩, c3⟩, k1⟩, k2⟩, k3⟩, k4⟩ := h
  have ta0 : (0:ℝ) < ta := by exact_mod_cast hta
  have fa0 : (0:ℝ) ≤ fa := by exact_mod_cast hfa
  have ht : 0 < t := by linarith
  have hf0 : 0 ≤ f := by linarith
  have hw : (0:ℝ) < R.fb - fa := sub_pos.mpr (by exact_mod_cast hf)
  have A1 : (0:ℝ) ≤ 100*R.q0 + R.q1*fa := by exact_mod_cast a1
  have A2 : (0:ℝ) ≤ 100*R.q0 + R.q1*R.fb := by exact_mod_cast a2
  have A3 : (100*R.q0 + R.q1*fa : ℝ) ≤ 100*(3*l-200000) := by exact_mod_cast a3
  have A4 : (100*R.q0 + R.q1*R.fb : ℝ) ≤ 100*(3*l-200000) := by exact_mod_cast a4
  have C1 : (0:ℝ) ≤ R.c1 := by exact_mod_cast c1
  have C2 : (0:ℝ) ≤ R.c2 := by exact_mod_cast c2
  have C3 : (0:ℝ) ≤ R.c3 := by exact_mod_cast c3
  have hft : 0 < f + t := by linarith
  have hTf : 0 < 1 + t + f := by linarith
  have skipHigh (k : (20000+tb)*R.fb < 1000000) (fl : 0 ≤ (2+t)*f-1) : False := by
    have k' : ((20000+tb)*R.fb : ℝ) < 1000000 := by exact_mod_cast k
    have : (10000*(2+t))*(100*f) ≤ (20000+tb)*R.fb :=
      mul_le_mul (by linarith) f2 (by positivity) (by linarith)
    linarith
  refine ⟨(R.q0 + R.q1*f)/100000, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine div_nonneg (nonneg_of_mul_nonneg_right (a := (R.fb - fa : ℝ)) ?_ hw) (by norm_num)
    linear_combination (1/100)*mul_nonneg (sub_nonneg.mpr f2) A1 +
      (1/100)*mul_nonneg (sub_nonneg.mpr f1) A2
  · rw [div_le_iff₀ (by norm_num)]
    refine le_of_mul_le_mul_left ?_ hw
    linear_combination (1/100)*mul_le_mul_of_nonneg_left A3 (sub_nonneg.mpr f2) +
      (1/100)*mul_le_mul_of_nonneg_left A4 (sub_nonneg.mpr f1)
  · have b := box_nonneg k1 hf htt f1 f2 t1 t2
    simp only [oneP, ev2, ev, val] at b
    push_cast at b
    linear_combination (1/100000)*b
  · have b := box_nonneg k2 hf htt f1 f2 t1 t2
    simp only [midP, ev2, ev, val] at b
    push_cast at b
    rw [← sub_nonneg]
    refine nonneg_of_mul_nonneg_left (b := 100000*((f+t)*(1+t+f))) (b.trans_eq ?_) (by positivity)
    field_simp
    ring
  · intro fl
    rcases k3 with k | k
    · have k' : (1000000:ℝ) < (20000+ta)*fa := by exact_mod_cast k
      have : ((20000+ta)*fa : ℝ) ≤ (10000*(2+t))*(100*f) :=
        mul_le_mul (by linarith) f1 fa0 (by positivity)
      linarith
    · have b := box_nonneg k hf htt f1 f2 t1 t2
      simp only [zlowP, ev2, ev, val] at b
      push_cast at b
      have b' := add_nonneg b (mul_nonneg C1 (neg_nonneg.mpr fl))
      rw [← sub_nonneg]
      refine nonneg_of_mul_nonneg_left (b := 100000*(f+t)) (b'.trans_eq ?_) (by positivity)
      field_simp
      ring
  · intro fl
    rcases k4 with k | k
    · exact (skipHigh k fl).elim
    · have b := box_nonneg k.1 hf htt f1 f2 t1 t2
      simp only [zhighP, ev2, ev, val] at b
      push_cast at b
      have b' := add_nonneg b (mul_nonneg C2 fl)
      rw [← sub_nonneg]
      refine nonneg_of_mul_nonneg_left (b := 100000*(f+t)) (b'.trans_eq ?_) (by positivity)
      field_simp
      ring
  · intro fl x hx
    rcases k4 with k | k
    · exact (skipHigh k fl).elim
    · have b := box_nonneg k.2 hf htt f1 f2 t1 t2
      simp only [x0P, ev2, ev, val] at b
      push_cast at b
      have b' := add_nonneg b (mul_nonneg C3 fl)
      have hh : 0 < (1+t)*(f+t) + ((2+t)*f-1) := by positivity
      rw [cross_bump hft.ne' hh.ne' hx, hx, ← sub_nonneg]
      refine nonneg_of_mul_nonneg_left (b := (f+t)*((1+t)*(f+t) + ((2+t)*f-1)))
        ?_ (by positivity)
      rw [clear_cross _ _ _ _ _ _ _ hft.ne' hh.ne']
      linear_combination (1/100000)*b'

theorem covers_sound {l ta tb : ℤ} (hta : 0 < ta) (htt : ta < tb) {t f : ℝ} (t1 : ta ≤ 10000*t)
    (t2 : 10000*t ≤ tb) (hf1 : f < 1) (r : List Region) :
    ∀ s : ℤ, covers l ta tb s r → 0 ≤ s → s ≤ 100*f →
    ∃ p, 0 ≤ p ∧ p ≤ 3*((l:ℝ)/100000)-2 ∧ Knots t (l/100000) p f := by
  induction r with
  | nil =>
    intro s h _ hs
    have : (100:ℝ) ≤ s := by exact_mod_cast of_decide_eq_true h
    linarith
  | cons R r ih =>
    intro s h h0 hs
    simp only [covers, Bool.and_eq_true] at h
    rcases le_total (100*f) R.fb with c | c
    · exact region_sound h.1 hta htt h0 t1 t2 hs c
    · refine ih R.fb h.2 ?_ c
      have := h.1
      simp only [Region.ok, Bool.and_eq_true, decide_eq_true_eq] at this
      exact h0.trans this.1.1.1.1.1.1.1.1.1.1.1.le

theorem piece_sound {l ta tb : ℤ} {R : List Region} (h : Piece ta tb l R) {t : ℝ}
    (t1 : ta ≤ 10000*t) (t2 : 10000*t ≤ tb) : Rows.Level t (l/100000) := by
  simp only [Piece, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, g⟩ := h
  have c' : (200000:ℝ) ≤ 3*l := by exact_mod_cast c
  have d' : (l:ℝ) ≤ 100000 := by exact_mod_cast d
  have e' : (3*l-200000:ℝ)*(10000+tb) ≤ 2000000000 := by exact_mod_cast e
  refine ⟨by linarith, by linarith, ?_, fun f f0 f1 =>
    covers_sound a b t1 t2 f1 R 0 g le_rfl (by push_cast; linarith)⟩
  have := mul_le_mul_of_nonneg_left t2 (sub_nonneg.mpr c')
  linarith

def gridOk : ℤ → List (ℤ × ℤ × List Region) → Bool
  | _, [] => true
  | s, (e, l, R) :: r => Piece s e l R && gridOk e r

end Integral
