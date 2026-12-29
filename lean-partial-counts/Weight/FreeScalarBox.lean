import Weight.FreeScalarCertificates
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.Ring

/-!
# Exact signs on rational rectangles

Use coordinates (l + h*x)/(d*(1+x)), x ≥ 0 (and similarly y).
Each upper endpoint is padded outward, so finite x and y suffice even on
the boundary. A form represents a polynomial in x,y over a positive
denominator d*(1+x)^i*(1+y)^j. Addition raises each degree to the maximum
before adding. Only nested integer lists are reduced by the kernel.
-/

namespace Weight.FreeScalar.Box


noncomputable section

def horner {α} (e : α → ℝ) (x : ℝ) : List α → ℝ
  | [] => 0
  | a :: as => e a + x * horner e x as

theorem horner_plus {α} {e : α → ℝ} {a : α → α → α}
    (ha : ∀ i j, e (a i j) = e i + e j) (x : ℝ) (p q : List α) :
    horner e x (plus a p q) = horner e x p + horner e x q := by
  induction p generalizing q with
  | nil => simp [plus, horner]
  | cons i p ih =>
    cases q with
    | nil => simp [plus, horner]
    | cons j q => rw [plus, horner, horner, horner, ha, ih]; ring

theorem horner_map {α} {e : α → ℝ} {m : α → α} {k : ℝ}
    (hm : ∀ i, e (m i) = k * e i) (x : ℝ) (p : List α) :
    horner e x (p.map m) = k * horner e x p := by
  induction p with
  | nil => simp [horner]
  | cons i p ih => rw [List.map_cons, horner, horner, hm, ih]; ring

theorem horner_times {α} {e : α → ℝ} {z : α} {a m : α → α → α}
    (hz : e z = 0) (ha : ∀ i j, e (a i j) = e i + e j)
    (hm : ∀ i j, e (m i j) = e i * e j) (x : ℝ) (p q : List α) :
    horner e x (times z a m p q) = horner e x p * horner e x q := by
  induction p with
  | nil => simp [times, horner]
  | cons i p ih =>
    rw [times, horner_plus ha, horner_map (hm i), horner, hz, ih, horner]; ring

theorem horner_nonneg {α} {e : α → ℝ} {ok : α → Bool}
    (he : ∀ i, ok i = true → 0 ≤ e i) {x : ℝ} (hx : 0 ≤ x) (p : List α)
    (hp : p.all ok = true) : 0 ≤ horner e x p := by
  induction p with
  | nil => simp [horner]
  | cons i p ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hp
    exact add_nonneg (he i hp.1) (mul_nonneg hx (ih hp.2))

def ev (x y : ℝ) := horner (horner (fun i : Int => (i : ℝ)) y) x

theorem ev_add (x y : ℝ) (p q : Poly) : ev x y (add p q) = ev x y p + ev x y q :=
  horner_plus (horner_plus Int.cast_add y) x p q

theorem ev_mul (x y : ℝ) (p q : Poly) : ev x y (mul p q) = ev x y p * ev x y q :=
  horner_times (show horner (fun i : Int => (i : ℝ)) y [] = 0 from rfl)
    (horner_plus Int.cast_add y)
    (horner_times (Int.cast_zero (R := ℝ)) Int.cast_add Int.cast_mul y) x p q

theorem ev_scale (x y : ℝ) (k : Int) (p : Poly) :
    ev x y (scale k p) = (k : ℝ) * ev x y p :=
  horner_map (horner_map (Int.cast_mul k) y) x p

theorem ev_liftX (x y : ℝ) (n : ℕ) (p : Poly) :
    ev x y (liftX n p) = (1+x)^n * ev x y p := by
  induction n with
  | zero => simp [liftX]
  | succ n ih =>
    rw [liftX, ev_add, show ∀ q, ev x y ([] :: q) = 0 + x * ev x y q from fun _ => rfl,
      ih, pow_succ]
    ring

theorem ev_liftY (x y : ℝ) (n : ℕ) (p : Poly) :
    ev x y (liftY n p) = (1+y)^n * ev x y p := by
  induction n with
  | zero => simp [liftY]
  | succ n ih =>
    have h (q : Poly) : ev x y (q.map (0 :: ·)) = y * ev x y q :=
      horner_map (fun _ => by simp [horner]) x q
    rw [liftY, ev_add, h, ih, pow_succ]
    ring

def val (x y : ℝ) (a : Form) :=
  ev x y a.p / ((1+x)^a.i * (1+y)^a.j * a.d)

variable {x y : ℝ}

theorem nonneg (hx : 0 ≤ x) (hy : 0 ≤ y) {a : Form} (ha : good a = true) :
    0 ≤ val x y a := by
  have h : 0 ≤ ev x y a.p :=
    horner_nonneg (fun _ h => horner_nonneg
      (fun i hi => Int.cast_nonneg (of_decide_eq_true hi)) hy _ h) hx _ ha
  exact div_nonneg h (by positivity)

theorem val_mul (x y : ℝ) (a b : Form) :
    val x y (a*b) = val x y a * val x y b := by
  change ev x y (mul a.p b.p) / ((1+x)^(a.i+b.i) * (1+y)^(a.j+b.j) *
    ((a.d*b.d : ℕ) : ℝ)) = _
  rw [ev_mul, pow_add, pow_add, Nat.cast_mul, val, val, div_mul_div_comm]
  congr 1
  ring

private theorem raise_den (x y : ℝ) (a b : Form) :
    (1+x)^a.i * (1+y)^a.j * (a.d : ℝ) *
      (b.d * ((1+x)^(b.i-a.i) * (1+y)^(b.j-a.j))) =
    (1+x)^max a.i b.i * (1+y)^max a.j b.j * ((a.d*b.d : ℕ) : ℝ) := by
  rw [Nat.cast_mul, show max a.i b.i = a.i + (b.i-a.i) by omega,
    show max a.j b.j = a.j + (b.j-a.j) by omega, pow_add, pow_add]
  ring

theorem val_add (hx : 0 ≤ x) (hy : 0 ≤ y) (a b : Form) :
    val x y (a+b) = val x y a + val x y b := by
  have lift (c d : Form) :
      ev x y (scale d.d (liftX (d.i-c.i) (liftY (d.j-c.j) c.p))) /
        ((1+x)^max c.i d.i * (1+y)^max c.j d.j * ((c.d*d.d : ℕ) : ℝ)) =
        val x y c := by
    have := d.hd
    rw [ev_scale, ev_liftX, ev_liftY, Int.cast_natCast, ← raise_den, val]
    rw [← mul_assoc ((1+x)^(d.i-c.i)), ← mul_assoc, mul_comm _ (ev x y c.p)]
    apply mul_div_mul_right; positivity
  change ev x y (add _ _) / ((1+x)^max a.i b.i * (1+y)^max a.j b.j *
    ((a.d*b.d : ℕ) : ℝ)) = _
  rw [ev_add, add_div, lift, max_comm a.i, max_comm a.j, Nat.mul_comm a.d, lift]

theorem val_sub (hx : 0 ≤ x) (hy : 0 ≤ y) (a b : Form) :
    val x y (a-b) = val x y a - val x y b := by
  have neg : val x y (-b) = -val x y b := by
    change ev x y (scale (-1) b.p) / ((1+x)^b.i * (1+y)^b.j * b.d) = _
    rw [ev_scale, val]
    simp [neg_div]
  exact (val_add hx hy a (-b)).trans (by rw [neg, sub_eq_add_neg])

theorem val_nat (x y : ℝ) (n : ℕ) : val x y (n : Form) = n := by
  change val x y (C n 1) = _
  simp [val, C, ev, horner]

theorem val_C (x y : ℝ) (n d : ℕ) (hd : 0 < d) :
    val x y (C n d hd) = (n : ℝ)/d := by simp [val, C, ev, horner]

private theorem coordinate {v : ℝ} {l h d : ℕ} (hd : 0 < d)
    (hl : (l : ℝ)/d ≤ v) (hh : v < (h : ℝ)/d) :
    ∃ t : ℝ, 0 ≤ t ∧ ((l : ℝ)+t*h)/((1+t)*d) = v := by
  have hd' : (0 : ℝ) < d := by positivity
  have hp := sub_pos.mpr ((lt_div_iff₀ hd').mp hh)
  have hn := sub_nonneg.mpr ((div_le_iff₀ hd').mp hl)
  let t := (v*d-l)/(h-v*d)
  have ht : 0 ≤ t := div_nonneg hn hp.le
  refine ⟨t, ht, (div_eq_iff (by positivity : (1+t)*(d : ℝ) ≠ 0)).mpr ?_⟩
  have he : t*(h-v*d) = v*d-l := div_mul_cancel₀ _ hp.ne'
  linarith only [he]

theorem coordX (y : ℝ) {v : ℝ} {l h d : ℕ} (hd : 0 < d)
    (hl : (l : ℝ)/d ≤ v) (hh : v < (h : ℝ)/d) :
    ∃ x : ℝ, 0 ≤ x ∧ val x y (X l h d hd) = v := by
  obtain ⟨x, hx, he⟩ := coordinate hd hl hh
  exact ⟨x, hx, by simpa [val, X, ev, horner] using he⟩

theorem coordY {b : ℝ} {l h d : ℕ} (hd : 0 < d)
    (hl : (l : ℝ)/d ≤ b) (hh : b < (h : ℝ)/d) :
    ∃ y : ℝ, 0 ≤ y ∧ ∀ x, val x y (Y l h d hd) = b := by
  obtain ⟨y, hy, he⟩ := coordinate hd hl hh
  exact ⟨y, hy, fun x => by simpa [val, Y, ev, horner] using he⟩

end
end Weight.FreeScalar.Box
