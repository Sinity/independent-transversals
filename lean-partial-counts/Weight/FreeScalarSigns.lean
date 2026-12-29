import Weight.FreeScalarBox

/-! # Closed-box consequences of the integer certificates -/

noncomputable section
namespace Weight.FreeScalar
open Box

abbrev lo : ℝ := 2173/10000
abbrev hi : ℝ := 2204/10000

/-- Two budgets indexed by the current and previous baselines. -/
def Budget (a p q X : ℝ) : Prop :=
  (a ≤ 436/1000 ∧ p ≤ 55/100 ∧ q = 9/10 ∧ X = 829/1000) ∨
  (a ≤ 374/1000 ∧ p ≤ 377/1000 ∧ q = 54/100 ∧ X = 983/1000)

/-- Input floor, maximum price per unit mass, output floor. -/
def FloorCase (b M A : ℝ) : Prop :=
  (b = 21/1000 ∧ M = 3857/1000 ∧ A = 21/1000) ∨
  (b = 54/100 ∧ M = 123/100 ∧ A = 29/100) ∨
  (b = 29/100 ∧ M = 155/100 ∧ A = 21/100) ∨
  (b = 21/100 ∧ M = 177/100 ∧ A = 17/100)

namespace Box

variable {x y u b v : ℝ}

theorem pointX (y : ℝ) {l h : ℕ} (hl : (l : ℝ)/1000 ≤ u) (hh : u ≤ (h : ℝ)/1000) :
    ∃ x : ℝ, 0 ≤ x ∧ val x y (axis l h) = u := by
  apply coordX
  · push_cast; linarith
  · push_cast; linarith

theorem pointY {l h : ℕ} (hl : (l : ℝ)/1000 ≤ b) (hh : b ≤ (h : ℝ)/1000) :
    ∃ y : ℝ, 0 ≤ y ∧ ∀ x, val x y (axis' l h) = b := by
  apply coordY
  · push_cast; linarith
  · push_cast; linarith

theorem row_eval (hx : 0 ≤ x) (hy : 0 ≤ y) (B base c m u b : Form) :
    val x y (rowBox B base c m u b) = row lo hi (37/100)
      (val x y B) (val x y base) (val x y c) (val x y m) (val x y u) (val x y b) := by
  simp only [rowBox, row, val_add hx hy, val_mul, val_sub hx hy, val_C, OfNat.ofNat, val_nat]
  rfl

theorem prim_eval (hx : 0 ≤ x) (hy : 0 ≤ y) (s : Bool) (k B q v b : Form) :
    val x y (primBox s k B q v b) =
      prim s lo hi (99/100) (136/100) (4603/1000) (26/1000) (1096/1000) (2603/1000)
        (val x y k) (val x y B) (val x y q) (val x y v) (val x y b) := by
  cases s <;>
    simp only [primBox, prim, pd, pn, pu, Bool.false_eq_true, ite_false, ite_true,
      val_add hx hy, val_mul, val_sub hx hy, val_C, OfNat.ofNat, val_nat] <;> rfl

theorem of_floors {i j m n : ℕ} {hj : 0 < j} {hn : 0 < n}
    (ht : floors (C i j hj) (C m n hn) = true) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    0 ≤ row lo hi (37/100) 1 ((m : ℝ)/n) 0 0 u ((i : ℝ)/j) := by
  have aux {l h : ℕ} (hl : (l : ℝ)/1000 ≤ u) (hh : u ≤ (h : ℝ)/1000)
      (test : good (rowBox (C 1 1) (C m n hn) (C 0 1) (C 0 1) (axis l h) (C i j hj)) =
        true) : 0 ≤ row lo hi (37/100) 1 ((m : ℝ)/n) 0 0 u ((i : ℝ)/j) := by
    obtain ⟨x, hx, he⟩ := pointX 0 hl hh
    simpa only [row_eval hx le_rfl, val_C, he, Nat.cast_zero, Nat.cast_one, div_one]
      using nonneg hx (le_refl 0) test
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp ht
  rcases le_total u (400/1000) with h | h
  · exact aux (by simpa using hu) (by norm_num; linarith) h₁
  · exact aux (by norm_num; linarith) (by simpa using hu') h₂

theorem of_rows {i j m n r s t w U L H : ℕ}
    {hj : 0 < j} {hn : 0 < n} {hs : 0 < s} {hw : 0 < w}
    (ht : rows (C i j hj) (C m n hn) (C r s hs) (C t w hw) U L H = true)
    (hu : 0 ≤ u) (hu' : u ≤ (U : ℝ)/1000) (hb : 21/1000 ≤ b) (hb' : b ≤ 37/100) :
    0 ≤ row lo hi (37/100) ((i : ℝ)/j) ((m : ℝ)/n) ((r : ℝ)/s) ((t : ℝ)/w) u b := by
  have aux {l h : ℕ} (hl : (l : ℝ)/1000 ≤ b) (hh : b ≤ (h : ℝ)/1000)
      (test : good (rowBox (C i j hj) (C m n hn) (C r s hs) (C t w hw)
        (axis 0 U) (axis' l h)) = true) :
      0 ≤ row lo hi (37/100) ((i : ℝ)/j) ((m : ℝ)/n) ((r : ℝ)/s) ((t : ℝ)/w) u b := by
    obtain ⟨y, hy, hey⟩ := pointY hl hh
    obtain ⟨x, hx, hex⟩ := pointX y (l := 0) (by simpa using hu) hu'
    simpa only [row_eval hx hy, val_C, hex, hey] using nonneg hx hy test
  simp only [rows, Bool.and_eq_true] at ht
  rcases le_total b ((L : ℝ)/1000) with h | h
  · exact aux (by norm_num; linarith) h ht.1.1
  rcases le_total b ((H : ℝ)/1000) with h' | h'
  · exact aux h h' ht.1.2
  exact aux h' (by norm_num; linarith) ht.2

def Primary (k B q v b : ℝ) : Prop :=
  ∀ s : Bool, 0 ≤ prim s lo hi (99/100) (136/100) (4603/1000) (26/1000)
    (1096/1000) (2603/1000) k B q v b

theorem of_primary {i m n r t H : ℕ} {hn : 0 < n} {ht : 0 < t}
    (test : primary (C i 1) (C m n hn) (C r t ht) H = true)
    (hv : 0 ≤ v) (hv' : v ≤ 45/100) (hb : 21/1000 ≤ b) (hb' : b ≤ (H : ℝ)/1000) :
    Primary i ((m : ℝ)/n) ((r : ℝ)/t) v b := by
  obtain ⟨y, hy, hey⟩ := pointY (l := 21) (by norm_num; linarith) hb'
  obtain ⟨x, hx, hex⟩ := pointX y (l := 0) (h := 450) (by simpa using hv)
    (by norm_num; linarith)
  intro s
  have h : good (primBox s (C i 1) (C m n hn) (C r t ht) (axis 0 450) (axis' 21 H)) =
      true := by
    cases s
    · exact (Bool.and_eq_true_iff.mp test).1
    · exact (Bool.and_eq_true_iff.mp test).2
  simpa only [prim_eval hx hy, val_C, hex, hey, Nat.cast_one, div_one] using nonneg hx hy h

end Box
end Weight.FreeScalar
