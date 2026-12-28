import FourRows.Main

/-! Two finite tables for rows of two: link counts, and saturated graphs with a triangle. -/

namespace FourRows

open Finset

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem small_fin : ∀ u v w x y z : Fin 5,
    u.val + v.val + w.val ≤ 4 → u.val + y.val + z.val ≤ 4 → v.val + z.val + x.val ≤ 4 →
    w.val + y.val + x.val ≤ 4 → 6 ≤ u.val + x.val + v.val + y.val + w.val + z.val →
    ∀ a b c g : Fin 3, g.val + c.val ≤ u.val → b.val + a.val ≤ x.val → g.val + b.val ≤ v.val →
      c.val + a.val ≤ y.val → c.val + b.val ≤ w.val → g.val + a.val ≤ z.val →
    (u.val + x.val + v.val + y.val + w.val + z.val = 8 → a.val + b.val + c.val + g.val = 0) →
    20 * (u.val + x.val + v.val + y.val + w.val + z.val) ≤ 118 +
      3 * (u.val * x.val + v.val * y.val + w.val * z.val + 2 * (a.val + b.val + c.val + g.val)
        + (f (u.val - (g.val + c.val)) + f (x.val - (b.val + a.val)) + f (v.val - (g.val + b.val))
          + f (y.val - (c.val + a.val)) + f (w.val - (c.val + b.val)) + f (z.val - (g.val + a.val))
          - 2 * (8 - (u.val + x.val + v.val + y.val + w.val + z.val)))) := by
  decide +kernel

/-! A graph with two vertices per row is packed in one number: bit `8 (2 i + a) + (2 j + b)` says
whether `(i, a)` and `(j, b)` are adjacent. All quantities below are natural numbers so that the
kernel evaluates them with binary arithmetic. -/

def bt (N i j a b : ℕ) : ℕ := (N >>> (16 * i + 8 * a + 2 * j + b)) % 2
def dg (N i j a : ℕ) : ℕ := bt N i j a 0 + bt N i j a 1
def nn (N i j : ℕ) : ℕ := dg N i j 0 + dg N i j 1
def ww (N i j k : ℕ) : ℕ := dg N i j 0 * dg N i k 0 + dg N i j 1 * dg N i k 1
def tt (N i j k a b : ℕ) : ℕ :=
  bt N i j a b * (bt N i k a 0 * bt N j k b 0 + bt N i k a 1 * bt N j k b 1)
def tr (N i j k : ℕ) : ℕ := tt N i j k 0 0 + tt N i j k 0 1 + tt N i j k 1 0 + tt N i j k 1 1
def pp (N o u v y : ℕ) : ℕ :=
  bt N u v 0 0 * (dg N u o 0 * dg N v y 0) + bt N u v 0 1 * (dg N u o 0 * dg N v y 1)
  + bt N u v 1 0 * (dg N u o 1 * dg N v y 0) + bt N u v 1 1 * (dg N u o 1 * dg N v y 1)

def trs (N : ℕ) : ℕ := tr N 0 1 2 + tr N 0 1 3 + tr N 0 2 3 + tr N 1 2 3
def wws (N : ℕ) : ℕ := (ww N 0 1 2 + ww N 0 1 3 + ww N 0 2 3)
  + (ww N 1 0 2 + ww N 1 0 3 + ww N 1 2 3) + (ww N 2 0 1 + ww N 2 0 3 + ww N 2 1 3)
  + (ww N 3 0 1 + ww N 3 0 2 + ww N 3 1 2)
def pps (N : ℕ) : ℕ := pp N 2 0 1 3 + pp N 3 0 1 2 + pp N 1 0 2 3 + pp N 3 0 2 1
  + pp N 1 0 3 2 + pp N 2 0 3 1 + pp N 0 1 2 3 + pp N 3 1 2 0 + pp N 0 1 3 2 + pp N 2 1 3 0
  + pp N 0 2 3 1 + pp N 1 2 3 0
def mm (N : ℕ) : ℕ := nn N 0 1 * nn N 2 3 + nn N 0 2 * nn N 1 3 + nn N 0 3 * nn N 1 2

/-- `14 ≤ m + 2 k - 4 t - h`. -/
def good (N : ℕ) : Bool := Nat.ble (14 + 4 * trs N + pps N) (mm N + 2 * wws N)

/-- The neighbour sets of size two avoiding one row. -/
def masks : ℕ → List ℕ
  | 0 => [12, 20, 36, 68, 132, 24, 40, 72, 136, 48, 80, 144, 96, 160, 192]
  | 1 => [3, 17, 33, 65, 129, 18, 34, 66, 130, 48, 80, 144, 96, 160, 192]
  | 2 => [3, 5, 9, 65, 129, 6, 10, 66, 130, 12, 68, 132, 72, 136, 192]
  | _ => [3, 5, 9, 17, 33, 6, 10, 18, 34, 12, 20, 36, 24, 40, 48]

/-- The earlier neighbours of vertex `u`, read from the sets packed in `N`. -/
def low (N u : ℕ) : ℕ → ℕ
  | 0 => 0
  | v + 1 => low N u v + ((N >>> (8 * v + u)) % 2) * 2 ^ v

/-- Evaluate `n` before passing it on. The kernel would otherwise copy the unevaluated term. -/
def force (n : ℕ) (g : ℕ → Bool) : Bool :=
  match n with
  | 0 => g 0
  | k + 1 => g (k + 1)

theorem force_eq (n : ℕ) (g : ℕ → Bool) : force n g = g n := by cases n <;> rfl

/-- The 32 possible triangles, as sets of vertices. -/
def corners : List ℕ :=
  [21, 37, 25, 41, 22, 38, 26, 42, 69, 133, 73, 137, 70, 134, 74, 138, 81, 145, 97, 161, 82, 146, 98, 162, 84, 148, 100, 164, 88, 152, 104, 168]

/-- In a graph of degree two with triangle `t`, a vertex of `t` sees the other two and a vertex
outside `t` sees none of them. -/
def allowed (t u m : ℕ) : Bool :=
  if (t >>> u) % 2 = 1 then Nat.beq (m + 2 ^ u) t else Nat.beq (Nat.land m t) 0

/-- Every way to add the neighbour sets of the remaining vertices is good. -/
def scan (t : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, N => good N
  | r + 1, u, N => force (low N u u) fun c => (masks (u / 2)).all fun m =>
      !(allowed t u m) || !(Nat.beq (m % 2 ^ u) c) ||
        force (N + m * 2 ^ (8 * u)) fun K => force (u + 1) fun v => scan t r v K

theorem scan_all : ∀ t ∈ corners, scan t 8 0 0 = true := by
  decide +kernel

end FourRows
