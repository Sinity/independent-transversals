module

public import FewRows.Eight.Data.Chunks

/-! Assemble a CheckedPiece from independent runs, capacities and signs. -/

@[expose] public section

namespace FewRows

namespace Chunks

theorem blank_eq_zero (r : T) : blank r = r.zero := by
  induction r with
  | leaf => rfl
  | node l r hl hr => simp [blank, Table.zero, hl, hr]

variable {fmt : Format} {keys : T} {l r : List Group} {i j a b : Nat}

/-- Combine the marked projections with an explicit check on the second offset. -/
theorem chargeJoin {u v : T}
    (h : fmt.addKeys keys 0 (markedAll l i) (blank keys) = some u)
    (k : fmt.addKeys keys 0 (markedAll r j) (blank keys) = some v)
    (e : Nat.beq (i + l.length) j = true) :
    fmt.addKeys keys 0 (markedAll (l ++ r) i) (blank keys) = some (plus v u) := by
  rw [marked_append, Nat.eq_of_beq_eq_true e]
  exact keys_append h k

theorem chargeLoad (h : extraLoad (markedAll l i) = a)
    (k : extraLoad (markedAll r j) = b) (e : Nat.beq (i + l.length) j = true) :
    extraLoad (markedAll (l ++ r) i) = a + b := by
  rw [marked_append, Nat.eq_of_beq_eq_true e, ← h, ← k]
  simp only [extraLoad, List.map_append, List.sum_append]

theorem groupLoad (h : loads 8 l = a) (k : loads 8 r = b) : loads 8 (l ++ r) = a + b := by
  rw [← h, ← k]
  simp only [loads, List.map_append, List.sum_append]

theorem validJoin {p : Group → Bool} (h : l.all p = true) (k : r.all p = true) :
    (l ++ r).all p = true := by rw [List.all_append, h, k]; rfl

/-- Subtrees for splitting expensive sign checks, also on an unbalanced tree. -/
def left : T → T
  | .leaf n => .leaf n
  | .node x _ => x

def right : T → T
  | .leaf n => .leaf n
  | .node _ y => y

theorem signJoin {t : T} (h : fmt.nonneg (left t) = true) (k : fmt.nonneg (right t) = true) :
    fmt.nonneg t = true := by
  cases t with
  | leaf => exact h
  | node => exact Bool.and_eq_true_iff.mpr ⟨h, k⟩

def checked {K s : Nat} {e : List Extra} {start final : T} {perm : Table Relabel}
    (good : fmt.Good 8 K perm) (seed : fmt.addKeys keys s e (blank keys) = some start)
    (run : fmt.run perm keys s l start = some final) (initial : extraLoad e = a)
    (weight : loads 8 l = b) (cap : a + b < 2 ^ fmt.bits) (sign : fmt.nonneg final = true) :
    CheckedPiece 8 K s e l where
  format := fmt
  keys := keys
  result := final
  steps := by
    rw [blank_eq_zero] at seed
    exact PatternSteps.of_runs good seed run
  capacity := by rw [initial, weight]; exact cap
  nonneg := sign

end Chunks

end FewRows
