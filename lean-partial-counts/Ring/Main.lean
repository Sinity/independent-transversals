import ExactRows
import Ring.Cycle
import Ring.Fibre

/-!
# The split ring

Every row of the ring consists of two halves of mass one, with any number of labels and any weights.
The upper half of a row is in complete conflict with the lower half of the next row.
There are no other conflicts.
-/

open Finset

namespace Ring

open ExactRows

variable {V : Type} [Fintype V] {n : ℕ} [NeZero n]

/-- `G` is a ring of `n` rows with halves given by `up`. -/
structure IsRing (G : System V n) (up : V → Bool) : Prop where
  mass (i : Fin n) (b : Bool) : ∑ x, (if G.row x = i ∧ up x = b then G.w x else 0) = 1
  edge (x y : V) : G.edge x y ↔ (up x = true ∧ up y = false ∧ G.row y = G.row x + 1) ∨
    (up y = true ∧ up x = false ∧ G.row x = G.row y + 1)

/-- The sum over all legal sets, of any size, with weight `t` for each unit of mass. -/
noncomputable def Q (G : System V n) (t : ℝ) : ℝ :=
  open scoped Classical in
  ∑ s ∈ univ.filter fun s : Finset V ↦ (s : Set V).Pairwise G.ok, ∏ x ∈ s, t * G.w x

/-- The same sum over the sets that leave row `i` empty. -/
noncomputable def vacant (G : System V n) (i : Fin n) (t : ℝ) : ℝ :=
  open scoped Classical in
  ∑ s ∈ univ.filter fun s : Finset V ↦ (s : Set V).Pairwise G.ok ∧ ∀ x ∈ s, G.row x ≠ i,
    ∏ x ∈ s, t * G.w x

/-- Places are numbered around the ring, starting with the lower half of row `i`. -/
def place (G : System V n) (up : V → Bool) (i : Fin n) (x : V) : ℕ :=
  2 * (G.row x - i).val + if up x then 1 else 0

variable {G : System V n} {up : V → Bool}

omit [NeZero n] in
/-- A ring has at least two rows. -/
lemma IsRing.two_le [NeZero n] (h : IsRing G up) : 2 ≤ n := by
  by_contra hn
  obtain rfl : n = 1 := by have := NeZero.ne n; omega
  have key (b : Bool) : ∃ x, up x = b := by
    by_contra! hb
    have := h.mass 0 b
    rw [sum_eq_zero fun x _ ↦ by simp [hb x]] at this
    norm_num at this
  obtain ⟨x, hx⟩ := key true
  obtain ⟨y, hy⟩ := key false
  exact G.cross ((h.edge x y).mpr (.inl ⟨hx, hy, Subsingleton.elim _ _⟩)) (Subsingleton.elim _ _)

omit [NeZero n] in
lemma place_lt (i : Fin n) (x : V) : place G up i x < 2 * n := by
  have := (G.row x - i).isLt
  rw [place]
  split_ifs <;> omega

/-- Two places on the cycle are equal or neighbours. -/
def Near (m a b : ℕ) : Prop :=
  a = b ∨ a + 1 = b ∨ b + 1 = a ∨ (a = 0 ∧ b = m - 1) ∨ (b = 0 ∧ a = m - 1)

lemma val_succ (hn : 2 ≤ n) (a : Fin n) :
    (a + 1).val = if a.val + 1 = n then 0 else a.val + 1 := by
  rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1 < n by omega)]
  have := a.isLt
  split_ifs with h
  · rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

/-- Compatibility in the ring. -/
lemma ok_iff (h : IsRing G up) (i : Fin n) (x y : V) :
    G.ok x y ↔ ¬ Near (2 * n) (place G up i x) (place G up i y) := by
  have hn := h.two_le
  have e1 : G.row x = G.row y ↔ (G.row x - i).val = (G.row y - i).val := by
    rw [← Fin.ext_iff, sub_left_inj]
  have e2 (x y : V) : G.row y = G.row x + 1 ↔
      (G.row y - i).val = if (G.row x - i).val + 1 = n then 0 else (G.row x - i).val + 1 := by
    rw [← val_succ hn, ← Fin.ext_iff, sub_add_eq_add_sub, sub_left_inj]
  rw [System.ok, h.edge, Ne, e1, e2 x y, e2 y x, Near, place, place]
  have := (G.row x - i).isLt
  have := (G.row y - i).isLt
  generalize (G.row x - i).val = a at *
  generalize (G.row y - i).val = b at *
  cases up x <;> cases up y <;> simp <;> (try split_ifs) <;> omega

lemma mass_place (h : IsRing G up) (i : Fin n) {j : ℕ} (hj : j < 2 * n) :
    ∑ x with place G up i x = j, G.w x = 1 := by
  rw [← h.mass (⟨j / 2, by omega⟩ + i) (decide (j % 2 = 1)), sum_filter]
  refine sum_congr rfl fun x _ ↦ if_congr ?_ rfl rfl
  rw [← sub_eq_iff_eq_add, Fin.ext_iff, place]
  cases up x <;> simp <;> omega

/-- Legal sets are the sets with distinct places that are not neighbours on the cycle. -/
lemma legal_iff [DecidableEq V] (h : IsRing G up) (i : Fin n) (s : Finset V) :
    (s : Set V).Pairwise G.ok ↔
      Set.InjOn (place G up i) (s : Set V) ∧ s.image (place G up i) ∈ cycle (2 * n) := by
  have hn := h.two_le
  constructor
  · intro hs
    have key (x) (hx : x ∈ s) (y) (hy : y ∈ s)
        (e : Near (2 * n) (place G up i x) (place G up i y)) : x = y := by
      by_contra hxy
      exact (ok_iff h i x y).mp (hs hx hy hxy) e
    refine ⟨fun x hx y hy e ↦ key x hx y hy (.inl e), ?_⟩
    simp only [mem_cycle, mem_path, mem_image]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rintro _ ⟨x, -, rfl⟩
      exact place_lt i x
    · rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, e⟩
      have := key x hx y hy (.inr (.inl e.symm))
      subst this
      omega
    · rintro ⟨⟨x, hx, e⟩, y, hy, e'⟩
      have := key x hx y hy (.inr (.inr (.inr (.inl ⟨e, e'⟩))))
      subst this
      omega
  · rintro ⟨h1, h2⟩ x hx y hy hxy
    simp only [mem_cycle, mem_path] at h2
    obtain ⟨⟨-, h2⟩, h3⟩ := h2
    have mx := mem_image_of_mem (place G up i) hx
    have my := mem_image_of_mem (place G up i) hy
    rw [ok_iff h i]
    rintro (e | e | e | ⟨e, e'⟩ | ⟨e, e'⟩)
    · exact hxy (h1 hx hy e)
    · exact h2 _ mx (e ▸ my)
    · exact h2 _ my (e ▸ mx)
    · exact h3 ⟨e ▸ mx, e' ▸ my⟩
    · exact h3 ⟨e ▸ my, e' ▸ mx⟩

/-- **Every size.** In a ring the legal sets on exactly `k` rows have total weight
`2n / (2n - k) * binom (2n - k) k`. -/
theorem T_eq [DecidableEq V] (h : IsRing G up) {k : ℕ} (hk : k ≤ n) :
    G.T k = System.ringValue n k := by
  classical
  have hn := h.two_le
  rw [System.T, sum_places (place G up 0) G.w ((cycle (2 * n)).filter (#· = k)) _ 1 ?_ ?_]
  · simp only [one_pow, sum_const, nsmul_eq_mul, mul_one]
    obtain ⟨m, hm⟩ : ∃ m, 2 * n = m + 3 := ⟨2 * n - 3, by omega⟩
    have hmr : 2 * (n : ℝ) = m + 3 := by exact_mod_cast hm
    rw [System.ringValue, hm, hmr]
    rcases k with _ | k
    · rw [card_cycle_zero]
      simp
      field_simp
    · rw [card_cycle, show m + 3 - (k + 1) = (m + 1 - k) + 1 by omega,
        show m + 2 - k = (m + 1 - k) + 1 by omega]
      have h1 := Nat.add_one_mul_choose_eq (m + 1 - k) k
      have h2 : ((m + 1 - k : ℕ) : ℝ) = m + 1 - k := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      have h3 : ((m + 1 - k : ℕ) + 1 : ℝ) * ((m + 1 - k).choose k : ℝ) =
          (((m + 1 - k) + 1).choose (k + 1) : ℕ) * (k + 1 : ℝ) := by exact_mod_cast h1
      rw [h2] at h3
      have h4 : (m : ℝ) + 3 - ((k + 1 : ℕ) : ℝ) ≠ 0 := by
        have : (k : ℝ) + 1 ≤ m + 1 := by exact_mod_cast (show k + 1 ≤ m + 1 by omega)
        push_cast
        intro e
        linarith
      push_cast at h4 ⊢
      field_simp
      linear_combination h3
  · intro s
    rw [G.memS, legal_iff h 0, mem_filter]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h2, h3, by rw [card_image_of_injOn h2, h1]⟩
    · rintro ⟨h2, h3, h1⟩
      exact ⟨by rwa [card_image_of_injOn h2] at h1, h2, h3⟩
  · intro A hA j hj
    exact mass_place h 0 ((mem_path.mp (mem_cycle.mp (mem_filter.mp hA).1).1).1 j hj)

/-- `r` stands for `(1 + √(1 + 4t)) / 2`. -/
theorem Q_eq (h : IsRing G up) {r t : ℝ} (hr : r ^ 2 = r + t) :
    Q G t = r ^ (2 * n) + (r - 1) ^ (2 * n) := by
  classical
  have hn := h.two_le
  rw [Q, sum_places (place G up 0) (fun x ↦ t * G.w x) (cycle (2 * n)) _ t ?_ ?_]
  · obtain ⟨m, hm⟩ : ∃ m, 2 * n = m + 3 := ⟨2 * n - 3, by omega⟩
    rw [hm, weight_cycle (b := 1 - r) hr (by linear_combination hr) (by ring), ← hm,
      ← neg_sub r 1, (even_two_mul n).neg_pow]
  · intro s
    rw [mem_filter, and_iff_right (mem_univ s), legal_iff h 0]
  · intro A hA j hj
    rw [← mul_sum, mass_place h 0 ((mem_path.mp (mem_cycle.mp hA).1).1 j hj), mul_one]

/-- Every row is empty with the same weight. -/
theorem vacant_eq (h : IsRing G up) (i : Fin n) {r t : ℝ} (hr : r ^ 2 = r + t) :
    (2 * r - 1) * vacant G i t = r ^ (2 * n) - (r - 1) ^ (2 * n) := by
  classical
  have hn := h.two_le
  have row (x : V) : G.row x = i ↔ place G up i x = 0 ∨ place G up i x = 1 := by
    rw [← sub_eq_zero, Fin.ext_iff, place, Fin.val_zero]
    cases up x <;> simp
  have key : vacant G i t = ∑ s ∈ path (2 * n - 2), t ^ #s := by
    rw [vacant, sum_places (place G up i) (fun x ↦ t * G.w x)
      ((cycle (2 * n - 2 + 2)).filter fun s ↦ 0 ∉ s ∧ 1 ∉ s) _ t, cycle_empty]
    · exact sum_congr rfl fun s _ ↦ by rw [card_image_of_injective _ (add_left_injective 2)]
    · intro s
      rw [show 2 * n - 2 + 2 = 2 * n by omega, mem_filter, and_iff_right (mem_univ s),
        legal_iff h i, mem_filter, and_assoc]
      refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
      simp only [Ne, row, not_or, mem_image, not_exists, not_and]
      exact ⟨fun h ↦ ⟨fun x hx ↦ (h x hx).1, fun x hx ↦ (h x hx).2⟩,
        fun h x hx ↦ ⟨h.1 x hx, h.2 x hx⟩⟩
    · intro A hA j hj
      have := (mem_path.mp (mem_cycle.mp (mem_filter.mp hA).1).1).1 j hj
      rw [← mul_sum, mass_place h i (by omega), mul_one]
  have := weight_path (a := r) (b := 1 - r) hr (by linear_combination hr) (by ring) (2 * n - 2)
  rw [← key, show 2 * n - 2 + 2 = 2 * n by omega, ← neg_sub r 1, (even_two_mul n).neg_pow] at this
  linear_combination this

end Ring
