import ExactRows
import Mathlib.Tactic

/-!
# Three rows: an exact formula and the cases of equality

Write `M = 2n` for the total mass, `E` for the directed conflict mass, `S` for the mass of ordered
paths `y - x - z` with `y` and `z` in different rows, and `Δ` for the mass of ordered triangles. Then
`6 T₃ = 8n(n-1)(n-2) - 6(n-2)E + 3S - Δ`.
-/

open Finset

namespace Ring

open ExactRows ExactRows.System

variable {V : Type} [Fintype V] {n : ℕ} (G : System V n)

open scoped Classical in
/-- Indicator of a common row. -/
noncomputable def same (x y : V) : ℝ := if G.row x = G.row y then 1 else 0

open scoped Classical in
/-- Indicator of a conflict. -/
noncomputable def adj (x y : V) : ℝ := if G.edge x y then 1 else 0

/-- Weighted sum over ordered triples. -/
noncomputable def tri (f : V → V → V → ℝ) : ℝ :=
  ∑ x, ∑ y, ∑ z, G.w x * (G.w y * (G.w z * f x y z))

/-- Mass of ordered pairs of neighbours of a label in two different rows. -/
noncomputable def S : ℝ := tri G fun x y z ↦ adj G x y * adj G x z * (1 - same G y z)

/-- Mass of ordered triangles. -/
noncomputable def triangles : ℝ := tri G fun x y z ↦ adj G x y * adj G x z * adj G y z

variable {G}

lemma tri_add (f g : V → V → V → ℝ) :
    tri G (fun x y z ↦ f x y z + g x y z) = tri G f + tri G g := by
  simp only [tri, mul_add, sum_add_distrib]

lemma tri_sub (f g : V → V → V → ℝ) :
    tri G (fun x y z ↦ f x y z - g x y z) = tri G f - tri G g := by
  simp only [tri, mul_sub, sum_sub_distrib]

lemma tri_congr {f g : V → V → V → ℝ} (h : ∀ x y z, f x y z = g x y z) : tri G f = tri G g := by
  simp only [tri, h]

lemma tri_swap (f : V → V → V → ℝ) : tri G (fun x y z ↦ f y x z) = tri G f := by
  rw [tri, sum_comm]
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ sum_congr rfl fun z _ ↦ by ring

lemma tri_swap' (f : V → V → V → ℝ) : tri G (fun x y z ↦ f x z y) = tri G f := by
  rw [tri]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ ↦ sum_congr rfl fun z _ ↦ by ring

lemma same_symm (x y : V) : same G x y = same G y x := by simp only [same, eq_comm]

lemma adj_symm (x y : V) : adj G x y = adj G y x := by
  classical
  have : G.edge x y ↔ G.edge y x := ⟨G.sym, G.sym⟩
  by_cases h : G.edge x y
  · simp [adj, h, this.mp h]
  · simp [adj, h, mt this.mpr h]

lemma sum_same (x : V) : ∑ y, G.w y * same G x y = 2 := by
  classical
  rw [← G.mass (G.row x)]
  refine sum_congr rfl fun y _ ↦ ?_
  simp only [same, mul_ite, mul_one, mul_zero, eq_comm]

lemma sum_adj (x : V) : ∑ y, G.w y * adj G x y = G.load x := by
  classical
  rw [System.load]
  refine sum_congr rfl fun y _ ↦ ?_
  simp only [adj, mul_ite, mul_one, mul_zero]

lemma sum_load : ∑ x, G.w x * G.load x = G.E := rfl

/-- A sum with one free index for each of the two others. -/
lemma tri_star (f g : V → V → ℝ) :
    tri G (fun x y z ↦ f x y * g x z) =
      ∑ x, G.w x * ((∑ y, G.w y * f x y) * ∑ z, G.w z * g x z) := by
  refine sum_congr rfl fun x _ ↦ ?_
  rw [sum_mul_sum, mul_sum]
  refine sum_congr rfl fun y _ ↦ ?_
  rw [mul_sum]
  exact sum_congr rfl fun z _ ↦ by ring

lemma ok_val [DecidableEq V] (x y : V) [Decidable (G.ok x y)] :
    (if G.ok x y then (1 : ℝ) else 0) = 1 - same G x y - adj G x y := by
  classical
  have := fun h : G.edge x y ↦ G.cross h
  by_cases h1 : G.row x = G.row y <;> by_cases h2 : G.edge x y <;>
    simp_all [System.ok, same, adj]

/-- Products of two indicators of common rows and conflicts. -/
lemma pointwise (x y z : V) :
    (1 - same G x y - adj G x y) * (1 - same G x z - adj G x z) * (1 - same G y z - adj G y z) =
      1 - (same G x y + same G x z + same G y z) - (adj G x y + adj G x z + adj G y z)
      + (same G x y * same G x z + same G y x * same G y z + same G z x * same G z y)
      + (same G x y * adj G x z + same G x z * adj G x y + same G y x * adj G y z +
          same G y z * adj G y x + same G z x * adj G z y + same G z y * adj G z x)
      + (adj G x y * adj G x z + adj G y x * adj G y z + adj G z x * adj G z y)
      - same G x y * same G x z
      - (adj G x y * adj G x z * same G y z + adj G y x * adj G y z * same G x z +
          adj G z x * adj G z y * same G x y)
      - adj G x y * adj G x z * adj G y z := by
  classical
  rw [same_symm z x, same_symm z y, same_symm y x, adj_symm z x, adj_symm z y, adj_symm y x]
  have h1 := fun h : G.edge x y ↦ G.cross h
  have h2 := fun h : G.edge x z ↦ G.cross h
  have h3 := fun h : G.edge y z ↦ G.cross h
  by_cases a : G.row x = G.row y <;> by_cases b : G.row x = G.row z <;>
    by_cases c : G.row y = G.row z <;> by_cases d : G.edge x y <;> by_cases e : G.edge x z <;>
    by_cases f : G.edge y z <;> simp_all [same, adj] <;> norm_num

/-- Six times the weight on three rows, as a sum over ordered triples. -/
lemma ordered [DecidableEq V] : 6 * G.T 3 = tri G fun x y z ↦
    (1 - same G x y - adj G x y) * (1 - same G x z - adj G x z) *
      (1 - same G y z - adj G y z) := by
  classical
  set g : Finset V → ℝ := fun s ↦ ∑ y ∈ G.ext s, G.w y with hg
  have h1 := G.step 2
  have h2 := G.mark 1 (fun s _ ↦ g s)
  rw [G.singleton_sum (fun s ↦ ∑ y ∈ G.ext s, G.w y * g (insert y s))] at h2
  have h3 : ∑ s ∈ G.sets (1 + 1), (∏ x ∈ s, G.w x) * ∑ y ∈ s, g s = 2 * (3 * G.T 3) := by
    norm_num at h1
    rw [h1, mul_sum]
    refine sum_congr rfl fun s hs ↦ ?_
    rw [sum_const, (G.memS.mp hs).1, nsmul_eq_mul]
    push_cast
    ring
  rw [h3] at h2
  rw [show 6 * G.T 3 = 2 * (3 * G.T 3) by ring, h2]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [mul_sum, System.ext, sum_filter]
  refine sum_congr rfl fun y _ ↦ ?_
  rw [hg]
  simp only [System.ext, sum_filter, mem_insert, mem_singleton, forall_eq_or_imp, forall_eq,
    ← ok_val]
  by_cases hxy : G.ok x y
  · rw [ite_eq_left hxy, mul_sum, mul_sum]
    refine sum_congr rfl fun z _ ↦ ?_
    by_cases a : G.ok x z <;> by_cases b : G.ok y z <;> simp [a, b, hxy]
  · simp [hxy]

lemma tri_y (h : V → V → V → ℝ) : tri G (fun x y z ↦ h y x z) = tri G h := tri_swap h

lemma tri_z (h : V → V → V → ℝ) : tri G (fun x y z ↦ h z x y) = tri G h := by
  rw [← tri_swap h, ← tri_swap' fun x y z ↦ h y x z]

/-- **The exact weight on three rows.** -/
theorem T_three [DecidableEq V] :
    6 * G.T 3 = 8 * n * (n - 1) * (n - 2) - 6 * (n - 2) * G.E + 3 * S G - triangles G := by
  have M : ∑ x, G.w x = 2 * n := G.total
  have a0 : tri G (fun _ _ _ ↦ 1) = (2 * n) ^ 3 := by
    rw [tri_congr (g := fun x y z ↦ 1 * 1) (by simp), tri_star (fun _ _ ↦ 1) fun _ _ ↦ 1]
    simp only [mul_one, M, ← sum_mul]
    ring
  have a1 : tri G (fun x y _ ↦ same G x y) = 2 * (2 * n) ^ 2 := by
    rw [tri_congr (g := fun x y z ↦ same G x y * 1) (by simp), tri_star (same G) fun _ _ ↦ 1]
    simp only [mul_one, M, sum_same, ← sum_mul]
    ring
  have a2 : tri G (fun x y _ ↦ adj G x y) = G.E * (2 * n) := by
    rw [tri_congr (g := fun x y z ↦ adj G x y * 1) (by simp), tri_star (adj G) fun _ _ ↦ 1]
    simp only [mul_one, M, sum_adj, ← mul_assoc, ← sum_mul, sum_load]
  have a3 : tri G (fun x y z ↦ same G x y * same G x z) = 4 * (2 * n) := by
    rw [tri_star]
    simp only [sum_same, ← sum_mul, M]
    ring
  have a4 : tri G (fun x y z ↦ same G x y * adj G x z) = 2 * G.E := by
    rw [tri_star, ← sum_load, mul_sum]
    exact sum_congr rfl fun x _ ↦ by rw [sum_same, sum_adj]; ring
  have a5 : tri G (fun x y z ↦ adj G x y * adj G x z * same G y z) =
      tri G (fun x y z ↦ adj G x y * adj G x z) - S G := by
    rw [S, ← tri_sub]
    exact tri_congr fun x y z ↦ by ring
  have b1 : tri G (fun x _ z ↦ same G x z) = tri G fun x y _ ↦ same G x y :=
    tri_swap' fun x y _ ↦ same G x y
  have b2 : tri G (fun _ y z ↦ same G y z) = tri G fun x y _ ↦ same G x y :=
    (tri_y fun x _ z ↦ same G x z).trans b1
  have b3 : tri G (fun x _ z ↦ adj G x z) = tri G fun x y _ ↦ adj G x y :=
    tri_swap' fun x y _ ↦ adj G x y
  have b4 : tri G (fun _ y z ↦ adj G y z) = tri G fun x y _ ↦ adj G x y :=
    (tri_y fun x _ z ↦ adj G x z).trans b3
  have c1 : tri G (fun x y z ↦ same G x z * adj G x y) = tri G fun x y z ↦ same G x y * adj G x z :=
    tri_swap' fun x y z ↦ same G x y * adj G x z
  rw [ordered, tri_congr pointwise]
  simp only [tri_add, tri_sub]
  rw [tri_y fun x y z ↦ same G x y * same G x z, tri_z fun x y z ↦ same G x y * same G x z,
    tri_y fun x y z ↦ same G x y * adj G x z, tri_z fun x y z ↦ same G x y * adj G x z,
    tri_y fun x y z ↦ same G x z * adj G x y, tri_z fun x y z ↦ same G x z * adj G x y,
    tri_y fun x y z ↦ adj G x y * adj G x z, tri_z fun x y z ↦ adj G x y * adj G x z,
    tri_y fun x y z ↦ adj G x y * adj G x z * same G y z,
    tri_z fun x y z ↦ adj G x y * adj G x z * same G y z, b1, b2, b3, b4, c1, a0, a1, a2, a3, a4, a5,
    triangles]
  ring

lemma tri_nonneg {f : V → V → V → ℝ} (h : ∀ x y z, 0 ≤ f x y z) : 0 ≤ tri G f :=
  sum_nonneg fun x _ ↦ sum_nonneg fun y _ ↦ sum_nonneg fun z _ ↦
    mul_nonneg (G.pos x) (mul_nonneg (G.pos y) (mul_nonneg (G.pos z) (h x y z)))

lemma adj_nonneg (x y : V) : 0 ≤ adj G x y := by unfold adj; split_ifs <;> norm_num

lemma adj_cases (x y : V) : adj G x y = 0 ∨ adj G x y = 1 := by unfold adj; split_ifs <;> simp

lemma triangles_nonneg : 0 ≤ triangles G := tri_nonneg fun _ _ _ ↦
  mul_nonneg (mul_nonneg (adj_nonneg _ _) (adj_nonneg _ _)) (adj_nonneg _ _)

/-- The two ends of a path in a triangle are in different rows. -/
lemma triangles_le : triangles G ≤ S G := by
  rw [← sub_nonneg, triangles, S, ← tri_sub]
  refine tri_nonneg fun x y z ↦ ?_
  have h : adj G y z ≤ 1 - same G y z := by
    classical
    have := fun h : G.edge y z ↦ G.cross h
    by_cases a : G.row y = G.row z <;> by_cases b : G.edge y z <;> simp_all [same, adj]
  rw [← mul_sub]
  exact mul_nonneg (mul_nonneg (adj_nonneg _ _) (adj_nonneg _ _)) (sub_nonneg.mpr h)

lemma value_three (hn : 3 ≤ n) : 6 * ringValue n 3 = 2 * n * (2 * n - 4) * (2 * n - 5) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  rw [ringValue, show 2 * (m + 3) - 3 = 2 * m + 3 by omega, Nat.cast_choose ℝ (by omega)]
  rw [show 2 * m + 3 - 3 = 2 * m by omega, show (2 * m + 3).factorial =
    (2 * m + 3) * ((2 * m + 2) * ((2 * m + 1) * (2 * m).factorial)) from rfl]
  have : ((2 * m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h : (2 * (m : ℝ) + 3) ≠ 0 := by positivity
  push_cast
  rw [show 2 * ((m : ℝ) + 3) - 3 = 2 * m + 3 by ring, show Nat.factorial 3 = 6 from rfl]
  field_simp
  push_cast
  ring

/-- The excess over the ring. -/
theorem excess [DecidableEq V] (hn : 3 ≤ n) :
    G.T 3 - ringValue n 3 = (n - 2) * (2 * n - G.E) + S G / 2 - triangles G / 6 := by
  have h1 := T_three (G := G)
  have h2 := value_three hn
  linear_combination h1 / 6 - h2 / 6

/-- Quantitative form of the bound for three rows. -/
theorem excess_ge [DecidableEq V] (hn : 3 ≤ n) :
    ringValue n 3 + (n - 2) * (2 * n - G.E) + S G / 3 ≤ G.T 3 := by
  linarith [excess (G := G) hn, triangles_le (G := G)]

lemma E_le (hd : ∀ x, G.load x ≤ 1) : G.E ≤ 2 * n := by
  rw [← G.total]
  exact sum_le_sum fun x _ ↦ by simpa using mul_le_mul_of_nonneg_left (hd x) (G.pos x)

lemma E_eq_iff (hd : ∀ x, G.load x ≤ 1) : G.E = 2 * n ↔ ∀ x, 0 < G.w x → G.load x = 1 := by
  rw [← G.total, System.E, sum_eq_sum_iff_of_le fun x _ ↦ by
    simpa using mul_le_mul_of_nonneg_left (hd x) (G.pos x)]
  refine ⟨fun h x hx ↦ ?_, fun h x _ ↦ ?_⟩
  · have := h x (mem_univ x)
    exact mul_left_cancel₀ hx.ne' (by rw [this, mul_one])
  · rcases (G.pos x).eq_or_lt with h0 | h0
    · rw [← h0, zero_mul]
    · rw [h x h0, mul_one]

lemma S_eq_zero_iff : S G = 0 ↔ ∀ x y z, 0 < G.w x → 0 < G.w y → 0 < G.w z →
    G.edge x y → G.edge x z → G.row y = G.row z := by
  classical
  have nn (x y z : V) : 0 ≤ G.w x * (G.w y * (G.w z *
      (adj G x y * adj G x z * (1 - same G y z)))) := by
    refine mul_nonneg (G.pos x) (mul_nonneg (G.pos y) (mul_nonneg (G.pos z)
      (mul_nonneg (mul_nonneg (adj_nonneg _ _) (adj_nonneg _ _)) ?_)))
    unfold same
    split_ifs <;> norm_num
  rw [S, tri, sum_eq_zero_iff_of_nonneg fun x _ ↦ sum_nonneg fun y _ ↦ sum_nonneg fun z _ ↦ nn x y z]
  constructor
  · intro h x y z hx hy hz h1 h2
    have h3 := (sum_eq_zero_iff_of_nonneg fun y _ ↦ sum_nonneg fun z _ ↦ nn x y z).mp
      (h x (mem_univ x)) y (mem_univ y)
    have h4 := (sum_eq_zero_iff_of_nonneg fun z _ ↦ nn x y z).mp h3 z (mem_univ z)
    by_contra h5
    simp [adj, same, h1, h2, h5, hx.ne', hy.ne', hz.ne'] at h4
  · intro h x _
    refine sum_eq_zero fun y _ ↦ sum_eq_zero fun z _ ↦ ?_
    by_contra h0
    simp only [mul_eq_zero, not_or] at h0
    obtain ⟨hx, hy, hz, ⟨h1, h2⟩, h3⟩ := h0
    have h1 : G.edge x y := by by_contra e; exact h1 (by simp [adj, e])
    have h2 : G.edge x z := by by_contra e; exact h2 (by simp [adj, e])
    refine h3 ?_
    rw [same, ite_eq_left (h x y z ((G.pos x).lt_of_ne' hx) ((G.pos y).lt_of_ne' hy)
      ((G.pos z).lt_of_ne' hz) h1 h2), sub_self]

/-- Equality, from a bound for the total conflict mass only. -/
theorem three_eq_average [DecidableEq V] (hn : 3 ≤ n) (hE : G.E ≤ 2 * n) :
    G.T 3 = ringValue n 3 ↔ G.E = 2 * n ∧ S G = 0 := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 := excess (G := G) hn
  have h2 := triangles_le (G := G)
  have h3 := triangles_nonneg (G := G)
  constructor
  · intro h
    have h5 : 0 ≤ ((n : ℝ) - 2) * (2 * n - G.E) := mul_nonneg (by linarith) (by linarith)
    have h7 : ((n : ℝ) - 2) * (2 * n - G.E) = 0 := by linarith
    rcases mul_eq_zero.mp h7 with h8 | h8
    · linarith
    · exact ⟨by linarith, by linarith⟩
  · rintro ⟨h5, h6⟩
    rw [h5, h6, sub_self, mul_zero] at h1
    linarith

/-- **Equality for three rows.** Every label meets conflict mass one, all of it in one row. -/
theorem three_eq_iff [DecidableEq V] (hn : 3 ≤ n) (hd : ∀ x, G.load x ≤ 1) :
    G.T 3 = ringValue n 3 ↔ (∀ x, 0 < G.w x → G.load x = 1) ∧
      ∀ x y z, 0 < G.w x → 0 < G.w y → 0 < G.w z → G.edge x y → G.edge x z →
        G.row y = G.row z := by
  rw [← E_eq_iff hd, ← S_eq_zero_iff]
  exact three_eq_average hn (E_le hd)

end Ring
