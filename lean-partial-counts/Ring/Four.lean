import Ring.Structure

/-!
# Four rows

`24 T₄ ≥ 24 R(n,4) + c (2n - E) + (16n - 69) S` for `n ≥ 5` rows with loads at most one.
-/

open Finset

namespace Ring

open ExactRows ExactRows.System

variable {V : Type} [Fintype V] {n : ℕ} {G : System V n}

/-- Different rows. -/
noncomputable def dif (G : System V n) (x y : V) : ℝ := 1 - same G x y

/-- Compatible labels. -/
noncomputable def com (G : System V n) (x y : V) : ℝ := 1 - same G x y - adj G x y

/-- Weighted sum over ordered quadruples. -/
noncomputable def quad (G : System V n) (f : V → V → V → V → ℝ) : ℝ :=
  tri G fun x y z ↦ ∑ u, G.w u * f x y z u

lemma quad_add (f g : V → V → V → V → ℝ) :
    quad G (fun x y z u ↦ f x y z u + g x y z u) = quad G f + quad G g := by
  simp only [quad, mul_add, sum_add_distrib, tri_add]

lemma quad_sub (f g : V → V → V → V → ℝ) :
    quad G (fun x y z u ↦ f x y z u - g x y z u) = quad G f - quad G g := by
  simp only [quad, mul_sub, sum_sub_distrib, tri_sub]

lemma tri_mono {f g : V → V → V → ℝ} (h : ∀ x y z, f x y z ≤ g x y z) : tri G f ≤ tri G g := by
  rw [← sub_nonneg, ← tri_sub]
  exact tri_nonneg fun x y z ↦ sub_nonneg.mpr (h x y z)

lemma quad_mono {f g : V → V → V → V → ℝ} (h : ∀ x y z u, f x y z u ≤ g x y z u) :
    quad G f ≤ quad G g :=
  tri_mono fun x y z ↦ sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_left (h x y z u) (G.pos u)

lemma quad_congr {f g : V → V → V → V → ℝ} (h : ∀ x y z u, f x y z u = g x y z u) :
    quad G f = quad G g := by simp only [quad, h]

lemma quad_12 (f : V → V → V → V → ℝ) : quad G (fun x y z u ↦ f y x z u) = quad G f :=
  tri_swap fun x y z ↦ ∑ u, G.w u * f x y z u

lemma quad_23 (f : V → V → V → V → ℝ) : quad G (fun x y z u ↦ f x z y u) = quad G f :=
  tri_swap' fun x y z ↦ ∑ u, G.w u * f x y z u

lemma quad_34 (f : V → V → V → V → ℝ) : quad G (fun x y z u ↦ f x y u z) = quad G f := by
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun z _ ↦ sum_congr rfl fun u _ ↦ by ring

/-- Sum out the last label. -/
lemma quad_last (g : V → V → V → ℝ) (h : V → V → V → V → ℝ) :
    quad G (fun x y z u ↦ g x y z * h x y z u) =
      tri G fun x y z ↦ g x y z * ∑ u, G.w u * h x y z u := by
  refine tri_congr fun x y z ↦ ?_
  rw [mul_sum]
  exact sum_congr rfl fun u _ ↦ by ring

lemma com_symm (x y : V) : com G x y = com G y x := by rw [com, com, same_symm, adj_symm]

lemma dif_symm (x y : V) : dif G x y = dif G y x := by rw [dif, dif, same_symm]

lemma peel [DecidableEq V] (k : ℕ) (g : Finset V → ℝ) :
    ((k : ℝ) + 1) * ∑ s ∈ G.sets (k + 1), (∏ x ∈ s, G.w x) * g s =
      ∑ s ∈ G.sets k, (∏ x ∈ s, G.w x) * ∑ y ∈ G.ext s, G.w y * g (insert y s) := by
  rw [← G.mark k fun s _ ↦ g s, mul_sum]
  refine sum_congr rfl fun s hs ↦ ?_
  rw [sum_const, (G.memS.mp hs).1, nsmul_eq_mul]
  push_cast
  ring

/-- `24 T₄` as a sum over ordered quadruples. -/
lemma ordered_four [DecidableEq V] : 24 * G.T 4 = quad G fun x y z u ↦
    com G x y * com G x z * com G y z * (com G x u * com G y u * com G z u) := by
  classical
  have h4 := peel (G := G) 3 fun _ ↦ 1
  have h3 := peel (G := G) 2 fun s ↦ ∑ y ∈ G.ext s, G.w y * 1
  have h2 := peel (G := G) 1 fun s ↦ ∑ z ∈ G.ext s, G.w z *
    ∑ y ∈ G.ext (insert z s), G.w y * 1
  rw [G.singleton_sum fun s ↦ ∑ t ∈ G.ext s, G.w t * ∑ z ∈ G.ext (insert t s), G.w z *
    ∑ y ∈ G.ext (insert z (insert t s)), G.w y * 1] at h2
  simp only [mul_one, Nat.reduceAdd] at h2 h3 h4
  have h : 24 * G.T 4 = ∑ x, G.w x * ∑ t ∈ G.ext {x}, G.w t * ∑ z ∈ G.ext (insert t {x}), G.w z *
      ∑ y ∈ G.ext (insert z (insert t {x})), G.w y := by
    rw [← h2, ← h3, ← h4, System.T]
    push_cast
    ring
  rw [h]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [mul_sum, System.ext, sum_filter]
  refine sum_congr rfl fun y _ ↦ ?_
  simp only [System.ext, sum_filter, mem_insert, mem_singleton, forall_eq_or_imp, forall_eq,
    com, ← ok_val]
  by_cases hxy : G.ok x y
  · rw [ite_eq_left hxy, mul_sum, mul_sum]
    refine sum_congr rfl fun z _ ↦ ?_
    by_cases a : G.ok x z <;> by_cases b : G.ok y z
    · simp only [a, b, hxy, and_self, ite_true, one_mul]
      congr 3
      refine sum_congr rfl fun u _ ↦ ?_
      by_cases c : G.ok x u <;> by_cases d : G.ok y u <;> by_cases e : G.ok z u <;>
        simp [c, d, e]
    all_goals simp [a, b, hxy]
  · simp [hxy]

/-! ### Pointwise facts -/

lemma dif_nonneg (x y : V) : 0 ≤ dif G x y := by
  unfold dif same; split_ifs <;> norm_num

lemma dif_le (x y : V) : dif G x y ≤ 1 := by
  unfold dif same; split_ifs <;> norm_num

lemma com_nonneg (x y : V) : 0 ≤ com G x y := by
  classical
  have := fun h : G.edge x y ↦ G.cross h
  by_cases h1 : G.row x = G.row y <;> by_cases h2 : G.edge x y <;> simp_all [com, same, adj]

lemma com_le (x y : V) : com G x y ≤ 1 := by
  unfold com same adj; split_ifs <;> norm_num

lemma com_eq (x y : V) : com G x y = dif G x y * (1 - adj G x y) := by
  classical
  have := fun h : G.edge x y ↦ G.cross h
  by_cases h1 : G.row x = G.row y <;> by_cases h2 : G.edge x y <;> simp_all [com, dif, same, adj]

lemma adj_dif (x y : V) : adj G x y * dif G x y = adj G x y := by
  classical
  have := fun h : G.edge x y ↦ G.cross h
  by_cases h1 : G.row x = G.row y <;> by_cases h2 : G.edge x y <;> simp_all [dif, same, adj]

lemma three_low {a b c : ℝ} (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) (hc : c = 0 ∨ c = 1) :
    1 - a - b - c ≤ (1 - a) * (1 - b) * (1 - c) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> norm_num

lemma three_high {a b c : ℝ} (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) (hc : c = 0 ∨ c = 1) :
    (1 - a) * (1 - b) * (1 - c) ≤ 1 - a - b - c + a * b + a * c + b * c := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> norm_num

/-- The mass in all rows but three different ones. -/
lemma fill (x y z : V) : dif G x y * dif G x z * dif G y z *
    ∑ u, G.w u * (dif G x u * dif G y u * dif G z u) =
      dif G x y * dif G x z * dif G y z * (2 * n - 6) := by
  have h (u : V) : dif G x y * dif G x z * dif G y z * (G.w u * (dif G x u * dif G y u * dif G z u))
      = dif G x y * dif G x z * dif G y z *
        (G.w u - G.w u * same G x u - G.w u * same G y u - G.w u * same G z u) := by
    classical
    by_cases a : G.row x = G.row y <;> by_cases b : G.row x = G.row z <;>
      by_cases c : G.row y = G.row z <;> by_cases d : G.row x = G.row u <;>
      by_cases e : G.row y = G.row u <;> by_cases f : G.row z = G.row u <;>
      simp_all [dif, same]
  rw [mul_sum, sum_congr rfl fun u _ ↦ h u, ← mul_sum]
  simp only [sum_sub_distrib, sum_same, G.total]
  ring

/-- The mass in all rows but two different ones. -/
lemma fill_two (x y : V) : adj G x y * ∑ u, G.w u * (dif G x u * dif G y u) =
      adj G x y * (2 * n - 4) := by
  have h (u : V) : adj G x y * (G.w u * (dif G x u * dif G y u))
      = adj G x y * (G.w u - G.w u * same G x u - G.w u * same G y u) := by
    classical
    have := fun h : G.edge x y ↦ G.cross h
    by_cases a : G.row x = G.row y <;> by_cases b : G.edge x y <;>
      by_cases d : G.row x = G.row u <;> by_cases e : G.row y = G.row u <;>
      simp_all [dif, same, adj]
  rw [mul_sum, sum_congr rfl fun u _ ↦ h u, ← mul_sum]
  simp only [sum_sub_distrib, sum_same, G.total]
  ring

end Ring
