import Weight.FinalCounts

/-! # The ring bound by size and by empty weight

For hard conflicts, group partial independent transversals by their number
of vertices. In the empty-weight normalization the graph sum is multiplied
by d^n, since a chosen graph vertex has mass 1/d.
-/

open Neutral Finset
open scoped Classical
namespace Weight

variable {R : Type} {L : R → Type} [Fintype R] [∀ i, Fintype (L i)]
  {G : SimpleGraph (Σ i, L i)} {μ : (Σ i, L i) → ℝ}

/-- The paper's N_k, with a choice represented by an option in every row. -/
noncomputable def graphCount (G : SimpleGraph (Σ i, L i)) (k : ℕ) : ℕ :=
  #{x ∈ univ.filter (IsChoice G univ) | Neutral.size x = k}

/-- The graph polynomial, including the empty choice at k = 0. -/
theorem graph_series (G : SimpleGraph (Σ i, L i)) (d : ℕ) (t : ℝ) :
    Z G (fun _ => 1/d) t =
      ∑ k ∈ range (Fintype.card R + 1), graphCount G k * (t/d)^k := by
  have hm : ∀ x ∈ univ.filter (IsChoice G univ), Neutral.size x ∈ range (Fintype.card R + 1) :=
    fun x _ => mem_range.mpr (Nat.lt_succ_of_le (card_le_univ _))
  have hs := sum_fiberwise_of_maps_to' hm (fun k => (t/d)^k)
  simp only [sum_const, nsmul_eq_mul] at hs
  refine Eq.trans ?_ hs.symm
  unfold Z count
  refine sum_congr rfl fun x _ => ?_
  rw [weight, Neutral.size, ← prod_const, prod_filter]
  refine prod_congr rfl fun i _ => ?_
  cases x i <;> simp [div_eq_mul_inv]

/-- At positive activity with at least three rows, equality detects one
ring. The bound also covers one and two rows and activity zero. -/
theorem graph_final_by_size [Nonempty R] {d : ℕ} (hd : 0 < d) (G : SimpleGraph (Σ i, L i))
    (rows : ∀ i, Fintype.card (L i) = 2*d)
    (degree : ∀ v : Σ i, L i, #{u | u.1 ≠ v.1 ∧ G.Adj v u} ≤ d)
    {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 456632/100000) :
    let n := Fintype.card R
    let q := ∑ k ∈ range (n+1), graphCount G k * (t/d)^k
    ringZ n t ≤ q ∧ (3 ≤ n → 0 < t → (q = ringZ n t ↔
      ∃ p : ZMod n → R, Function.Bijective p ∧ IsRing G (fun _ => 1/d) p)) := by
  have hG := CheckFree.isSystem_of_graph hd G rows degree
  dsimp only
  rw [← graph_series]
  exact ⟨total_final_le hG ht hu, fun hn hp => total_final_eq_iff hG hn hp hu⟩

/-- Hard conflicts in terms of z. The chosen root is strictly above one. -/
theorem vacancy_final [Nonempty R] (hG : IsSystem G μ) {z : ℝ} (hz : 12500/57079 ≤ z) :
    let n := Fintype.card R
    let l := ell (1/z)
    let b := l^n + (1/l)^n
    let q := count G μ (fun _ => z) univ
    1 < l ∧ l + 1/l = z + 2 ∧ b ≤ q ∧ (3 ≤ n → (q = b ↔
      ∃ p : ZMod n → R, Function.Bijective p ∧ IsRing G μ p)) := by
  have hpos : 0 < z := lt_of_lt_of_le (by norm_num) hz
  have ht := one_div_pos.mpr hpos
  have hu : 1/z ≤ (456632:ℝ)/100000 := (div_le_iff₀ hpos).mpr (by linarith)
  have he := ell_spec ht
  have hb := hard_final_le hG ht hu
  rw [one_div_one_div, add_comm 2] at he
  simp only [one_div_one_div] at hb
  refine ⟨he.1, he.2, hb, fun hn => ?_⟩
  simpa only [one_div_one_div] using hard_final_eq_iff hG hn ht hu

/-- Multiplying Q(z) by d^n cancels all occupied-vertex masses. -/
theorem graph_vacancy_scale {d : ℕ} (hd : 0 < d) (G : SimpleGraph (Σ i, L i)) (z : ℝ) :
    (d:ℝ)^Fintype.card R * count G (fun _ => 1/d) (fun _ => z) univ =
      ∑ x with IsChoice G univ x, (d*z)^#{i | x i = none} := by
  have hp : (0:ℝ) < d := by exact_mod_cast hd
  rw [count, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [weight, ← card_univ, ← prod_const, ← prod_mul_distrib, ← prod_const, prod_filter]
  refine prod_congr rfl fun i _ => ?_
  cases x i <;> simp [hp.ne']

/-- Each empty row now contributes d z, each occupied row contributes one. -/
theorem graph_vacancy_final [Nonempty R] {d : ℕ} (hd : 0 < d) (G : SimpleGraph (Σ i, L i))
    (rows : ∀ i, Fintype.card (L i) = 2*d)
    (degree : ∀ v : Σ i, L i, #{u | u.1 ≠ v.1 ∧ G.Adj v u} ≤ d)
    {z : ℝ} (hz : 12500/57079 ≤ z) :
    let n := Fintype.card R
    let l := ell (1/z)
    let b := (d:ℝ)^n * (l^n + (1/l)^n)
    let q := ∑ x with IsChoice G univ x, (d*z)^#{i | x i = none}
    b ≤ q ∧ (3 ≤ n → (q = b ↔
      ∃ p : ZMod n → R, Function.Bijective p ∧ IsRing G (fun _ => 1/d) p)) := by
  have hp : (0:ℝ) < d := by exact_mod_cast hd
  obtain ⟨_, _, hb, he⟩ := vacancy_final (CheckFree.isSystem_of_graph hd G rows degree) hz
  dsimp only
  rw [← graph_vacancy_scale hd, mul_right_inj' (pow_pos hp (Fintype.card R)).ne']
  exact ⟨mul_le_mul_of_nonneg_left hb (pow_pos hp _).le, he⟩

end Weight
