import Weight.FinalCorollaries
import Weight.PairFinal

/-! # Graphs and empty weights at the end of the last interval

Use the bound with the joint earlier loss. In the graph polynomial the
coefficient counts all choices of a fixed size. In the vacancy bound
the normalization includes a factor d^n for graphs.
-/

open Neutral Finset
open scoped Classical
namespace Weight

variable {R : Type} {L : R → Type} [Fintype R] [∀ i, Fintype (L i)]
  {G : SimpleGraph (Σ i, L i)} {μ : (Σ i, L i) → ℝ}

theorem graph_pair_by_size [Nonempty R] {d : ℕ} (hd : 0 < d) (G : SimpleGraph (Σ i, L i))
    (rows : ∀ i, Fintype.card (L i) = 2*d)
    (degree : ∀ v : Σ i, L i, #{u | u.1 ≠ v.1 ∧ G.Adj v u} ≤ d)
    {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 6300/1369) :
    let n := Fintype.card R
    let q := ∑ k ∈ range (n+1), graphCount G k * (t/d)^k
    ringZ n t ≤ q ∧ (3 ≤ n → 0 < t → (q = ringZ n t ↔
      ∃ p : ZMod n → R, Function.Bijective p ∧ IsRing G (fun _ => 1/d) p)) := by
  have hG := CheckFree.isSystem_of_graph hd G rows degree
  dsimp only
  rw [← graph_series]
  exact ⟨total_pair_le hG ht hu, fun hn hp => total_pair_eq_iff hG hn hp hu⟩

/-- Identify the larger root in the empty-weight definition of the ring. -/
theorem vacancy_root {z l : ℝ} (hz : 0 < z) :
    1 ≤ l ∧ l + 1/l = z + 2 ↔ l = ell (1/z) := by
  obtain ⟨hb, he⟩ := ell_spec (one_div_pos.mpr hz)
  rw [one_div_one_div, add_comm 2] at he
  constructor
  · rintro ⟨hl, hs⟩
    have hl0 : 0 < l := by linarith
    have hb0 : 0 < ell (1/z) := by linarith
    have hm : 0 < l * ell (1/z) - 1 := by linarith [mul_lt_mul_of_pos_left hb hl0]
    have h := hs.trans he.symm
    field_simp at h
    have hzero : (l - ell (1/z)) * (l * ell (1/z) - 1) = 0 := by linarith only [h]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_right hm.ne')
  · rintro rfl
    exact ⟨hb.le, he⟩

/-- Use any representative of the ring root specified in the paper. -/
theorem vacancy_pair [Nonempty R] (hG : IsSystem G μ) {z l : ℝ}
    (hz : 1369/6300 ≤ z) (hl : 1 ≤ l) (he : l + 1/l = z + 2) :
    let n := Fintype.card R
    let b := l^n + (1/l)^n
    let q := count G μ (fun _ => z) univ
    b ≤ q ∧ (3 ≤ n → (q = b ↔
      ∃ p : ZMod n → R, Function.Bijective p ∧ IsRing G μ p)) := by
  have hp : 0 < z := lt_of_lt_of_le (by norm_num) hz
  have ht := one_div_pos.mpr hp
  have hu : 1/z ≤ (6300:ℝ)/1369 := (div_le_iff₀ hp).mpr (by linarith)
  rw [(vacancy_root hp).mp ⟨hl, he⟩]
  constructor
  · simpa only [one_div_one_div] using hard_pair_le hG ht hu
  · intro hn
    simpa only [one_div_one_div] using hard_pair_eq_iff hG hn ht hu

theorem graph_vacancy_pair [Nonempty R] {d : ℕ} (hd : 0 < d) (G : SimpleGraph (Σ i, L i))
    (rows : ∀ i, Fintype.card (L i) = 2*d)
    (degree : ∀ v : Σ i, L i, #{u | u.1 ≠ v.1 ∧ G.Adj v u} ≤ d)
    {z l : ℝ} (hz : 1369/6300 ≤ z) (hl : 1 ≤ l) (he : l + 1/l = z + 2) :
    let n := Fintype.card R
    let b := (d:ℝ)^n * (l^n + (1/l)^n)
    let q := ∑ x with IsChoice G univ x, (d*z)^#{i | x i = none}
    b ≤ q ∧ (3 ≤ n → (q = b ↔
      ∃ p : ZMod n → R, Function.Bijective p ∧ IsRing G (fun _ => 1/d) p)) := by
  have hp : (0:ℝ) < d := by exact_mod_cast hd
  dsimp only
  rw [← graph_vacancy_scale hd, mul_right_inj' (pow_pos hp (Fintype.card R)).ne',
    mul_le_mul_iff_right₀ (pow_pos hp (Fintype.card R))]
  exact vacancy_pair (CheckFree.isSystem_of_graph hd G rows degree) hz hl he

end Weight
