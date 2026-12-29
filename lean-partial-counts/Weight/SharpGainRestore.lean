import Weight.SharpGainOpen
import Weight.SharpGainRates

/-!
# The two-stage bound for the released conflicts

The same set F is used throughout. The first stage retains the conflicts
inside F, the second removes them. The combination counts the original
two-edge paths through each marked label exactly once.
-/

open Finset FreeLabel Neutral
open scoped Classical

namespace Weight.Sharp

variable {R : Type*} {L : R → Type*} [Fintype R] [∀ i, Fintype (L i)]
  {G : SimpleGraph (Σ r, L r)} {m : (Σ r, L r) → ℝ} {z : R → ℝ}

theorem restore_rows {r : ℝ} (hr : 0 < r) (h2 : r ≤ 1/2) (h : Partial G m)
    (hz : ∀ i, 0 ≤ z i) {A : Finset R} {F : Finset (Σ r, L r)}
    (hF : ∑ u ∈ F, m u ≤ 1) (hA : ∀ u ∈ F, u.1 ∈ A)
    (ha : ∀ H, Partial H m → ∀ C : Finset R, ∀ v, (1-r) * FreeLabel.count H m z C ≤
      FreeLabel.count H (off (nbr H v) m) z C)
    (hl : ∀ H, Partial H m → ∀ C : Finset R, ∀ k ∈ C,
      FreeLabel.count H m z (C.erase k) ≤ r/(1-r^2) * FreeLabel.count H m z C)
    (hq : ∀ H, Partial H m → ∀ C : Finset R, ∀ k ∈ C,
      r/(1+r^2) * FreeLabel.count H m z C ≤ FreeLabel.count H m z (C.erase k)) :
    (r/(1+r^2))^2 * (price r * ∑ x ∈ F, m x * ∑ k ∈ A, mark (nbr G x) m k) *
        FreeLabel.count G m z A ≤
      FreeLabel.count (strip G ↑F) m z A - FreeLabel.count G m z A := by
  have ha1 : 0 < 1-r^2 := by nlinarith
  set l := r/(1-r^2) with hlr
  set q := r/(1+r^2) with hqr
  have hl0 : 0 ≤ l := by positivity
  have hq0 : 0 ≤ q := by positivity
  have hl1 : l ≤ 2/3 := by rw [hlr, div_le_iff₀ ha1]; nlinarith
  have hp := partial_strip_same h (F : Set (Σ r, L r))
  have ho := open_stage h hz hA hl0 hq0 ha hl hq F subset_rfl
  have hi := inside_stage h.nonneg hz hF hA hl0 hq0 (by linarith) (hl _ hp) (hq _ hp)
  have hc : price r * (∑ x ∈ F, m x * ∑ k ∈ A, mark (nbr G x) m k) ≤
      (∑ x ∈ F, m x * openPrice (1-r) l (outside G m A F x) (inside G m F x)) +
        (1/2-l/3) * ∑ x ∈ F, m x * inside G m F x := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    rw [← load_eq hA, mul_left_comm, mul_left_comm (1/2-l/3), ← mul_add]
    refine mul_le_mul_of_nonneg_left (price_le hr h2 ?_ ?_ ?_) (h.nonneg x)
    · exact sum_nonneg fun k _ => mark_nonneg h.nonneg _ _
    · exact sum_nonneg fun v _ => mul_nonneg (conflict_nonneg x v) (h.nonneg v)
    · rw [load_eq hA]
      exact load_part_le h _ _
  have hx := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (sq_nonneg q))
    (count_nonneg' (G := G) h.nonneg hz A)
  linarith only [hx, ho, hi]

theorem restore_ends {r : ℝ} (hr : 0 < r) (h2 : r ≤ 1/2) (h : Partial G m)
    (y : Σ r, L r) :
    (r/(1+r^2))^2 * (price r * ends G m y) *
      FreeLabel.count G m (vac (r/(1-r)) m) (univ.erase y.1) ≤
      FreeLabel.count (strip G (nbr G y)) m (vac (r/(1-r)) m) (univ.erase y.1) -
      FreeLabel.count G m (vac (r/(1-r)) m) (univ.erase y.1) := by
  have h1 : r < 1 := by linarith
  have hs : 0 < r/(1-r) := div_pos hr (by linarith)
  have hs1 : r/(1-r) ≤ 1 := by rw [div_le_iff₀ (by linarith)]; linarith
  have hgood := avoid (L := L) hs (scalar_below hs hs1)
  have hz (k : R) : 0 ≤ vac (r/(1-r)) m k := (vac_pos hs h.rows k).le
  let A := (univ : Finset R).erase y.1
  let F : Finset (Σ r, L r) := univ.filter (· ∈ nbr G y)
  have hFc : (F : Set (Σ r, L r)) = nbr G y := by ext; simp [F]
  have hF : ∑ u ∈ F, m u ≤ 1 := by
    unfold F
    rw [sum_filter]
    refine le_trans (le_of_eq (sum_congr rfl fun x _ => ?_)) (h.load y)
    by_cases hx : x ∈ nbr G y
    · rw [ite_eq_left hx, show conflict G y x = 1 from ite_eq_left hx, one_mul]
    · rw [ite_eq_right hx, show conflict G y x = 0 from ite_eq_right hx, zero_mul]
  have hA (x) (hx : x ∈ F) : x.1 ∈ A :=
    mem_erase.mpr ⟨(mem_filter.mp hx).2.1, mem_univ _⟩
  have he : ends G m y = ∑ x ∈ F, m x * ∑ k ∈ A, mark (nbr G x) m k := by
    unfold F
    rw [sum_filter]
    refine sum_congr rfl fun x _ => ?_
    rw [mark_sum]
    simp [A, nbr, conflict, ite_mul]
  have res := restore_rows hr h2 h hz hF hA
    (fun H hH C v => by
      have := (hgood C H m hH (nbr H v) (load_part_le hH univ v)).1
      have e : 1 + r/(1-r) = 1/(1-r) := by
        have : 1-r ≠ 0 := by linarith
        field_simp
        ring
      rw [e, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by linarith)] at this
      linarith)
    (fun H hH C k hk => by
      have := (deletion hs hk (hgood _) hH).1
      rwa [rate_eq hr h1] at this)
    (fun H hH C k hk => by
      have := count_le_erase hr h1 hH hk
      rw [div_mul_eq_mul_div, le_div_iff₀ hr] at this
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      linarith)
  rw [hFc, ← he] at res
  exact res

end Weight.Sharp
