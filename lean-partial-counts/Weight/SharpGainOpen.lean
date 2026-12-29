import Weight.Restore
import Weight.SharpGainCalc
import Weight.SharpGainPairs

/-!
# Freeing conflicts with exactly one marked end

The insertion argument of `Weight.hit_ge` is applied with a fixed set of
extra exclusions. All deletion estimates still refer to the full masses.
This distinction is needed because changing the masses would change
the vacancy weights in the neutral comparison.
-/

open Finset FreeLabel Neutral
open scoped Classical

namespace Weight.Sharp

variable {R : Type*} {L : R → Type*} [Fintype R] [∀ i, Fintype (L i)]
  {G : SimpleGraph (Σ r, L r)} {m : (Σ r, L r) → ℝ} {z : R → ℝ}
  {F K : Finset (Σ r, L r)} {A B : Finset R} {a l q : ℝ}

theorem union_bound (hm : ∀ v, 0 ≤ m v) (hz : ∀ i, 0 ≤ z i)
    (hl : ∀ C : Finset R, ∀ k ∈ C, FreeLabel.count G m z (C.erase k) ≤ l * FreeLabel.count G m z C)
    (N : Set (Σ r, L r)) {I : Finset R} (hI : I ⊆ B)
    {m' : (Σ r, L r) → ℝ} (hm' : ∀ v, 0 ≤ m' v) (hsub : ∀ v, m' v ≤ m v) :
    FreeLabel.count G m' z B - FreeLabel.count G (off (rowsOf N I) m') z B ≤
      (∑ k ∈ I, mark N m k) * (l * FreeLabel.count G m z B) := by
  refine (union_le hm' hz N I hI).trans ?_
  rw [sum_mul]
  refine sum_le_sum fun k hk => mul_le_mul ?_
    ((count_mass_mono hz _ hm' hsub).trans (hl _ k (hI hk)))
    (count_nonneg' hm' hz _) (mark_nonneg hm N k)
  exact sum_le_sum fun b _ => by split_ifs; exacts [hsub _, le_rfl]

/-- Insert the marks of N by rows, with M excluded from the start. -/
theorem hit_open (hm : ∀ v, 0 ≤ m v) (hz : ∀ i, 0 ≤ z i)
    (M N : Set (Σ r, L r)) (hMN : ∀ x ∈ N, x ∉ M)
    (hl0 : 0 ≤ l) (hq0 : 0 ≤ q)
    (ha : ∀ C : Finset R, ∀ v, a * FreeLabel.count G m z C ≤
      FreeLabel.count G (off (nbr G v) m) z C)
    (hl : ∀ C : Finset R, ∀ k ∈ C, FreeLabel.count G m z (C.erase k) ≤ l * FreeLabel.count G m z C)
    (hq : ∀ k ∈ B, q * FreeLabel.count G m z B ≤ FreeLabel.count G m z (B.erase k))
    (I : Finset R) (hI : I ⊆ B) :
    q * openPrice a l (∑ k ∈ I, mark N m k) (∑ k ∈ B, mark M m k) * FreeLabel.count G m z B ≤
      FreeLabel.count G (off M m) z B - FreeLabel.count G (off (rowsOf N I) (off M m)) z B := by
  have hc (C : Finset R) := count_nonneg' (G := G) hm hz C
  have hmM := off_nonneg hm M
  set b := ∑ k ∈ B, mark M m k
  have initial (C : Finset R) (hC : C ⊆ B) (v : Σ r, L r) :
      (a-l*b)*FreeLabel.count G m z C ≤ FreeLabel.count G (off (nbr G v) (off M m)) z C := by
    have hu := union_bound hm hz hl M (B := C) subset_rfl
      (off_nonneg hm (nbr G v)) (off_le hm _)
    have he : FreeLabel.count G (off (rowsOf M C) (off (nbr G v) m)) z C =
        FreeLabel.count G (off (nbr G v) (off M m)) z C := by
      rw [off_comm (nbr G v)]
      refine count_congr_mass fun u hu => ?_
      simp [off, rowsOf, hu]
    rw [he] at hu
    have hm' : ∑ k ∈ C, mark M m k ≤ b :=
      sum_le_sum_of_subset_of_nonneg hC fun k _ _ => mark_nonneg hm M k
    have h := mul_le_mul_of_nonneg_right hm' (mul_nonneg hl0 (hc C))
    linarith only [ha C v, hu, h]
  unfold openPrice
  induction I using Finset.induction_on with
  | empty =>
    have : rowsOf N ∅ = (∅ : Set (Σ r, L r)) := by ext; simp [rowsOf]
    rw [this, off_empty]; simp
  | insert k I hk ih =>
    have hkB := hI (mem_insert_self k I)
    have hIB := (subset_insert k I).trans hI
    have hIC : I ⊆ B.erase k := fun j hj => mem_erase.mpr ⟨fun h => hk (h ▸ hj), hIB hj⟩
    have prev := ih hIB
    have s := row_off (G := G) (m := off (rowsOf N I) (off M m)) (z := z) N hkB
    rw [← off_insert] at s
    rw [sum_insert hk]
    set u := ∑ j ∈ I, mark N m j
    set v := mark N m k with hv
    have hv0 : 0 ≤ v := mark_nonneg hm N k
    have step : v * (max (a-l*b-l*u) 0 * FreeLabel.count G m z (B.erase k)) ≤
        ∑ c, (if (⟨k,c⟩ : Σ r, L r) ∈ N then off (rowsOf N I) (off M m) ⟨k,c⟩ else 0) *
          FreeLabel.count G (off (nbr G ⟨k,c⟩) (off (rowsOf N I) (off M m))) z (B.erase k) := by
      rw [hv, mark, sum_mul]
      refine sum_le_sum fun c _ => ?_
      by_cases hn : (⟨k,c⟩ : Σ r, L r) ∈ N
      · have he : off (rowsOf N I) (off M m) ⟨k,c⟩ = m ⟨k,c⟩ := by
          simp [off, rowsOf, hk, hMN _ hn]
        rw [ite_eq_left hn, ite_eq_left hn, he]
        refine mul_le_mul_of_nonneg_left ?_ (hm _)
        rw [max_mul_of_nonneg _ _ (hc _), zero_mul]
        refine max_le ?_ (count_nonneg' (off_nonneg (off_nonneg hmM _) _) hz _)
        have hu := union_bound hm hz hl N hIC (off_nonneg hmM (nbr G ⟨k,c⟩))
          (fun w => (off_le hmM _ w).trans (off_le hm M w))
        rw [off_comm (rowsOf N I)] at hu
        linarith only [initial _ (erase_subset k B) ⟨k,c⟩, hu]
      · simp [hn]
    have h4 : v * (q * (a-l*b-l*u) * FreeLabel.count G m z B) ≤
        v * (max (a-l*b-l*u) 0 * FreeLabel.count G m z (B.erase k)) := by
      refine mul_le_mul_of_nonneg_left ?_ hv0
      have h5 := mul_le_mul_of_nonneg_left (hq k hkB) (le_max_right (a-l*b-l*u) 0)
      have h6 := mul_le_mul_of_nonneg_right (le_max_left (a-l*b-l*u) 0) (mul_nonneg hq0 (hc B))
      linarith only [h5,h6]
    have h7 : 0 ≤ q * (l/2*v^2) * FreeLabel.count G m z B :=
      mul_nonneg (mul_nonneg hq0 (by positivity)) (hc B)
    linarith only [prev, h4, step, s, h7]

/-- Mass with the other end unmarked, after restricting to A. -/
noncomputable def outside (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ)
    (A : Finset R) (F : Finset (Σ r, L r)) (x : Σ r, L r) : ℝ :=
  ∑ k ∈ A.erase x.1, mark (nbr G x \ ↑F) m k

theorem inside_eq (hA : ∀ u ∈ F, u.1 ∈ A) (x : Σ r, L r) :
    inside G m F x = ∑ k ∈ A.erase x.1, mark (nbr G x ∩ ↑F) m k := by
  have he : inside G m F x = ∑ v, if v ∈ F then conflict G x v * m v else 0 := by
    rw [← sum_filter]
    simp [inside]
  rw [he, Fintype.sum_sigma]
  symm
  trans ∑ k, mark (nbr G x ∩ ↑F) m k
  · refine sum_subset (subset_univ (A.erase x.1)) ?_
    intro k _ hk
    refine sum_eq_zero fun c _ => ?_
    have h : (⟨k,c⟩ : Σ r, L r) ∉ nbr G x ∩ ↑F :=
      fun h => hk (mem_erase.mpr ⟨h.1.1, hA _ h.2⟩)
    exact ite_eq_right h
  · refine sum_congr rfl fun k _ => sum_congr rfl fun c _ => ?_
    by_cases h : (⟨k,c⟩ : Σ r, L r) ∈ F
    · simp [h, nbr, conflict, ite_mul]
    · simp [h]

theorem load_eq (hA : ∀ u ∈ F, u.1 ∈ A) (x : Σ r, L r) :
    outside G m A F x + inside G m F x = ∑ k ∈ A, mark (nbr G x) m k := by
  rw [outside, inside_eq hA, ← sum_add_distrib]
  calc
    _ = ∑ k ∈ A.erase x.1, mark (nbr G x) m k := by
      refine sum_congr rfl fun k _ => ?_
      unfold mark
      rw [← sum_add_distrib]
      refine sum_congr rfl fun c _ => ?_
      by_cases h : (⟨k,c⟩ : Σ r, L r) ∈ F <;> simp [h]
    _ = _ := by
      refine sum_subset (erase_subset _ _) fun k hk hk' => ?_
      have he : k = x.1 := by by_contra h; exact hk' (mem_erase.mpr ⟨h,hk⟩)
      subst k
      exact sum_eq_zero fun _ _ => ite_eq_right fun h => h.1 rfl

theorem stage_partial (h : Partial G m) (F K : Finset (Σ r, L r)) :
    Partial (stage G F K) m where
  nonneg := h.nonneg
  rows := h.rows
  load u := by
    refine le_trans (sum_le_sum fun v _ => mul_le_mul_of_nonneg_right ?_ (h.nonneg v)) (h.load u)
    by_cases hc : v.1 ≠ u.1 ∧ (stage G F K).Adj u v
    · unfold conflict; rw [ite_eq_left hc, ite_eq_left ⟨hc.1, hc.2.1⟩]
    · unfold conflict; rw [ite_eq_right hc]; split_ifs <;> norm_num

theorem count_le_stage (hm : ∀ v, 0 ≤ m v) (hz : ∀ i, 0 ≤ z i) (F K : Finset (Σ r, L r)) :
    FreeLabel.count G m z A ≤ FreeLabel.count (stage G F K) m z A := by
  simp only [FreeLabel.count, total, mul_one]
  refine sum_le_sum fun x _ => ?_
  by_cases h : Compatible G x
  · have hc : Compatible (stage G F K) x := fun i j hij c hc d hd e => h i j hij c hc d hd e.1
    simp [h,hc]
  · rw [ite_eq_right h]
    split_ifs
    exacts [prod_factor_nonneg hm hz x, le_rfl]

/-- Difference of successive partition sums after fixing x. -/
theorem stage_step {x : Σ r, L r} (hx : x ∈ F) (hxA : x.1 ∈ A) (hK : K ⊆ F) (hxK : x ∉ K) :
    FreeLabel.count (stage G F (insert x K)) m z A - FreeLabel.count (stage G F K) m z A =
      m x * (FreeLabel.count (stage G F K) (off (nbr G x ∩ ↑F) m) z (A.erase x.1) -
        FreeLabel.count (stage G F K) (off (nbr G x) m) z (A.erase x.1)) := by
  obtain ⟨j,b⟩ := x
  let H := stage G F K
  let J := stage G F (insert ⟨j,b⟩ K)
  have cg (m' : (Σ r, L r) → ℝ) :
      FreeLabel.count J m' z (A.erase j) = FreeLabel.count H m' z (A.erase j) := by
    refine count_graph _ (fun u v hu hv => ?_) m'
    have hu' : u ≠ ⟨j,b⟩ := fun e => ne_of_mem_erase hu (by rw [e])
    have hv' : v ≠ ⟨j,b⟩ := fun e => ne_of_mem_erase hv (by rw [e])
    simp [H,J,stage,hu',hv']
  have hn : nbr H ⟨j,b⟩ = nbr G ⟨j,b⟩ := by
    ext v
    simp only [H, nbr, stage, Set.mem_ofPred_eq, hx, hxK, true_and, not_false_eq_true]
    by_cases hv : v ∈ K
    · simp [hK hv]
    · simp [hv]
  have hn' : nbr J ⟨j,b⟩ = nbr G ⟨j,b⟩ ∩ ↑F := by
    ext v
    simp [J, nbr, stage, hx, and_assoc]
  have hj : j ∈ A := hxA
  rw [count_row (G := J) hj, count_row (G := H) hj, cg, add_sub_add_left_eq_sub,
    ← sum_sub_distrib, sum_eq_single b]
  · rw [hn', hn, cg, mul_sub]
  · intro c _ hc
    have he : nbr J ⟨j,c⟩ = nbr H ⟨j,c⟩ := by
      ext v
      have h1 : (⟨j,c⟩ : Σ r, L r) ≠ ⟨j,b⟩ := fun e => hc (by simpa using e)
      by_cases h2 : v.1 = j
      · simp [nbr,h2]
      · have hv : v ≠ ⟨j,b⟩ := fun e => h2 (by rw [e])
        simp [H,J,nbr,stage,h1,hv]
    rw [he, cg, sub_self]
  · simp

theorem open_stage (h : Partial G m) (hz : ∀ i, 0 ≤ z i)
    (hA : ∀ u ∈ F, u.1 ∈ A) (hl0 : 0 ≤ l) (hq0 : 0 ≤ q)
    (ha : ∀ H, Partial H m → ∀ C : Finset R, ∀ v, a * FreeLabel.count H m z C ≤
      FreeLabel.count H (off (nbr H v) m) z C)
    (hl : ∀ H, Partial H m → ∀ C : Finset R, ∀ k ∈ C,
      FreeLabel.count H m z (C.erase k) ≤ l * FreeLabel.count H m z C)
    (hq : ∀ H, Partial H m → ∀ C : Finset R, ∀ k ∈ C,
      q * FreeLabel.count H m z C ≤ FreeLabel.count H m z (C.erase k))
    (K : Finset (Σ r, L r)) (hK : K ⊆ F) :
    q^2 * (∑ x ∈ K, m x * openPrice a l (outside G m A F x) (inside G m F x)) *
        FreeLabel.count G m z A ≤
      FreeLabel.count (stage G F K) m z A - FreeLabel.count G m z A := by
  induction K using Finset.induction_on with
  | empty =>
    rw [sum_empty, mul_zero, zero_mul, sub_nonneg]
    exact count_le_stage h.nonneg hz _ _
  | insert x K hxK ih =>
    have hx := hK (mem_insert_self x K)
    have hKF := (subset_insert x K).trans hK
    have prev := ih hKF
    have hxA := hA x hx
    let B := A.erase x.1
    let H := stage G F K
    let N := nbr G x \ (F : Set (Σ r, L r))
    let M := nbr G x ∩ (F : Set (Σ r, L r))
    have hP : Partial H m := stage_partial h F K
    have hit := hit_open h.nonneg hz M N (fun _ hn hm => hn.2 hm.2) hl0 hq0 (ha H hP)
      (hl H hP) (hq H hP B) B subset_rfl
    have he : FreeLabel.count H (off (rowsOf N B) (off M m)) z B =
        FreeLabel.count H (off (nbr G x) m) z B := by
      refine count_congr_mass fun u hu => ?_
      by_cases h1 : u ∈ F <;> by_cases h2 : u ∈ nbr G x <;> simp [off, rowsOf, N, M, hu, h1, h2]
    rw [he] at hit
    let p := openPrice a l (outside G m A F x) (inside G m F x)
    have hc : q*p*FreeLabel.count H m z B ≤
        FreeLabel.count H (off M m) z B - FreeLabel.count H (off (nbr G x) m) z B := by
      unfold p
      rw [inside_eq hA]
      exact hit
    have hq1 : q * FreeLabel.count G m z A ≤ FreeLabel.count H m z B :=
      (mul_le_mul_of_nonneg_left (count_le_stage h.nonneg hz F K) hq0).trans (hq H hP A _ hxA)
    have hq2 : q*p*(q * FreeLabel.count G m z A) ≤
        FreeLabel.count H (off M m) z B - FreeLabel.count H (off (nbr G x) m) z B := by
      rcases le_total 0 (q*p) with hp | hp
      · exact (mul_le_mul_of_nonneg_left hq1 hp).trans hc
      · refine (mul_nonpos_of_nonpos_of_nonneg hp (mul_nonneg hq0
          (count_nonneg' h.nonneg hz _))).trans (sub_nonneg.mpr ?_)
        refine count_mass_mono hz _ (off_nonneg h.nonneg _) fun u => ?_
        by_cases hu : u ∈ nbr G x
        · rw [show off (nbr G x) m u = 0 from ite_eq_left hu]
          exact off_nonneg h.nonneg _ _
        · simp [M, off, hu]
    have inc := mul_le_mul_of_nonneg_left hq2 (h.nonneg x)
    have step := stage_step (G := G) (m := m) (z := z) hx hxA hKF hxK
    rw [sum_insert hxK]
    change q^2 * (m x * p + _) * _ ≤ _
    linarith only [prev, inc, step]

end Weight.Sharp
