import Weight.Gain

/-!
# The gain from restored conflicts

Freeing the marked labels adds the choices that contain a deleted conflict. Their weight is bounded below by
freeing one label at a time.
-/

open Finset Function FreeLabel NTCoeff
open scoped Classical
namespace Weight
open Neutral

variable {R : Type*} {L : R → Type*} [Fintype R] [∀ r, Fintype (L r)]
  {G : SimpleGraph (Σ r, L r)} {m : (Σ r, L r) → ℝ} {z : R → ℝ}

theorem count_mass_mono (hz : ∀ r, 0 ≤ z r) (C : Finset R) : ∀ {m m' : (Σ r, L r) → ℝ},
    (∀ v, 0 ≤ m' v) → (∀ v, m' v ≤ m v) → FreeLabel.count G m' z C ≤ FreeLabel.count G m z C := by
  induction C using Finset.induction_on with
  | empty => intro m m' _ _; simp [FreeLabel.count_empty]
  | insert j C hj ih =>
    intro m m' h0 h
    rw [count_insert hj, count_insert hj]
    refine add_le_add (mul_le_mul_of_nonneg_left (ih h0 h) (hz j)) (sum_le_sum fun a _ => ?_)
    refine mul_le_mul (h _) (ih (off_nonneg h0 _) fun v => ?_) ?_ ((h0 _).trans (h _))
    · unfold off; split_ifs; exacts [le_rfl, h v]
    · have := ih (m := off (nbr G ⟨j, a⟩) m') (m' := fun _ => 0) (fun _ => le_rfl) (off_nonneg h0 _)
      refine le_trans ?_ this
      clear this ih
      have hp : ∀ C : Finset R, 0 ≤ FreeLabel.count G (fun _ => 0) z C := by
        intro C
        induction C using Finset.induction_on with
        | empty => simp [FreeLabel.count_empty]
        | insert j C hj ih => rw [count_insert hj]; simp [mul_nonneg (hz j) ih]
      exact hp C

theorem count_nonneg' (hm : ∀ v, 0 ≤ m v) (hz : ∀ r, 0 ≤ z r) (C : Finset R) :
    0 ≤ FreeLabel.count G m z C := by
  induction C using Finset.induction_on generalizing m with
  | empty => simp [FreeLabel.count_empty]
  | insert j C hj ih =>
    rw [count_insert hj]
    exact add_nonneg (mul_nonneg (hz j) (ih hm))
      (sum_nonneg fun a _ => mul_nonneg (hm _) (ih (off_nonneg hm _)))

theorem count_congr_mass {C : Finset R} : ∀ {m m' : (Σ r, L r) → ℝ}, (∀ v : Σ r, L r, v.1 ∈ C → m v = m' v) →
    FreeLabel.count G m z C = FreeLabel.count G m' z C := by
  induction C using Finset.induction_on with
  | empty => intro m m' _; simp [FreeLabel.count_empty]
  | insert j C hj ih =>
    intro m m' h
    have h' (v : Σ r, L r) (hv : v.1 ∈ C) := h v (mem_insert_of_mem hv)
    rw [count_insert hj, count_insert hj, ih h']
    congr 1
    refine sum_congr rfl fun a _ => ?_
    rw [h _ (mem_insert_self _ _), ih fun v hv => ?_]
    unfold off
    rw [h' v hv]

/-- The count depends only on the conflicts between the rows of `C`. -/
theorem count_graph {H : SimpleGraph (Σ r, L r)} (C : Finset R)
    (h : ∀ u v : Σ r, L r, u.1 ∈ C → v.1 ∈ C → (G.Adj u v ↔ H.Adj u v)) :
    ∀ m : (Σ r, L r) → ℝ, FreeLabel.count G m z C = FreeLabel.count H m z C := by
  induction C using Finset.induction_on with
  | empty => intro m; simp [FreeLabel.count_empty]
  | insert j C hj ih =>
    intro m
    have ih := ih fun u v hu hv => h u v (mem_insert_of_mem hu) (mem_insert_of_mem hv)
    rw [count_insert hj, count_insert hj, ih m]
    congr 1
    refine sum_congr rfl fun a _ => ?_
    rw [ih]
    congr 1
    refine count_congr_mass fun u hu => ?_
    have : u ∈ nbr G ⟨j, a⟩ ↔ u ∈ nbr H ⟨j, a⟩ :=
      and_congr_right fun _ => h ⟨j, a⟩ u (mem_insert_self _ _) (mem_insert_of_mem hu)
    simp only [off, this]

/-- The marks in the rows of `K`. -/
def rowsOf (N : Set (Σ r, L r)) (K : Finset R) : Set (Σ r, L r) := {v | v ∈ N ∧ v.1 ∈ K}

omit [Fintype R] [∀ r, Fintype (L r)] in
theorem off_insert (N : Set (Σ r, L r)) (K : Finset R) (k : R) :
    off (rowsOf N (insert k K)) m = off (rowsOf N {k}) (off (rowsOf N K) m) := by
  funext v
  simp only [off, rowsOf, Set.mem_ofPred_eq, mem_insert, mem_singleton]
  by_cases h1 : v ∈ N <;> by_cases h2 : v.1 ∈ K <;> by_cases h3 : v.1 = k <;> simp [h1, h2, h3]

/-- Marks in one row. -/
theorem row_off (N : Set (Σ r, L r)) {B : Finset R} {k : R} (hk : k ∈ B) :
    FreeLabel.count G m z B - FreeLabel.count G (off (rowsOf N {k}) m) z B =
      ∑ a, (if (⟨k, a⟩ : Σ r, L r) ∈ N then m ⟨k, a⟩ else 0) *
        FreeLabel.count G (off (nbr G ⟨k, a⟩) m) z (B.erase k) := by
  have e0 (m' : (Σ r, L r) → ℝ) (T : Set (Σ r, L r)) :
      FreeLabel.count G (off T (off (rowsOf N {k}) m')) z (B.erase k) =
        FreeLabel.count G (off T m') z (B.erase k) := by
    refine count_congr_mass fun u hu => ?_
    have : u ∉ rowsOf N {k} := fun h => (ne_of_mem_erase hu) (mem_singleton.mp h.2)
    simp only [off, this, ite_false]
  have e1 := e0 m ∅
  rw [off_empty, off_empty] at e1
  rw [count_row hk, count_row hk, e1, add_sub_add_left_eq_sub, ← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [e0, ← sub_mul]
  congr 1
  by_cases h : (⟨k, a⟩ : Σ r, L r) ∈ N <;> simp [off, rowsOf, h]

/-- A union bound. -/
theorem union_le (hm : ∀ v, 0 ≤ m v) (hz : ∀ r, 0 ≤ z r) (N : Set (Σ r, L r)) {B : Finset R} (K : Finset R)
    (hK : K ⊆ B) : FreeLabel.count G m z B - FreeLabel.count G (off (rowsOf N K) m) z B ≤
      ∑ k ∈ K, mark N m k * FreeLabel.count G m z (B.erase k) := by
  induction K using Finset.induction_on with
  | empty =>
    have : rowsOf N ∅ = (∅ : Set (Σ r, L r)) := by ext; simp [rowsOf]
    rw [this, off_empty]; simp
  | insert k K hk ih =>
    have ih := ih ((subset_insert k K).trans hK)
    have s := row_off (G := G) (m := off (rowsOf N K) m) (z := z) N (hK (mem_insert_self k K))
    rw [← off_insert] at s
    rw [sum_insert hk]
    have : ∑ a, (if (⟨k, a⟩ : Σ r, L r) ∈ N then off (rowsOf N K) m ⟨k, a⟩ else 0) *
        FreeLabel.count G (off (nbr G ⟨k, a⟩) (off (rowsOf N K) m)) z (B.erase k) ≤
        mark N m k * FreeLabel.count G m z (B.erase k) := by
      rw [mark, sum_mul]
      refine sum_le_sum fun a _ => mul_le_mul ?_ (count_mass_mono hz _
        (off_nonneg (off_nonneg hm _) _) fun v => (off_le (off_nonneg hm _) _ v).trans (off_le hm _ v))
        (count_nonneg' (off_nonneg (off_nonneg hm _) _) hz _) ?_
      · split_ifs; exacts [off_le hm _ _, le_rfl]
      · split_ifs; exacts [hm _, le_rfl]
    linarith

/-- **A lower bound for hitting.** -/
theorem hit_ge (hm : ∀ v, 0 ≤ m v) (hz : ∀ r, 0 ≤ z r) (N : Set (Σ r, L r)) {B : Finset R} {a l q : ℝ}
    (hl0 : 0 ≤ l) (hq0 : 0 ≤ q)
    (ha : ∀ k ∈ B, ∀ v, a * FreeLabel.count G m z (B.erase k) ≤
      FreeLabel.count G (off (nbr G v) m) z (B.erase k))
    (hl : ∀ C : Finset R, ∀ k ∈ C, FreeLabel.count G m z (C.erase k) ≤ l * FreeLabel.count G m z C)
    (hq : ∀ k ∈ B, q * FreeLabel.count G m z B ≤ FreeLabel.count G m z (B.erase k))
    (K : Finset R) (hK : K ⊆ B) :
    q * (a * ∑ k ∈ K, mark N m k - l/2 * (∑ k ∈ K, mark N m k)^2) * FreeLabel.count G m z B ≤
      FreeLabel.count G m z B - FreeLabel.count G (off (rowsOf N K) m) z B := by
  have hc (C : Finset R) := count_nonneg' (G := G) hm hz C
  induction K using Finset.induction_on with
  | empty =>
    have : rowsOf N ∅ = (∅ : Set (Σ r, L r)) := by ext; simp [rowsOf]
    rw [this, off_empty]; simp
  | insert k K hk ih =>
    have hkB := hK (mem_insert_self k K)
    have hKB := (subset_insert k K).trans hK
    have ih := ih hKB
    have s := row_off (G := G) (m := off (rowsOf N K) m) (z := z) N hkB
    rw [← off_insert] at s
    rw [sum_insert hk]
    set u := ∑ k ∈ K, mark N m k with hu
    set v := mark N m k with hv
    have hu0 : 0 ≤ u := sum_nonneg fun k _ => mark_nonneg hm N k
    have hv0 : 0 ≤ v := mark_nonneg hm N k
    have step : v * (max (a - l*u) 0 * FreeLabel.count G m z (B.erase k)) ≤
        ∑ a, (if (⟨k, a⟩ : Σ r, L r) ∈ N then off (rowsOf N K) m ⟨k, a⟩ else 0) *
          FreeLabel.count G (off (nbr G ⟨k, a⟩) (off (rowsOf N K) m)) z (B.erase k) := by
      rw [hv, mark, sum_mul]
      refine sum_le_sum fun b _ => ?_
      have e : off (rowsOf N K) m ⟨k, b⟩ = m ⟨k, b⟩ := ite_eq_right fun h => hk h.2
      rw [e]
      refine mul_le_mul_of_nonneg_left ?_ (by split_ifs; exacts [hm _, le_rfl])
      rw [max_mul_of_nonneg _ _ (hc _), zero_mul]
      refine max_le ?_ (count_nonneg' (off_nonneg (off_nonneg hm _) _) hz _)
      have h1 := union_le (G := G) (off_nonneg hm (nbr G ⟨k, b⟩)) hz N (B := B.erase k) K
        fun j hj => mem_erase.mpr ⟨fun h => hk (h ▸ hj), hKB hj⟩
      rw [off_comm] at h1
      have h2 : ∑ j ∈ K, mark N (off (nbr G ⟨k, b⟩) m) j *
          FreeLabel.count G (off (nbr G ⟨k, b⟩) m) z ((B.erase k).erase j) ≤
          u * (l * FreeLabel.count G m z (B.erase k)) := by
        rw [hu, sum_mul]
        refine sum_le_sum fun j hj => mul_le_mul (mark_off_le hm _ _ _) ?_
          (count_nonneg' (off_nonneg hm _) hz _) (mark_nonneg hm N j)
        exact (count_mass_mono hz _ (off_nonneg hm _) (off_le hm _)).trans
          (hl _ j (mem_erase.mpr ⟨fun h => hk (h ▸ hj), hKB hj⟩))
      have h3 := ha k hkB ⟨k, b⟩
      linarith
    have h4 : v * (q * (a - l*u) * FreeLabel.count G m z B) ≤
        v * (max (a - l*u) 0 * FreeLabel.count G m z (B.erase k)) := by
      refine mul_le_mul_of_nonneg_left ?_ hv0
      have h5 := mul_le_mul_of_nonneg_left (hq k hkB) (le_max_right (a - l*u) 0)
      have h6 := mul_le_mul_of_nonneg_right (le_max_left (a - l*u) 0) (mul_nonneg hq0 (hc B))
      linarith
    have h7 : 0 ≤ q * (l/2*v^2) * FreeLabel.count G m z B :=
      mul_nonneg (mul_nonneg hq0 (by positivity)) (hc B)
    linarith

/-! ### Freeing the labels one at a time -/

omit [Fintype R] [∀ r, Fintype (L r)] in
theorem conflict_symm (G : SimpleGraph (Σ r, L r)) (u v : Σ r, L r) : conflict G u v = conflict G v u := by
  unfold conflict
  exact if_congr ⟨fun h => ⟨h.1.symm, h.2.symm⟩, fun h => ⟨h.1.symm, h.2.symm⟩⟩ rfl rfl

omit [Fintype R] [∀ r, Fintype (L r)] in
theorem conflict_self (v : Σ r, L r) : conflict G v v = 0 := ite_eq_right fun h => h.1 rfl

/-- The mass of the conflicts between rows of `A` with an end in `F`, over ordered pairs. -/
noncomputable def cut (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ) (A : Finset R)
    (F : Finset (Σ r, L r)) : ℝ :=
  ∑ v, ∑ u, if (v.1 ∈ A ∧ u.1 ∈ A) ∧ (v ∈ F ∨ u ∈ F) then conflict G v u * m v * m u else 0

theorem cut_insert {A : Finset R} {F : Finset (Σ r, L r)} {x : Σ r, L r} (hx : x ∉ F) (hA : x.1 ∈ A) :
    cut G m A (insert x F) = cut G m A F +
      2 * (m x * ∑ u, if u.1 ∈ A ∧ u ∉ F then conflict G x u * m u else 0) := by
  set g : (Σ r, L r) → ℝ := fun u => m x * if u.1 ∈ A ∧ u ∉ F then conflict G x u * m u else 0 with hg
  have key (v u : Σ r, L r) :
      (if (v.1 ∈ A ∧ u.1 ∈ A) ∧ (v ∈ insert x F ∨ u ∈ insert x F) then conflict G v u * m v * m u else 0) =
      (if (v.1 ∈ A ∧ u.1 ∈ A) ∧ (v ∈ F ∨ u ∈ F) then conflict G v u * m v * m u else 0) +
        ((if v = x then g u else 0) + if u = x then g v else 0) := by
    by_cases hv : v = x
    · subst hv
      by_cases hu : u = v
      · subst hu
        simp [hg, conflict_self]
      · by_cases h1 : u.1 ∈ A <;> by_cases h2 : u ∈ F <;> simp [hg, hu, h1, h2, hA, hx] <;> ring
    · by_cases hu : u = x
      · subst hu
        have := conflict_symm G v u
        by_cases h1 : v.1 ∈ A <;> by_cases h2 : v ∈ F <;> simp [hg, hv, h1, h2, hA, hx, this] <;> ring
      · simp [hv, hu]
  unfold cut
  simp only [key, sum_add_distrib]
  have a1 : ∑ v, ∑ u, (if v = x then g u else 0) = ∑ u, g u := by
    rw [sum_comm]; simp
  have a2 : ∑ v, ∑ u, (if u = x then g v else 0) = ∑ u, g u := by simp
  rw [a1, a2, mul_sum]
  ring

theorem partial_strip_same (h : Partial G m) (S : Set (Σ r, L r)) : Partial (strip G S) m where
  nonneg := h.nonneg
  rows := h.rows
  load v := by
    refine le_trans (sum_le_sum fun u _ => mul_le_mul_of_nonneg_right ?_ (h.nonneg u)) (h.load v)
    unfold conflict
    by_cases h : u.1 ≠ v.1 ∧ (strip G S).Adj v u
    · rw [ite_eq_left h, ite_eq_left ⟨h.1, h.2.1⟩]
    · rw [ite_eq_right h]; split_ifs <;> norm_num

/-- **Restored conflicts.** Freeing the labels of `F` raises the count by a multiple of the conflicts. -/
theorem restore (h : Partial G m) (hz : ∀ r, 0 ≤ z r) {A : Finset R} {a l q : ℝ} (hl0 : 0 ≤ l)
    (hq0 : 0 ≤ q) (hal : l/2 ≤ a)
    (ha : ∀ H, Partial H m → ∀ (C : Finset R) (v : Σ r, L r), a * FreeLabel.count H m z C ≤
      FreeLabel.count H (off (nbr H v) m) z C)
    (hl : ∀ H, Partial H m → ∀ C : Finset R, ∀ k ∈ C,
      FreeLabel.count H m z (C.erase k) ≤ l * FreeLabel.count H m z C)
    (hq : ∀ H, Partial H m → ∀ C : Finset R, ∀ k ∈ C,
      q * FreeLabel.count H m z C ≤ FreeLabel.count H m z (C.erase k))
    (F : Finset (Σ r, L r)) (hF : ∀ x ∈ F, x.1 ∈ A) :
    (1 + q*(q*(a - l/2)) * (cut G m A F / 2)) * FreeLabel.count G m z A ≤
      FreeLabel.count (strip G ↑F) m z A := by
  induction F using Finset.induction_on with
  | empty =>
    have e : cut G m A ∅ = 0 := by simp [cut]
    rw [e]
    have := count_le_strip (A := A) h.nonneg hz (G := G) ((∅ : Finset (Σ r, L r)) : Set (Σ r, L r))
    linarith
  | insert x F hx ih =>
    have ih := ih fun y hy => hF y (mem_insert_of_mem hy)
    have hxA := hF x (mem_insert_self x F)
    obtain ⟨j, b⟩ := x
    set H := strip G (F : Set (Σ r, L r)) with hH
    set H' := strip G ((insert ⟨j, b⟩ F : Finset (Σ r, L r)) : Set (Σ r, L r)) with hH'
    have hP : Partial H m := partial_strip_same h _
    set A' := A.erase j with hA'
    have cg (m' : (Σ r, L r) → ℝ) : FreeLabel.count H' m' z A' = FreeLabel.count H m' z A' := by
      refine count_graph _ (fun u v hu hv => ?_) m'
      have hu' : u ≠ ⟨j, b⟩ := fun e => ne_of_mem_erase hu (by rw [e])
      have hv' : v ≠ ⟨j, b⟩ := fun e => ne_of_mem_erase hv (by rw [e])
      simp [hH, hH', strip, hu', hv']
    set N := nbr H ⟨j, b⟩ with hN
    have hd : FreeLabel.count H' m z A - FreeLabel.count H m z A =
        m ⟨j, b⟩ * (FreeLabel.count H m z A' - FreeLabel.count H (off N m) z A') := by
      rw [count_row (G := H') hxA, count_row (G := H) hxA, ← hA', cg, add_sub_add_left_eq_sub,
        ← sum_sub_distrib, sum_eq_single b]
      · have : nbr H' ⟨j, b⟩ = ∅ := nbr_strip_of_mem (by simp)
        rw [this, off_empty, cg, mul_sub]
      · intro c _ hc
        have : nbr H' ⟨j, c⟩ = nbr H ⟨j, c⟩ := by
          ext u
          have h1 : (⟨j, c⟩ : Σ r, L r) ≠ ⟨j, b⟩ := fun e => hc (by simpa using e)
          have h2 : u.1 ≠ j → u ≠ ⟨j, b⟩ := fun e e' => e (by rw [e'])
          simp only [nbr, Set.mem_ofPred_eq, hH, hH', strip, coe_insert, Set.mem_insert_iff, h1]
          tauto
        rw [this, cg, sub_self]
      · simp
    have hu : ∑ k ∈ A', mark N m k = ∑ u, if u.1 ∈ A ∧ u ∉ F then conflict G ⟨j, b⟩ u * m u else 0 := by
      rw [Fintype.sum_sigma, ← sum_subset (subset_univ A')]
      · refine sum_congr rfl fun k hk => sum_congr rfl fun c _ => ?_
        have h1 := mem_of_mem_erase hk
        by_cases h2 : k ≠ j ∧ G.Adj ⟨j, b⟩ ⟨k, c⟩ <;> by_cases h3 : (⟨k, c⟩ : Σ r, L r) ∈ F <;>
          simp_all [nbr, strip, conflict]
      · intro k _ hk
        refine sum_eq_zero fun c _ => ?_
        by_cases h1 : k ∈ A
        · have : k = j := by by_contra h2; exact hk (mem_erase.mpr ⟨h2, h1⟩)
          subst this
          simp [conflict]
        · simp [h1]
    have hu1 : ∑ k ∈ A', mark N m k ≤ 1 := load_part_le hP A' _
    have hu0 : 0 ≤ ∑ k ∈ A', mark N m k := sum_nonneg fun k _ => mark_nonneg h.nonneg _ k
    have hit := hit_ge (G := H) h.nonneg hz N (B := A') hl0 hq0 (fun k _ v => ha H hP _ v) (hl H hP)
      (fun k hk => hq H hP A' k hk) A' subset_rfl
    have e : FreeLabel.count H (off (rowsOf N A') m) z A' = FreeLabel.count H (off N m) z A' := by
      refine count_congr_mass fun u hu => ?_
      simp [off, rowsOf, hu]
    rw [e] at hit
    rw [cut_insert hx hxA, ← hu]
    set u := ∑ k ∈ A', mark N m k
    have c0 := count_nonneg' (G := H) h.nonneg hz A'
    have c1 := count_nonneg' (G := G) h.nonneg hz A
    have c2 : FreeLabel.count G m z A ≤ FreeLabel.count H m z A := count_le_strip h.nonneg hz _
    have k1 : q*(a - l/2)*u * FreeLabel.count H m z A' ≤
        FreeLabel.count H m z A' - FreeLabel.count H (off N m) z A' := by
      refine le_trans (mul_le_mul_of_nonneg_right ?_ c0) hit
      have : u^2 ≤ u := by nlinarith
      have := mul_le_mul_of_nonneg_left this (show 0 ≤ q*(l/2) by positivity)
      linarith
    have hk : 0 ≤ q*(a - l/2)*u := mul_nonneg (mul_nonneg hq0 (by linarith)) hu0
    have k2 := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left c2 hq0).trans (hq H hP A j hxA)) hk
    have k3 := mul_le_mul_of_nonneg_left (k2.trans k1) (h.nonneg ⟨j, b⟩)
    rw [← hd] at k3
    linarith

theorem room_strip (h : Partial G m) (S : Set (Σ r, L r)) (A : Finset R) :
    room G m A ≤ room (strip G S) m A := by
  refine mul_le_mul_of_nonneg_right (min_le_min_left _ (max_le_max_right _ ?_))
    (prod_nonneg fun _ _ => le_max_right _ _)
  refine sub_le_sub_left (div_le_div_of_nonneg_right (sum_le_sum fun i _ => sum_le_sum fun k _ =>
    sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (sum_le_sum fun b _ => ?_) (h.nonneg _)) zero_le_two) _
  by_cases h1 : (⟨k, b⟩ : Σ r, L r) ∈ nbr (strip G S) ⟨i, a⟩
  · rw [ite_eq_left h1, ite_eq_left (show _ ∈ nbr G ⟨i, a⟩ from ⟨h1.1, h1.2.1⟩)]
  · rw [ite_eq_right h1]; split_ifs; exacts [h.nonneg _, le_rfl]

/-- The mass of the paths of length two that start at `y` and do not end in its row. -/
noncomputable def ends (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ) (y : Σ r, L r) : ℝ :=
  ∑ x, conflict G y x * m x * ∑ u, if u.1 ≠ y.1 then conflict G x u * m u else 0

theorem mark_sum (x : Σ r, L r) (K : Finset R) :
    ∑ k ∈ K, mark (nbr G x) m k = ∑ u, if u.1 ∈ K then conflict G x u * m u else 0 := by
  rw [Fintype.sum_sigma, ← sum_subset (subset_univ K)]
  · refine sum_congr rfl fun k hk => sum_congr rfl fun c _ => ?_
    have e : conflict G x ⟨k, c⟩ = if (⟨k, c⟩ : Σ r, L r) ∈ nbr G x then 1 else 0 := by
      by_cases h : (⟨k, c⟩ : Σ r, L r) ∈ nbr G x
      · rw [ite_eq_left h]; exact ite_eq_left h
      · rw [ite_eq_right h]; exact ite_eq_right h
    rw [e]
    simp [hk]
  · intro k _ hk
    exact sum_eq_zero fun c _ => by simp [hk]

/-- Counting the paths from an end or from the centre gives the split mass. -/
theorem sum_ends : ∑ y, m y * ends G m y = splitMass G m := by
  have e (x : Σ r, L r) : pairs univ (mark (nbr G x) m) =
      ∑ y, conflict G x y * m y * ∑ u, if u.1 ≠ y.1 then conflict G x u * m u else 0 := by
    rw [pairs, Fintype.sum_sigma]
    refine sum_congr rfl fun i _ => ?_
    have h1 := mark_sum (G := G) (m := m) x (univ.erase i)
    simp only [mem_erase, mem_univ, and_true] at h1
    have h2 : mark (nbr G x) m i = ∑ a, conflict G x ⟨i, a⟩ * m ⟨i, a⟩ := by
      have h2 := mark_sum (G := G) (m := m) x {i}
      rw [sum_singleton] at h2
      rw [h2, Fintype.sum_sigma, sum_eq_single i]
      · simp
      · intro k _ hk; simp [hk]
      · simp
    rw [h1, h2, sum_mul]
  unfold splitMass ends
  simp only [e]
  have d1 (y : Σ r, L r) (f : (Σ r, L r) → ℝ) : m y * ∑ x, f x = ∑ x, m y * f x := mul_sum ..
  rw [sum_congr rfl fun y _ => d1 y _, sum_congr rfl fun y _ => d1 y _, sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [conflict_symm G y x]
  ring

theorem ends_nonneg (hm : ∀ v, 0 ≤ m v) (y : Σ r, L r) : 0 ≤ ends G m y := by
  have c (u v : Σ r, L r) : 0 ≤ conflict G u v := by unfold conflict; split_ifs <;> norm_num
  exact sum_nonneg fun x _ => mul_nonneg (mul_nonneg (c _ _) (hm _))
    (sum_nonneg fun u _ => by split_ifs; exacts [mul_nonneg (c _ _) (hm _), le_rfl])

theorem ends_le (h : Partial G m) (y : Σ r, L r) : ends G m y ≤ 1 := by
  have c (u v : Σ r, L r) : 0 ≤ conflict G u v := by unfold conflict; split_ifs <;> norm_num
  refine le_trans (sum_le_sum fun x _ => mul_le_of_le_one_right (mul_nonneg (c _ _) (h.nonneg _)) ?_) (h.load y)
  refine le_trans (sum_le_sum fun u _ => ?_) (h.load x)
  split_ifs; exacts [le_rfl, mul_nonneg (c _ _) (h.nonneg _)]

/-- The gain from restored conflicts. -/
noncomputable def gain2 (r : ℝ) : ℝ := (1-r)/2 * (r/(1+r^2))^2 * ((1-r) - r/(1-r^2)/2)

theorem half_rate {r : ℝ} (hr : 0 < r) (h2 : r ≤ 1/2) : r/(1-r^2)/2 ≤ 1-r := by
  have : 0 < 1-r^2 := by nlinarith
  rw [div_div, div_le_iff₀ (by positivity)]
  nlinarith

theorem gain2_nonneg {r : ℝ} (hr : 0 < r) (h2 : r ≤ 1/2) : 0 ≤ gain2 r :=
  mul_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (sub_nonneg.mpr (half_rate hr h2))

/-- **Avoidance with both gains.** -/
theorem avoid_both {r : ℝ} (hr : 0 < r) (h2 : r ≤ 1/2) (h : Partial G m) (y : Σ r, L r) {n : ℕ}
    (hA : #((univ : Finset R).erase y.1) = n+1) (hn1 : 1 ≤ n) {η : ℝ} (hη : 0 ≤ η) (hη1 : η ≤ r/3) :
    ((1-r) + del r #((univ : Finset R).erase y.1) * room G m (univ.erase y.1) +
      del r #((univ : Finset R).erase y.1) * (1 - ∑ i ∈ univ.erase y.1, mark (nbr G y) m i) +
      (η * (1 - ∑ i ∈ univ.erase y.1, mark (nbr G y) m i) + gain r * pairs (univ.erase y.1) (mark (nbr G y) m) + gain2 r * ends G m y)) *
        FreeLabel.count G m (vac (r/(1-r)) m) (univ.erase y.1) ≤
      FreeLabel.count G (off (nbr G y) m) (vac (r/(1-r)) m) (univ.erase y.1) := by
  have h1 : r < 1 := by linarith
  have hs : 0 < r/(1-r) := div_pos hr (by linarith)
  have hs1 : r/(1-r) ≤ 1 := by rw [div_le_iff₀ (by linarith)]; linarith
  have hgood := avoid (L := L) hs (scalar_below hs hs1)
  have hz (k : R) : 0 ≤ vac (r/(1-r)) m k := (vac_pos hs h.rows k).le
  have ha1 : 0 < 1 - r^2 := by nlinarith
  set A := (univ : Finset R).erase y.1 with hAd
  set F : Finset (Σ r, L r) := univ.filter (· ∈ nbr G y) with hF
  have hFc : (F : Set (Σ r, L r)) = nbr G y := by ext; simp [hF]
  have res := restore (A := A) h hz (a := 1-r) (l := r/(1-r^2)) (q := r/(1+r^2)) (by positivity) (by positivity)
    (half_rate hr h2)
    (fun H hH C v => by
      have := (hgood C H m hH (nbr H v) (load_part_le hH univ v)).1
      have e : 1 + r/(1-r) = 1/(1-r) := by have : 1-r ≠ 0 := by linarith
                                           field_simp; ring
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
    F (fun x hx => mem_erase.mpr ⟨(by simpa [hF] using hx : x ∈ nbr G y).1, mem_univ _⟩)
  rw [hFc] at res
  have sp := split_avoid hr h2 hA hn1 (partial_strip_same h (nbr G y)) (nbr G y) (load_part_le h A y) hη hη1
  rw [count_strip_off] at sp
  refine le_trans ?_ sp
  set X := FreeLabel.count G m (vac (r/(1-r)) m) A with hX
  set Y := FreeLabel.count (strip G (nbr G y)) m (vac (r/(1-r)) m) A with hY
  have hX0 : 0 ≤ X := count_nonneg' h.nonneg hz A
  have hXY : X ≤ Y := count_le_strip h.nonneg hz _
  have hc : ends G m y ≤ cut G m A F := by
    refine sum_le_sum fun x _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun u _ => ?_
    have c (u v : Σ r, L r) : 0 ≤ conflict G u v := by unfold conflict; split_ifs <;> norm_num
    by_cases hx : x ∈ nbr G y
    · have e : conflict G y x = 1 := ite_eq_left hx
      have hxA : x.1 ∈ A := mem_erase.mpr ⟨hx.1, mem_univ _⟩
      by_cases hu : u.1 ≠ y.1
      · have : u.1 ∈ A := mem_erase.mpr ⟨hu, mem_univ _⟩
        rw [ite_eq_left hu, ite_eq_left ⟨⟨hxA, this⟩, Or.inl (by simpa [hF] using hx)⟩, e]
        linarith
      · rw [ite_eq_right hu, mul_zero]
        split_ifs; exacts [mul_nonneg (mul_nonneg (c _ _) (h.nonneg _)) (h.nonneg _), le_rfl]
    · have e : conflict G y x = 0 := ite_eq_right hx
      rw [e, zero_mul, zero_mul]
      split_ifs; exacts [mul_nonneg (mul_nonneg (c _ _) (h.nonneg _)) (h.nonneg _), le_rfl]
  have hd := (del_pos hr #A).le
  have hrs := room_strip h (nbr G y) A
  have hr0 : 0 ≤ room G m A := (room_bounds (G := G) h.rows A).1
  have hP := mul_nonneg (gain_nonneg hr h2) (pairs_nonneg (A := A) (mark_nonneg h.nonneg (nbr G y)))
  have hs2 := mul_nonneg (add_nonneg hd hη) (sub_nonneg.mpr (load_part_le h A y))
  have h3 : gain2 r * ends G m y * X ≤ (1-r) * (Y - X) := by
    have k0 : 0 ≤ r/(1+r^2)*(r/(1+r^2)*((1-r) - r/(1-r^2)/2)) :=
      mul_nonneg (by positivity) (mul_nonneg (by positivity) (sub_nonneg.mpr (half_rate hr h2)))
    have k1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc k0) hX0
    have k2 : r/(1+r^2)*(r/(1+r^2)*((1-r) - r/(1-r^2)/2)) * ends G m y * X ≤ 2*(Y - X) := by linarith
    have k3 := mul_le_mul_of_nonneg_left k2 (show 0 ≤ (1-r)/2 by linarith)
    unfold gain2
    linarith
  have h4 := mul_nonneg (add_nonneg (add_nonneg (mul_nonneg hd hr0) hs2) hP) (sub_nonneg.mpr hXY)
  have h5 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrs hd) (hX0.trans hXY)
  linarith

/-- The sum of both gains. -/
noncomputable def both (r : ℝ) : ℝ := gain r + gain2 r

theorem both_nonneg {r : ℝ} (hr : 0 < r) (h2 : r ≤ 1/2) : 0 ≤ both r :=
  add_nonneg (gain_nonneg hr h2) (gain2_nonneg hr h2)

theorem both_le {r : ℝ} (hr : 0 < r) (h2 : r ≤ 1/2) : 2 * both r ≤ r/3 := by
  have h1 : 0 < 1-r := by linarith
  have a1 : (r/(1+r^2))^2 ≤ r^2 := pow_le_pow_left₀ (by positivity)
    (div_le_self hr.le (by nlinarith [sq_nonneg r])) 2
  have a2 : (1-r) - r/(1-r^2)/2 ≤ (1-r) - r/2 := by
    have : 0 < 1-r^2 := by nlinarith
    have : r ≤ r/(1-r^2) := by rw [le_div_iff₀ this]; nlinarith [pow_pos hr 3]
    linarith
  have a3 : gain2 r ≤ (1-r)/2*r^2*((1-r) - r/2) := by
    unfold gain2
    exact mul_le_mul (mul_le_mul_of_nonneg_left a1 (by linarith)) a2 (sub_nonneg.mpr (half_rate hr h2))
      (by positivity)
  have a4 : r*((1-2*r)*((2-r)/2) + (1-r)*((1-r) - r/2)) ≤ 1/3 := by
    nlinarith [mul_nonneg hr.le (sq_nonneg (r - 1/4)), sq_nonneg (r - 1/4)]
  have := mul_le_mul_of_nonneg_left a4 hr.le
  unfold both gain
  linarith

/-- **The gain for `r ≤ 1/2`**, as a multiple of the defect. -/
theorem occ_gain {r t : ℝ} (hr : 0 < r) (h2 : r ≤ 1/2) (hG : IsSystem G m) (hR : 3 ≤ Fintype.card R)
    (hrt : t = r/(1-r)^2) :
    1/t * (both r / ((1/r - r + 2*del r 2)*(1/r - r + 2*del r 2 + 4*both r))) *
      defect G m ≤ ∑ i, (occupancy G m t i - ringOcc (Fintype.card R) t) := by
  have hm := isSystem_partial hG
  have g1 := gain_nonneg hr h2
  have g2 := gain2_nonneg hr h2
  have g3 := both_nonneg hr h2
  have hu (y : Σ r, L r) := mark_nonneg hm.nonneg (nbr G y)
  have hz (y : Σ r, L r) : mark (nbr G y) m y.1 = 0 := sum_eq_zero fun b _ => ite_eq_right fun h => h.1 rfl
  have hse (y : Σ r, L r) : ∑ i ∈ univ.erase y.1, mark (nbr G y) m i = ∑ i, mark (nbr G y) m i := by
    rw [← sum_erase_add univ _ (mem_univ y.1), hz, add_zero]
  have hpe (y : Σ r, L r) : pairs (univ.erase y.1) (mark (nbr G y) m) = pairs univ (mark (nbr G y) m) := by
    unfold pairs
    rw [← sum_erase_add univ _ (mem_univ y.1), hz, zero_mul, add_zero]
    refine sum_congr rfl fun k _ => ?_
    rcases eq_or_ne k y.1 with rfl | hk
    · rw [hz, zero_mul, zero_mul]
    rw [erase_right_comm, ← sum_erase_add (univ.erase k) _ (mem_erase.mpr ⟨hk.symm, mem_univ y.1⟩), hz,
      add_zero]
  have hl (y : Σ r, L r) := load_part_le hm univ y
  have hp1 (y : Σ r, L r) : pairs univ (mark (nbr G y) m) ≤ ∑ i, mark (nbr G y) m i := by
    refine sum_le_sum fun k _ => mul_le_of_le_one_right (hu y k) ?_
    exact (sum_le_sum_of_subset_of_nonneg (erase_subset k univ) fun j _ _ => hu y j).trans (hl y)
  have hp2 (y : Σ r, L r) : ends G m y ≤ ∑ i, mark (nbr G y) m i := by
    have c (u v : Σ r, L r) : 0 ≤ conflict G u v := by unfold conflict; split_ifs <;> norm_num
    rw [mark_nbr]
    refine sum_le_sum fun x _ => mul_le_of_le_one_right (mul_nonneg (c _ _) (hm.nonneg _)) ?_
    refine le_trans (sum_le_sum fun u _ => ?_) (hm.load x)
    split_ifs; exacts [le_rfl, mul_nonneg (c _ _) (hm.nonneg _)]
  have := occ_of (e := fun y => 2*both r * (1 - ∑ i, mark (nbr G y) m i) +
      gain r * pairs univ (mark (nbr G y) m) + gain2 r * ends G m y)
    (p := 2*both r) hr h2 hG hR hrt
    (fun y => add_nonneg (add_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr (hl y)))
      (mul_nonneg g1 (pairs_nonneg (hu y)))) (mul_nonneg g2 (ends_nonneg hm.nonneg y)))
    (fun y => by
      have k1 := mul_le_mul_of_nonneg_left (hp1 y) g1
      have k2 := mul_le_mul_of_nonneg_left (hp2 y) g2
      have k3 := mul_nonneg g3 (sum_nonneg fun i (_ : i ∈ univ) => hu y i)
      have k4 : both r * ∑ i, mark (nbr G y) m i = gain r * ∑ i, mark (nbr G y) m i +
        gain2 r * ∑ i, mark (nbr G y) m i := by unfold both; ring
      linarith)
    (fun i a => by
      have hc : #((univ : Finset R).erase i) = (Fintype.card R - 2) + 1 := by
        rw [card_erase_of_mem (mem_univ i), card_univ]; omega
      have := avoid_both hr h2 hm ⟨i, a⟩ hc (by omega) (η := 2*both r) (by positivity) (both_le hr h2)
      rw [hpe] at this
      have e := hse ⟨i, a⟩
      simp only at this e ⊢
      rwa [e] at this ⊢)
  refine le_trans (le_of_eq ?_) this
  have e : ∑ y, m y * (2*both r * (1 - ∑ i, mark (nbr G y) m i) +
      gain r * pairs univ (mark (nbr G y) m) + gain2 r * ends G m y) = both r * defect G m := by
    have a1 : gain r * splitMass G m = ∑ y, m y * (gain r * pairs univ (mark (nbr G y) m)) := by
      rw [splitMass, mul_sum]; exact sum_congr rfl fun y _ => by ring
    have a2 : gain2 r * splitMass G m = ∑ y, m y * (gain2 r * ends G m y) := by
      rw [← sum_ends, mul_sum]; exact sum_congr rfl fun y _ => by ring
    have a3 : 2*both r * spareMass G m = ∑ y, m y * (2*both r * (1 - ∑ i, mark (nbr G y) m i)) := by
      rw [spareMass, mul_sum]; exact sum_congr rfl fun y _ => by ring
    have a4 : both r * defect G m = 2*both r * spareMass G m + gain r * splitMass G m +
        gain2 r * splitMass G m := by unfold defect both; ring
    rw [a4, a1, a2, a3, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun y _ => by ring
  rw [e]
  ring

end Weight
