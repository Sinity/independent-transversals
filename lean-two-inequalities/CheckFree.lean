module

public import FreeDefinitions
public import FreeLabel.Forest
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
import FreeLabel.Minimum
import FreeLabel.Restrict
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic

/-!
# Free labels

The definitions are in `Definitions.lean` and `FreeDefinitions.lean`. The numbers are those of the
paper "Two inequalities for counting independent transversals".

* Theorem 6.1: `star`, with `count_eq` for `g_r = z_r + h_r`.
* Theorem 6.3: `parts_sum`, `parts_row` and `parts_prod`. `smallParts_of_forest` and
  `smallParts_of_mass` show that forests and a wider class satisfy its condition; `forest_sum`,
  `forest_row` and `forest_prod` are the results for forests.
* From (6.4) to (6.2): `sum_blocked_le_of_pathIneq`; to one good row: `goodRow_of_pathIneq`.
* Proposition 6.6, for one system whose sets of rows all satisfy the inequality:
  (a) `ring_bound` and `two_le_of_ringIneq`, (b) `path_bound` and `one_le_of_goodRow`,
  (c) `sharp_bound` and `two_le_of_sharpIneq`.
* What Proposition 6.6 gives for graphs, if all systems satisfy one of the inequalities:
  `transversals_of_goodRow`, `transversals_of_pathIneq`, `transversals_of_ringIneq` and
  `transversals_of_sharpIneq`.
-/

public section

open Finset
open scoped Classical

universe u v

/-! ### The definitions of the proofs -/

namespace CheckFree

variable {R : Type u} {L : R → Type v} [Fintype R] [∀ r, Fintype (L r)]
  {G : SimpleGraph (Σ r, L r)} {m : (Σ r, L r) → ℝ} {z : R → ℝ}

theorem sum_eq_total (A : Finset R) (f : (∀ r, Option (L r)) → ℝ) :
    ∑ x with IsChoice G A x, weight m z A x * f x = FreeLabel.total G m z A f := by
  rw [FreeLabel.total, sum_filter]
  refine sum_congr rfl fun x _ ↦ ?_
  have h1 : IsChoice G A x ↔ (∀ r ∉ A, x r = none) ∧ FreeLabel.Compatible G x :=
    and_congr_right fun _ ↦
      ⟨fun h r s hrs a ha b hb ↦ h r s hrs a b ha hb, fun h r s hrs a b ha hb ↦ h r s hrs a ha b hb⟩
  by_cases hx : ∀ r ∉ A, x r = none
  · have h2 : ∏ r, FreeLabel.factor m z A r (x r) = weight m z A x := by
      rw [weight, ← prod_subset (subset_univ A) fun r _ hr ↦ by
        rw [hx r hr, FreeLabel.factor, ite_eq_right hr]]
      refine prod_congr rfl fun r hr ↦ ?_
      cases x r <;> simp [FreeLabel.factor, hr]
    rw [h2]
    by_cases hc : FreeLabel.Compatible G x
    · rw [ite_eq_left (h1.mpr ⟨hx, hc⟩), ite_eq_left hc]
    · rw [ite_eq_right fun h ↦ hc (h1.mp h).2, ite_eq_right hc, zero_mul]
  · rw [ite_eq_right fun h ↦ hx (h1.mp h).1]
    push Not at hx
    obtain ⟨r, hr, hx⟩ := hx
    simp [FreeLabel.prod_factor_eq_zero hr hx]

theorem count_eq_count (A : Finset R) : count G m z A = FreeLabel.count G m z A := by
  rw [count, FreeLabel.count, ← sum_eq_total]
  simp only [mul_one]

theorem freeMean_eq (k : ℕ) (r : R) : freeMean G m z k r =
    FreeLabel.total G m z (univ.erase r) (fun x ↦ FreeLabel.freeMass G m r 1 x ^ k) /
      FreeLabel.count G m z (univ.erase r) := by
  rw [freeMean, count_eq_count, sum_eq_total]
  congr 2
  funext x
  congr 1
  rw [freeMass, sum_filter, FreeLabel.freeMass]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [FreeLabel.isFree, Pi.one_apply, mul_one, mul_ite, mul_one, mul_zero]
  by_cases h : FreeLabel.Free G x ⟨r, a⟩
  · rw [ite_eq_left h]
    exact ite_eq_left h
  · rw [ite_eq_right h]
    exact ite_eq_right h

theorem load (hG : IsSystem G m) (v : Σ r, L r) :
    ∑ u, FreeLabel.conflict G v u * m u ≤ 1 := by
  simpa only [FreeLabel.conflict, ite_mul, one_mul, zero_mul, sum_filter] using hG.conflicts v

theorem count_pos (hG : IsSystem G m) {z : R → ℝ} (hz : ∀ r, 0 < z r) (A : Finset R) :
    0 < count G m z A := by
  rw [count_eq_count]
  exact FreeLabel.count_pos hG.nonneg hz A

omit [Fintype R] [∀ r, Fintype (L r)] in
theorem rowGraph_adj (u v : Σ r, L r) (h : G.Adj u v) (hne : u.1 ≠ v.1) :
    (rowGraph G).Adj u.1 v.1 :=
  (SimpleGraph.fromRel_adj _ _ _).mpr ⟨hne, Or.inl ⟨u.2, v.2, h⟩⟩

omit [Fintype R] [∀ r, Fintype (L r)] in
theorem supp_eq_iff {i r s : R} : ((withoutRow G i).connectedComponentMk r).supp =
    ((withoutRow G i).connectedComponentMk s).supp ↔ (withoutRow G i).Reachable s r := by
  rw [SimpleGraph.ConnectedComponent.supp_inj, SimpleGraph.ConnectedComponent.eq,
    SimpleGraph.reachable_comm]

/-- The blocked mass, written in two ways. -/
theorem sum_blocked {i : R} {x : ∀ r, Option (L r)} (hx : x i = none) :
    ∑ a with ∃ r b, x r = some b ∧ G.Adj ⟨i, a⟩ ⟨r, b⟩, m ⟨i, a⟩ =
      ∑ a, m ⟨i, a⟩ * (1 - FreeLabel.isFree G ⟨i, a⟩ x) := by
  rw [sum_filter]
  refine sum_congr rfl fun a _ ↦ ?_
  have h : (∃ r b, x r = some b ∧ G.Adj ⟨i, a⟩ ⟨r, b⟩) ↔ ¬ FreeLabel.Free G x ⟨i, a⟩ := by
    unfold FreeLabel.Free
    push Not
    refine exists_congr fun r ↦ ⟨?_, ?_⟩
    · rintro ⟨b, hb, hadj⟩
      refine ⟨?_, b, hb, hadj⟩
      rintro rfl
      simp [hx] at hb
    · rintro ⟨-, b, hb, hadj⟩
      exact ⟨b, hb, hadj⟩
  by_cases hf : FreeLabel.Free G x ⟨i, a⟩
  · rw [ite_eq_right fun h' ↦ h.mp h' hf, FreeLabel.isFree, ite_eq_left hf, sub_self, mul_zero]
  · rw [ite_eq_left (h.mpr hf), FreeLabel.isFree, ite_eq_right hf, sub_zero, mul_one]

theorem parts (h : SmallParts G m) :
    FreeLabel.Parts G m fun i r ↦ ((withoutRow G i).connectedComponentMk r).supp := by
  refine ⟨fun i r s hr hs hne a b hadj ↦ hne ?_, fun i k x hc hx ↦ ?_⟩
  · refine supp_eq_iff.mpr (SimpleGraph.Adj.reachable ?_)
    have hrs : s ≠ r := by
      rintro rfl
      exact hne rfl
    rw [withoutRow, SimpleGraph.deleteEdges_adj]
    refine ⟨rowGraph_adj _ _ hadj.symm hrs, fun h ↦ ?_⟩
    rcases Sym2.mem_iff.mp h.2 with h | h
    exacts [hs h.symm, hr h.symm]
  · rw [← sum_blocked (hx i (Or.inl rfl))]
    by_cases hall : ∀ r, x r = none
    · simp [hall]
    push Not at hall
    obtain ⟨s, hs⟩ := hall
    have hsi : s ≠ i := fun e ↦ hs (hx s (Or.inl e))
    have hsk : ((withoutRow G i).connectedComponentMk s).supp = k := by
      by_contra hsk
      exact hs (hx s (Or.inr hsk))
    refine h i s hsi x ⟨fun r hr ↦ hx r ?_, fun r t hrt a b ha hb ↦ hc r t hrt a ha b hb⟩
    by_contra! hr'
    refine hr (mem_filter.mpr ⟨mem_univ r, hr'.1, supp_eq_iff.mp (hr'.2.trans hsk.symm)⟩)

theorem comap (hG : IsSystem G m) (A : Finset R) :
    IsSystem (G.comap (rowsOf A)) (m ∘ rowsOf A) := by
  refine ⟨fun v ↦ hG.nonneg _, fun r ↦ hG.rows r, fun v ↦ ?_⟩
  refine (le_of_eq ?_).trans
    ((FreeLabel.sum_conflict_inner (G := G) (A := A) hG.nonneg v).trans (load hG _))
  rw [sum_filter]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [FreeLabel.conflict, ite_mul, one_mul, zero_mul]
  congr

theorem count_comap (A : Finset R) (z : R → ℝ) :
    count (G.comap (rowsOf A)) (m ∘ rowsOf A) (fun r ↦ z r) univ = FreeLabel.count G m z A := by
  rw [count_eq_count, univ_eq_attach]
  refine (FreeLabel.count_map (G := G) (m := m) (z := z) (A := A) _).symm.trans ?_
  rw [attach_map_val]

theorem count_comap_erase (A : Finset R) (z : R → ℝ) (_ : DecidableEq {r // r ∈ A})
    (i : {r // r ∈ A}) :
    count (G.comap (rowsOf A)) (m ∘ rowsOf A) (fun r ↦ z r) (univ.erase i) =
      FreeLabel.count G m z (A.erase i) := by
  rw [count_eq_count]
  refine (FreeLabel.count_map (G := G) (m := m) (z := z) (A := A) _).symm.trans ?_
  congr 1
  ext r
  simp [and_comm]

theorem sinhRatio_eq {t : ℝ} (ht : 0 < t) (n : ℕ) : sinhRatio n t = FreeLabel.ratio (t + 2) n :=
  (FreeLabel.ratio_eq_root ht n).symm

theorem plainCount_eq (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ) :
    plainCount G m = FreeLabel.count G m 0 univ := by
  rw [← count_eq_count, plainCount, count]
  refine sum_of_injOn (fun x r ↦ some (x r)) (fun x _ y _ hxy ↦ ?_) (fun x hx ↦ ?_)
    (fun y _ hy ↦ ?_) fun x _ ↦ ?_
  · exact funext fun r ↦ Option.some_injective _ (congrFun hxy r)
  · have hx' := (mem_filter.mp (mem_coe.mp hx)).2
    refine mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, by simp, ?_⟩)
    rintro r s hrs a b ⟨⟩ ⟨⟩
    exact hx' r s hrs
  · by_contra hne
    refine hy ?_
    have hsome : ∀ r, ∃ a, y r = some a := fun r ↦ by
      rw [← Option.ne_none_iff_exists']
      intro hr
      exact hne (prod_eq_zero (mem_univ r) (by simp [hr]))
    choose x hx using hsome
    rename_i hy'
    refine ⟨x, mem_coe.mpr (mem_filter.mpr ⟨mem_univ x, fun r s hrs ↦ ?_⟩), ?_⟩
    · exact (mem_filter.mp hy').2.2 r s hrs _ _ (hx r) (hx s)
    · exact funext fun r ↦ (hx r).symm
  · exact prod_congr rfl fun r _ ↦ rfl

variable {d : ℕ}

/-- Every label gets the mass `1 / d`. -/
theorem isSystem_of_graph (hd : 0 < d) (G : SimpleGraph (Σ r, L r))
    (rows : ∀ r, Fintype.card (L r) = 2 * d)
    (degree : ∀ v : Σ r, L r, #{u | u.1 ≠ v.1 ∧ G.Adj v u} ≤ d) :
    IsSystem G fun _ ↦ 1 / d := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  refine ⟨fun _ ↦ by positivity, fun r ↦ ?_, fun v ↦ ?_⟩
  · rw [sum_const, card_univ, rows, nsmul_eq_mul]
    push_cast
    field_simp
  · rw [sum_const, nsmul_eq_mul, mul_one_div, div_le_one hd']
    exact_mod_cast degree v

theorem plainCount_graph (hd : 0 < d) (G : SimpleGraph (Σ r, L r)) :
    plainCount G (fun _ ↦ 1 / d) * d ^ Fintype.card R =
      #{x : ∀ r, L r | ∀ r s, r ≠ s → ¬ G.Adj ⟨r, x r⟩ ⟨s, x s⟩} := by
  have hd' : (d : ℝ) ≠ 0 := by positivity
  rw [plainCount, sum_const, prod_const, card_univ, nsmul_eq_mul, mul_assoc, ← mul_pow,
    one_div_mul_cancel hd', one_pow, mul_one]

end CheckFree

open CheckFree

section OneSystem

variable {R : Type u} {L : R → Type v} [Fintype R] [∀ r, Fintype (L r)]
  {G : SimpleGraph (Σ r, L r)} {m : (Σ r, L r) → ℝ}

theorem count_eq (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ) (hG : IsSystem G m)
    (z : R → ℝ) (hz : ∀ r, 0 < z r) (r : R) :
    count G m z univ / count G m z (univ.erase r) = z r + freeMean G m z 1 r := by
  have h := (FreeLabel.count_pos (G := G) hG.nonneg hz (univ.erase r)).ne'
  simp only [freeMean_eq, count_eq_count, pow_one]
  rw [FreeLabel.count_eq_add (mem_univ r), add_div, mul_div_cancel_right₀ _ h]

theorem star (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ) (hG : IsSystem G m)
    (z : R → ℝ) (hz : ∀ r, 0 < z r) :
    0 ≤ ∑ r, (freeMean G m z 2 r - freeMean G m z 1 r - z r * (2 - freeMean G m z 1 r)) /
      (count G m z univ / count G m z (univ.erase r)) := by
  have hZ := FreeLabel.count_pos (G := G) hG.nonneg hz univ
  have h1 := FreeLabel.star (G := G) hG.nonneg (fun r ↦ (hz r).le) hG.rows (load hG) univ
  rw [← sub_nonneg, ← sum_sub_distrib] at h1
  refine (div_nonneg h1 hZ.le).trans_eq ?_
  rw [sum_div]
  refine sum_congr rfl fun r _ ↦ ?_
  have hC := (FreeLabel.count_pos (G := G) hG.nonneg hz (univ.erase r)).ne'
  have hZ' := hZ.ne'
  simp only [freeMean_eq, count_eq_count, pow_one]
  rw [FreeLabel.count_eq_add (mem_univ r)] at hZ' ⊢
  field_simp
  ring

theorem smallParts_of_forest (hG : IsSystem G m) (forest : (rowGraph G).IsAcyclic) :
    SmallParts G m := by
  intro i s _ x hx
  have hr : ∀ r, r = i ∨ ((withoutRow G i).connectedComponentMk r).supp ≠
      ((withoutRow G i).connectedComponentMk s).supp → x r = none := by
    intro r hr
    refine hx.1 r fun hr' ↦ ?_
    obtain ⟨-, h1, h2⟩ := mem_filter.mp hr'
    exact hr.elim h1 fun h ↦ h (supp_eq_iff.mpr h2)
  rw [sum_blocked (hr i (Or.inl rfl))]
  exact (FreeLabel.parts_of_isAcyclic forest rowGraph_adj hG.nonneg hG.conflicts).blocked_le i _ x
    (fun r t hrt a ha b hb ↦ hx.2 r t hrt a b ha hb) hr

theorem smallParts_of_mass (hG : IsSystem G m) (small : ∀ i s, s ≠ i →
    ∑ a with ∃ u : Σ r, L r, u.1 ≠ i ∧ (withoutRow G i).Reachable s u.1 ∧ G.Adj ⟨i, a⟩ u,
      m ⟨i, a⟩ ≤ 1) : SmallParts G m := by
  intro i s hs x hx
  refine le_trans (sum_le_sum_of_subset_of_nonneg (fun a ha ↦ ?_) fun a _ _ ↦ hG.nonneg _)
    (small i s hs)
  obtain ⟨-, r, b, hb, hadj⟩ := mem_filter.mp ha
  have hr : r ∈ ({r | r ≠ i ∧ (withoutRow G i).Reachable s r} : Finset R) := by
    by_contra hr
    simp [hx.1 r hr] at hb
  obtain ⟨-, h1, h2⟩ := mem_filter.mp hr
  exact mem_filter.mpr ⟨mem_univ a, ⟨r, b⟩, h1, h2, hadj⟩

theorem parts_sum (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ) (hG : IsSystem G m)
    (small : SmallParts G m) (z : R → ℝ) (hz : ∀ r, 0 < z r) :
    0 ≤ ∑ r, (count G m z univ / count G m z (univ.erase r) -
      (z r ^ 2 + 4 * z r) / (count G m z univ / count G m z (univ.erase r))) := by
  simp only [count_eq_count, div_div_eq_mul_div, mul_div_assoc]
  exact (parts small).sum_sub_nonneg hG.nonneg hz hG.rows (load hG) univ

theorem parts_row [Nonempty R] (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ)
    (hG : IsSystem G m) (small : SmallParts G m) (z : R → ℝ) (hz : ∀ r, 0 < z r) :
    ∃ r, √(z r ^ 2 + 4 * z r) ≤ count G m z univ / count G m z (univ.erase r) := by
  obtain ⟨r, -, hr⟩ := (parts small).exists_good_row hG.nonneg hz hG.rows (load hG) univ_nonempty
  have hC := FreeLabel.count_pos (G := G) hG.nonneg hz (univ.erase r)
  have hZ := FreeLabel.count_pos (G := G) hG.nonneg hz univ
  refine ⟨r, ?_⟩
  simp only [count_eq_count]
  have h := one_div_le_one_div_of_le (div_pos hC hZ) hr
  rwa [one_div_one_div, one_div_div] at h

theorem parts_prod (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ) (hG : IsSystem G m)
    (small : SmallParts G m) (z : R → ℝ) (hz : ∀ r, 0 < z r) :
    ∏ r, (z r + 2 + √(z r ^ 2 + 4 * z r)) / 2 ≤ count G m z univ := by
  rw [count_eq_count]
  exact (parts small).prod_root_le_count hG.nonneg hG.rows (load hG) fun r ↦ (hz r).le

theorem forest_sum (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ) (hG : IsSystem G m)
    (forest : (rowGraph G).IsAcyclic) (z : R → ℝ) (hz : ∀ r, 0 < z r) :
    0 ≤ ∑ r, (count G m z univ / count G m z (univ.erase r) -
      (z r ^ 2 + 4 * z r) / (count G m z univ / count G m z (univ.erase r))) :=
  parts_sum G m hG (smallParts_of_forest hG forest) z hz

theorem forest_row [Nonempty R] (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ)
    (hG : IsSystem G m) (forest : (rowGraph G).IsAcyclic) (z : R → ℝ) (hz : ∀ r, 0 < z r) :
    ∃ r, √(z r ^ 2 + 4 * z r) ≤ count G m z univ / count G m z (univ.erase r) :=
  parts_row G m hG (smallParts_of_forest hG forest) z hz

theorem forest_prod (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ) (hG : IsSystem G m)
    (forest : (rowGraph G).IsAcyclic) (z : R → ℝ) (hz : ∀ r, 0 < z r) :
    ∏ r, (z r + 2 + √(z r ^ 2 + 4 * z r)) / 2 ≤ count G m z univ :=
  parts_prod G m hG (smallParts_of_forest hG forest) z hz

theorem goodRow_of_pathIneq [Nonempty R] (hG : IsSystem G m) {z : R → ℝ} (hz : ∀ r, 0 < z r)
    (h : PathIneq G m z) : GoodRow G m z := by
  by_contra hne
  unfold GoodRow at hne
  push Not at hne
  refine h.not_gt (sum_neg (fun r _ ↦ ?_) univ_nonempty)
  have hg := div_pos (count_pos hG hz univ) (count_pos hG hz (univ.erase r))
  have hzr := hz r
  have h2 := (Real.lt_sqrt hg.le).mp (hne r)
  rw [sub_neg, lt_div_iff₀ hg]
  linarith

theorem sum_blocked_le_of_pathIneq (hG : IsSystem G m) {z : R → ℝ} (hz : ∀ r, 0 < z r)
    (h : PathIneq G m z) : ∑ r, (2 - freeMean G m z 1 r) ≤ 2 * ∑ r, 1 / lam (z r) := by
  rw [mul_sum, ← sub_nonneg, ← sum_sub_distrib]
  refine nonneg_of_mul_nonneg_right (a := 2) (h.trans ?_) two_pos
  rw [mul_sum]
  refine sum_le_sum fun r _ ↦ ?_
  have hg := div_pos (count_pos hG hz univ) (count_pos hG hz (univ.erase r))
  have hzr := hz r
  have h1 := count_eq G m hG z hz r
  have h2 : lam (z r) + 1 / lam (z r) = z r + 2 := FreeLabel.root_add_inv hzr.le
  have h3 := Real.sq_sqrt (by positivity : 0 ≤ z r ^ 2 + 4 * z r)
  have h4 : 2 * (1 / lam (z r)) - (2 - freeMean G m z 1 r) =
      count G m z univ / count G m z (univ.erase r) - √(z r ^ 2 + 4 * z r) := by
    have : 2 * lam (z r) = z r + 2 + √(z r ^ 2 + 4 * z r) := by
      unfold lam
      ring
    linarith
  rw [h4]
  generalize √(z r ^ 2 + 4 * z r) = s at h3
  rw [← h3]
  generalize count G m z univ / count G m z (univ.erase r) = g at hg
  have h5 : 2 * (g - s) - (g - s ^ 2 / g) = (g - s) ^ 2 / g := by
    field_simp
    ring
  linarith [div_nonneg (sq_nonneg (g - s)) hg.le]

/-- **Comparison with the ring.** -/
theorem ring_bound (hG : IsSystem G m)
    (h : ∀ A : Finset R, A.Nonempty → ∀ z : {r // r ∈ A} → ℝ, (∀ r, 0 < z r) →
      RingIneq (G.comap (rowsOf A)) (m ∘ rowsOf A) z)
    {z : R → ℝ} (hz : ∀ r, 0 < z r) :
    ∏ r, (lam (z r) ^ Fintype.card R + (1 / lam (z r)) ^ Fintype.card R) ^
      (1 / Fintype.card R : ℝ) ≤ count G m z univ := by
  cases isEmpty_or_nonempty R
  · simp [count, IsChoice, weight]
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card R = n + 1 := ⟨_, (Nat.sub_add_cancel Fintype.card_pos).symm⟩
  obtain ⟨c, hc, hcz⟩ := FreeLabel.exists_pos_le hz
  rw [hn, count_eq_count]
  refine (le_of_eq ?_).trans (FreeLabel.prod_ringValue_le_count (n := n) hc hG.nonneg
    (fun A hA w hw ↦ ?_) hcz)
  · exact prod_congr rfl fun r _ ↦ by rw [FreeLabel.ringValue_eq_root (hz r).le]; rfl
  have hw0 : ∀ r, 0 < w r := fun r ↦ hc.trans_le (hw r)
  have : Nonempty {r // r ∈ A} := hA.to_subtype
  have h1 := h A hA (fun r ↦ w r) fun r ↦ hw0 r
  rw [RingIneq, mul_sum, Fintype.card_coe] at h1
  obtain ⟨i, -, hi⟩ := exists_le_of_sum_le univ_nonempty h1
  refine ⟨i, i.2, ?_⟩
  have h2 := count_eq _ _ (comap hG A) (fun r ↦ w r) (fun r ↦ hw0 r) i
  rw [count_comap, count_comap_erase] at h2
  rw [sinhRatio_eq (hw0 i)] at hi
  have h3 : FreeLabel.ratio (w i + 2) (A.card - 1) ≤ FreeLabel.ratio (w i + 2) n :=
    FreeLabel.ratio_mono (by linarith [hw0 i]) (by have := card_le_univ A; omega)
  have h4 := FreeLabel.ratio_lt_one (by linarith [hw0 i] : 2 ≤ w i + 2) n
  rw [← one_div_div]
  exact one_div_le_one_div_of_le (by linarith [hw0 i]) (by linarith)

/-- **Comparison with an infinite path.** -/
theorem path_bound (hG : IsSystem G m)
    (h : ∀ A : Finset R, A.Nonempty → ∀ z : {r // r ∈ A} → ℝ, (∀ r, 0 < z r) →
      GoodRow (G.comap (rowsOf A)) (m ∘ rowsOf A) z)
    {z : R → ℝ} (hz : ∀ r, 0 < z r) : ∏ r, lam (z r) ≤ count G m z univ := by
  rw [count_eq_count]
  refine FreeLabel.prod_root_le_count hG.nonneg (fun A hA w hw ↦ ?_) hz
  obtain ⟨i, hi⟩ := h A hA (fun r ↦ w r) fun r ↦ hw r
  rw [count_comap, count_comap_erase] at hi
  have hwi := hw i
  refine ⟨i, i.2, ?_⟩
  rw [← one_div_div]
  exact one_div_le_one_div_of_le (by positivity) hi

/-- **The sharp bound.** -/
theorem sharp_bound [Nonempty R] (hG : IsSystem G m)
    (h : ∀ A : Finset R, A.Nonempty → ∀ z : {r // r ∈ A} → ℝ, (∀ r, 0 < z r) →
      SharpIneq (G.comap (rowsOf A)) (m ∘ rowsOf A) z)
    {z : R → ℝ} (hz : ∀ r, 0 < z r) :
    ∏ r, lam (z r) + ∏ r, 1 / lam (z r) ≤ count G m z univ := by
  rw [count_eq_count, prod_div_distrib, prod_const_one]
  refine FreeLabel.prod_root_add_inv_le_count hG.nonneg (fun A hA w hw ↦ ?_) hz
  have : Nonempty {r // r ∈ A} := hA.to_subtype
  have h1 := h A hA (fun r ↦ w r) fun r ↦ hw r
  obtain ⟨i, -, hi⟩ := exists_le_of_sum_le (f := fun _ ↦ (0 : ℝ)) univ_nonempty
    (sum_const_zero.trans_le h1)
  rw [count_comap, count_comap_erase] at hi
  have hC := FreeLabel.count_pos (G := G) hG.nonneg hw (A.erase i)
  refine ⟨i, i.2, ?_⟩
  rw [le_div_iff₀ hC, zero_mul] at hi
  linarith

theorem two_le_of_ringIneq [Nonempty R] (hG : IsSystem G m)
    (h : ∀ A : Finset R, A.Nonempty → ∀ z : {r // r ∈ A} → ℝ, (∀ r, 0 < z r) →
      RingIneq (G.comap (rowsOf A)) (m ∘ rowsOf A) z) : 2 ≤ plainCount G m := by
  rw [plainCount_eq]
  have h1 := FreeLabel.le_count_of_pos (G := G) (m := m) (z := 0) (f := fun z ↦
    ∏ r, FreeLabel.ringValue (Fintype.card R) (z r) ^ (1 / Fintype.card R : ℝ))
    (continuous_finsetProd _ fun r _ ↦ ((FreeLabel.continuous_ringValue _).comp
      (continuous_apply r)).rpow_const fun _ ↦ Or.inr (by positivity)) (fun w hw ↦ ?_)
    fun _ ↦ le_rfl
  · have h0 : FreeLabel.ringValue (Fintype.card R) 0 = 2 := by
      rw [FreeLabel.ringValue_eq_root le_rfl, FreeLabel.root_zero]
      norm_num
    simp only [Pi.zero_apply, h0, prod_const, card_univ] at h1
    rwa [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le, one_div_mul_cancel (by simp),
      Real.rpow_one] at h1
  · rw [← count_eq_count]
    refine (le_of_eq ?_).trans (ring_bound hG h hw)
    exact prod_congr rfl fun r _ ↦ by rw [FreeLabel.ringValue_eq_root (hw r).le]; rfl

theorem one_le_of_goodRow (hG : IsSystem G m)
    (h : ∀ A : Finset R, A.Nonempty → ∀ z : {r // r ∈ A} → ℝ, (∀ r, 0 < z r) →
      GoodRow (G.comap (rowsOf A)) (m ∘ rowsOf A) z) : 1 ≤ plainCount G m := by
  rw [plainCount_eq]
  have h1 := FreeLabel.le_count_of_pos (G := G) (m := m) (z := 0)
    (f := fun z ↦ ∏ r, FreeLabel.root (z r)) (continuous_finsetProd _ fun r _ ↦
      FreeLabel.continuous_root.comp (continuous_apply r)) (fun w hw ↦ by
        rw [← count_eq_count]
        exact path_bound hG h hw) fun _ ↦ le_rfl
  simpa [FreeLabel.root_zero] using h1

theorem two_le_of_sharpIneq [Nonempty R] (hG : IsSystem G m)
    (h : ∀ A : Finset R, A.Nonempty → ∀ z : {r // r ∈ A} → ℝ, (∀ r, 0 < z r) →
      SharpIneq (G.comap (rowsOf A)) (m ∘ rowsOf A) z) : 2 ≤ plainCount G m := by
  rw [plainCount_eq]
  -- for `z r > 0` the bound is at least `2`
  refine FreeLabel.le_count_of_pos (G := G) (m := m) (z := 0) (f := fun _ ↦ 2) continuous_const
    (fun w hw ↦ ?_) fun _ ↦ le_rfl
  rw [← count_eq_count]
  refine le_trans ?_ (sharp_bound hG h hw)
  have hP : 0 < ∏ r, lam (w r) := prod_pos fun r _ ↦ FreeLabel.root_pos (hw r).le
  rw [prod_div_distrib, prod_const_one]
  generalize ∏ r, lam (w r) = P at hP
  have h2 : P + 1 / P - 2 = (P - 1) ^ 2 / P := by
    field_simp
    ring
  linarith [div_nonneg (sq_nonneg (P - 1)) hP.le]

end OneSystem

section Graphs

variable {R : Type u} {L : R → Type v} [Fintype R] [∀ r, Fintype (L r)] {d : ℕ}

theorem transversals_of_goodRow
    (h : ∀ (R : Type u) (L : R → Type v) [Fintype R] [Nonempty R] [∀ r, Fintype (L r)]
      (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ) (z : R → ℝ), IsSystem G m →
        (∀ r, 0 < z r) → GoodRow G m z)
    (hd : 0 < d) (G : SimpleGraph (Σ r, L r)) (rows : ∀ r, Fintype.card (L r) = 2 * d)
    (degree : ∀ v : Σ r, L r, #{u | u.1 ≠ v.1 ∧ G.Adj v u} ≤ d) :
    d ^ Fintype.card R ≤ #{x : ∀ r, L r | ∀ r s, r ≠ s → ¬ G.Adj ⟨r, x r⟩ ⟨s, x s⟩} := by
  have hG := isSystem_of_graph hd G rows degree
  have h1 := one_le_of_goodRow hG fun A hA z hz ↦ by
    have : Nonempty {r // r ∈ A} := hA.to_subtype
    exact h _ _ _ _ _ (comap hG A) hz
  have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ d ^ Fintype.card R)
  rw [plainCount_graph hd, one_mul] at h2
  exact_mod_cast h2

theorem transversals_of_pathIneq
    (h : ∀ (R : Type u) (L : R → Type v) [Fintype R] [Nonempty R] [∀ r, Fintype (L r)]
      (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ) (z : R → ℝ), IsSystem G m →
        (∀ r, 0 < z r) → PathIneq G m z)
    (hd : 0 < d) (G : SimpleGraph (Σ r, L r)) (rows : ∀ r, Fintype.card (L r) = 2 * d)
    (degree : ∀ v : Σ r, L r, #{u | u.1 ≠ v.1 ∧ G.Adj v u} ≤ d) :
    d ^ Fintype.card R ≤ #{x : ∀ r, L r | ∀ r s, r ≠ s → ¬ G.Adj ⟨r, x r⟩ ⟨s, x s⟩} :=
  transversals_of_goodRow (fun R L _ _ _ G m z hG hz ↦ goodRow_of_pathIneq hG hz (h R L G m z hG hz))
    hd G rows degree

theorem transversals_of_ringIneq [Nonempty R]
    (h : ∀ (R : Type u) (L : R → Type v) [Fintype R] [Nonempty R] [∀ r, Fintype (L r)]
      (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ) (z : R → ℝ), IsSystem G m →
        (∀ r, 0 < z r) → RingIneq G m z)
    (hd : 0 < d) (G : SimpleGraph (Σ r, L r)) (rows : ∀ r, Fintype.card (L r) = 2 * d)
    (degree : ∀ v : Σ r, L r, #{u | u.1 ≠ v.1 ∧ G.Adj v u} ≤ d) :
    2 * d ^ Fintype.card R ≤ #{x : ∀ r, L r | ∀ r s, r ≠ s → ¬ G.Adj ⟨r, x r⟩ ⟨s, x s⟩} := by
  have hG := isSystem_of_graph hd G rows degree
  have h1 := two_le_of_ringIneq hG fun A hA z hz ↦ by
    have : Nonempty {r // r ∈ A} := hA.to_subtype
    exact h _ _ _ _ _ (comap hG A) hz
  have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ d ^ Fintype.card R)
  rw [plainCount_graph hd] at h2
  exact_mod_cast h2

theorem transversals_of_sharpIneq [Nonempty R]
    (h : ∀ (R : Type u) (L : R → Type v) [Fintype R] [Nonempty R] [∀ r, Fintype (L r)]
      (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ) (z : R → ℝ), IsSystem G m →
        (∀ r, 0 < z r) → SharpIneq G m z)
    (hd : 0 < d) (G : SimpleGraph (Σ r, L r)) (rows : ∀ r, Fintype.card (L r) = 2 * d)
    (degree : ∀ v : Σ r, L r, #{u | u.1 ≠ v.1 ∧ G.Adj v u} ≤ d) :
    2 * d ^ Fintype.card R ≤ #{x : ∀ r, L r | ∀ r s, r ≠ s → ¬ G.Adj ⟨r, x r⟩ ⟨s, x s⟩} := by
  have hG := isSystem_of_graph hd G rows degree
  have h1 := two_le_of_sharpIneq hG fun A hA z hz ↦ by
    have : Nonempty {r // r ∈ A} := hA.to_subtype
    exact h _ _ _ _ _ (comap hG A) hz
  have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ d ^ Fintype.card R)
  rw [plainCount_graph hd] at h2
  exact_mod_cast h2

end Graphs

#print axioms count_eq
#print axioms _root_.star
#print axioms smallParts_of_forest
#print axioms smallParts_of_mass
#print axioms parts_sum
#print axioms parts_row
#print axioms parts_prod
#print axioms forest_sum
#print axioms forest_row
#print axioms forest_prod
#print axioms goodRow_of_pathIneq
#print axioms sum_blocked_le_of_pathIneq
#print axioms ring_bound
#print axioms path_bound
#print axioms sharp_bound
#print axioms two_le_of_ringIneq
#print axioms one_le_of_goodRow
#print axioms two_le_of_sharpIneq
#print axioms transversals_of_goodRow
#print axioms transversals_of_pathIneq
#print axioms transversals_of_ringIneq
#print axioms transversals_of_sharpIneq
