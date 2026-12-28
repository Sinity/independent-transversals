module

public import SevenRows.Bound
public import CheckFree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# From the systems of the paper to conflict graphs with colored rows

* `ofSystem`: the conflict graph of a system, with halved masses and numbered rows.
* `deletion_ofSystem`: its deletion probabilities are the counts `Z_r`, divided by `2 ^ n`.
* `le_sum_count`: the inequality between the counts `Z_r` that a certificate proves.
-/

@[expose] public section

open Finset
open scoped Classical

namespace SevenRows

variable {R : Type*} {L : R → Type*} [Fintype R] [∀ r, Fintype (L r)] {n : ℕ}
  {G : SimpleGraph (Σ r, L r)} {m : (Σ r, L r) → ℝ}

/-- The conflict graph of a system with rows numbered by `e` and colors given by the digits of
`col`. The masses are halved. -/
noncomputable def ofSystem (sys : IsSystem G m) (e : R ≃ Fin n) (col : ℕ) :
    ConflictGraph (Σ r, L r) (Fin n) where
  row := fun v ↦ e v.1
  color := fun r ↦ octal col r
  weight := fun v ↦ m v / 2
  c := fun u v ↦ if v.1 ≠ u.1 ∧ G.Adj u v then 1 else 0
  weight_nonneg := fun v ↦ div_nonneg (sys.nonneg v) zero_le_two
  sum_row := fun r ↦ by
    rw [Fintype.sum_sigma, Fintype.sum_eq_single (e.symm r) fun i hi ↦ by
      have : e i ≠ r := fun h ↦ hi (by rw [← h, Equiv.symm_apply_apply])
      simp [this]]
    simp only [Equiv.apply_symm_apply, ite_true, ← sum_div]
    rw [sys.rows, div_self two_ne_zero]
  c_eq := fun u v ↦ by split_ifs <;> simp
  c_symm := fun u v ↦ if_congr (by rw [G.adj_comm, ne_comm]) rfl rfl
  sum_c_le := fun u ↦ by
    have := sys.conflicts u
    simp only [mul_ite, mul_one, mul_zero, ← sum_filter, ← sum_div]
    linarith

lemma ofSystem_loop (sys : IsSystem G m) (e : R ≃ Fin n) (col : ℕ) (u v : Σ r, L r)
    (h : (ofSystem sys e col).row u = (ofSystem sys e col).row v) :
    (ofSystem sys e col).c u v = 0 :=
  ite_eq_right fun h' ↦ h'.1 (e.injective h).symm

/-- **Deletion probabilities are deletion counts**, up to the factor `2 ^ n`. -/
theorem deletion_ofSystem (sys : IsSystem G m) (e : R ≃ Fin (n + 1)) (col : ℕ) (r : R) :
    2 ^ n * (ofSystem sys e col).deletion (e r) = count G m 0 (univ.erase r) := by
  set A := univ.erase r with hA
  have h1 : count G m 0 A = plainCount (G.comap (rowsOf A)) (m ∘ rowsOf A) := by
    rw [CheckFree.plainCount_eq, ← CheckFree.count_eq_count, CheckFree.count_eq_count]
    exact (CheckFree.count_comap (G := G) (m := m) A 0).symm
  let g : Fin n ≃ {s // s ∈ A} := (finSuccAboveEquiv (e r)).trans <|
    e.symm.subtypeEquiv fun a ↦ by rw [hA, mem_erase]; simp [Equiv.symm_apply_eq]
  have hg p : e (g p).1 = (e r).succAbove p := e.apply_symm_apply _
  refine (?_ : _ → _) (?_ : ∑ x : ∀ s : {s // s ∈ A}, L s, (if ∀ s t : {s // s ∈ A}, s ≠ t →
        ¬ (G.comap (rowsOf A)).Adj ⟨s, x s⟩ ⟨t, x t⟩ then
          ∏ s : {s // s ∈ A}, (m ∘ rowsOf A) ⟨s, x s⟩ else 0) =
      ∑ y : Fin n → Σ r, L r, 2 ^ n * ((∏ p, (ofSystem sys e col).prob ((e r).succAbove p) (y p)) *
        (ofSystem sys e col).indicator (fun _ _ ↦ False) y))
  · intro key
    rw [h1, plainCount, ConflictGraph.deletion, mul_sum, sum_filter]
    convert key.symm
  refine Fintype.sum_of_injective (fun x p ↦ (⟨(g p).1, x (g p)⟩ : Σ r, L r))
    (fun x x' h ↦ ?_) _ _ (fun y hy ↦ ?_) fun x ↦ ?_
  · ext s
    obtain ⟨p, rfl⟩ := g.surjective s
    simpa using congrFun h p
  · obtain ⟨p, hp⟩ : ∃ p, e (y p).1 ≠ (e r).succAbove p := by
      by_contra! hall
      have ex (s : {s // s ∈ A}) : ∃ a : L s.1, (⟨s.1, a⟩ : Σ r, L r) = y (g.symm s) := by
        have h : s.1 = (y (g.symm s)).1 := e.injective <| by
          rw [hall, ← hg, Equiv.apply_symm_apply]
        exact ⟨h ▸ (y (g.symm s)).2, Sigma.ext h (by simp)⟩
      choose x hx using ex
      refine hy ⟨x, funext fun p ↦ ?_⟩
      exact (hx (g p)).trans (by rw [Equiv.symm_apply_apply])
    rw [prod_eq_zero (mem_univ p) (ite_eq_right hp), zero_mul, mul_zero]
  · have free : (∀ p q : Fin n, p < q →
        ((ofSystem sys e col).c ⟨(g p).1, x (g p)⟩ ⟨(g q).1, x (g q)⟩ = 1 ↔ False)) ↔
        ∀ s t : {s // s ∈ A}, s ≠ t →
          ¬ (G.comap (rowsOf A)).Adj ⟨s, x s⟩ ⟨t, x t⟩ := by
      have key (p q : Fin n) (hpq : p ≠ q) :
          ((ofSystem sys e col).c ⟨(g p).1, x (g p)⟩ ⟨(g q).1, x (g q)⟩ = 1 ↔ False) ↔
            ¬ (G.comap (rowsOf A)).Adj ⟨g p, x (g p)⟩ ⟨g q, x (g q)⟩ := by
        have hne : (g q).1 ≠ (g p).1 := fun h ↦ hpq (g.injective (Subtype.ext h)).symm
        change ((if (g q).1 ≠ (g p).1 ∧ G.Adj ⟨(g p).1, x (g p)⟩ ⟨(g q).1, x (g q)⟩
          then (1 : ℝ) else 0) = 1 ↔ False) ↔ ¬ G.Adj ⟨(g p).1, x (g p)⟩ ⟨(g q).1, x (g q)⟩
        by_cases h : G.Adj ⟨(g p).1, x (g p)⟩ ⟨(g q).1, x (g q)⟩ <;> simp [h, hne]
      constructor
      · intro h s t hst
        obtain ⟨p, rfl⟩ := g.surjective s
        obtain ⟨q, rfl⟩ := g.surjective t
        have hpq : p ≠ q := fun h ↦ hst (congrArg g h)
        rcases lt_or_gt_of_ne hpq with h' | h'
        · exact (key p q hpq).mp (h p q h')
        · exact fun ha ↦ (key q p hpq.symm).mp (h q p h') ha.symm
      · exact fun h p q hpq ↦ (key p q hpq.ne).mpr (h _ _ (g.injective.ne hpq.ne))
    have ind : (ofSystem sys e col).indicator (fun _ _ ↦ False)
        (fun p ↦ (⟨(g p).1, x (g p)⟩ : Σ r, L r)) = if ∀ s t : {s // s ∈ A}, s ≠ t →
          ¬ (G.comap (rowsOf A)).Adj ⟨s, x s⟩ ⟨t, x t⟩ then 1 else 0 := by
      by_cases h : ∀ s t : {s // s ∈ A}, s ≠ t →
          ¬ (G.comap (rowsOf A)).Adj ⟨s, x s⟩ ⟨t, x t⟩
      · rw [ite_eq_left h]
        exact ite_eq_left (free.mpr h)
      · rw [ite_eq_right h]
        exact ite_eq_right (mt free.mp h)
    rw [ind]
    have prod : ∏ p, (ofSystem sys e col).prob ((e r).succAbove p) ⟨(g p).1, x (g p)⟩ =
        (∏ s : {s // s ∈ A}, (m ∘ rowsOf A) ⟨s, x s⟩) / 2 ^ n := by
      rw [← Equiv.prod_comp g, eq_div_iff (by positivity), ← Fin.prod_const n (2 : ℝ),
        ← prod_mul_distrib]
      refine prod_congr rfl fun p _ ↦ ?_
      change (if e (g p).1 = (e r).succAbove p then m ⟨(g p).1, x (g p)⟩ / 2 else 0) * 2 =
        m ⟨(g p).1, x (g p)⟩
      rw [ite_eq_left (hg p)]
      exact div_mul_cancel₀ _ two_ne_zero
    rw [prod]
    split_ifs
    · field_simp
    · simp

/-- **What a certificate proves.** The free patterns without the row `rep r`, which has the
color of `r`, have the coefficients `D * w r`, and the pattern `0` has the coefficient `-g`. -/
theorem le_sum_count (sys : IsSystem G m) (e : R ≃ Fin (n + 1)) (hn : n ≤ 7) {K col S D g T : ℕ}
    (hK : K + 1 = n) {w : Fin (n + 1) → ℕ}
    (hw : ∀ r s : Fin (n + 1), octal col r = octal col s → w r = w s)
    {rep : Fin (n + 1) → Fin (n + 1)} (hrep : ∀ r, octal col (rep r) = octal col r)
    {free : Fin (n + 1) → Extra} (hfree : ∀ r, IsFreeKey n (rep r) (free r).key = true)
    (hp : ∀ r, (free r).p = D * w r) (hq : ∀ r, (free r).q = 0) {one : Extra}
    (hone : one.key = 0 ∧ one.p = 0 ∧ one.q = g) (hD : 0 < D) (ratio : 2 ^ n * g = T * D)
    {l l' : List Group}
    (h : PatternTables (ofSystem sys e col) K S (one :: (List.finRange (n + 1)).map free) l l') :
    (T : ℝ) ≤ ∑ r, (w (e r) : ℝ) * count G m 0 (univ.erase r) := by
  subst hK
  set H := ofSystem sys e col
  have main := h.nonneg_sum
  rw [List.map_cons, List.sum_cons, hone.1, hone.2.1, hone.2.2,
    H.keyMean_zero _ h.loop, List.map_map, ← List.ofFn_eq_map, List.sum_ofFn] at main
  have each (r : Fin (K + 1 + 1)) : ((((free r).p : ℕ) : ℝ) - (free r).q) *
      H.keyMean (K + 1) (free r).key = D * ((w r : ℝ) * ∑ π ∈ H.perms, H.deletion (π r)) := by
    rw [hp, hq, H.keyMean_free hn (rep r) (hfree r), H.sum_deletion_congr (hrep r)]
    push_cast
    ring
  simp only [Function.comp_apply, each, ← mul_sum] at main
  rw [H.sum_deletion (fun r ↦ (w r : ℝ)) fun r s hrs ↦ congrArg _ (hw r s hrs)] at main
  have hc : (0 : ℝ) < #H.perms := by exact_mod_cast H.card_perms_pos
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have h2 : (g : ℝ) ≤ D * ∑ r, (w r : ℝ) * H.deletion r := by
    refine le_of_mul_le_mul_left ?_ hc
    push_cast at main
    linarith
  have h3 : ∑ r, (w (e r) : ℝ) * count G m 0 (univ.erase r) =
      2 ^ (K + 1) * ∑ r, (w r : ℝ) * H.deletion r := by
    rw [mul_sum, ← Equiv.sum_comp e]
    refine sum_congr rfl fun r _ ↦ ?_
    rw [← deletion_ofSystem sys e col r]
    ring
  rw [h3]
  have ratio' : (2 : ℝ) ^ (K + 1) * g = T * D := by exact_mod_cast ratio
  refine le_of_mul_le_mul_right ?_ hD'
  have := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 2 ^ (K + 1) by positivity)
  linarith

end SevenRows
