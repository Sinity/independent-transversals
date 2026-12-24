module

public import FreeDefinitions
import Check
import CheckFree
import FreeLabel.Critical
import FreeLabel.Haxell
import FreeLabel.Minimum
import FreeLabel.Restrict
import Mathlib.Tactic

/-!
# Free labels, the points where all rows are equally good

The remark after Proposition 6.6 of the paper "Two inequalities for counting independent
transversals". `path_bound_of_critical` is the bound with free labels, for one system whose sets of
rows all satisfy the condition, `one_le_of_critical` the bound without free labels, and
`transversals_of_critical` what this gives for graphs, if all systems satisfy the condition.
`plainCount_pos` is Haxell's theorem with masses, which the proof uses. The definitions are in
`Definitions.lean` and `FreeDefinitions.lean`.
-/

public section

open Finset
open scoped Classical

universe u v

variable {R : Type u} {L : R → Type v} [Fintype R] [∀ r, Fintype (L r)]
  {G : SimpleGraph (Σ r, L r)} {m : (Σ r, L r) → ℝ}

theorem plainCount_pos (hG : IsSystem G m) : 0 < plainCount G m := by
  rw [CheckFree.plainCount_eq]
  exact FreeLabel.count_pos_of_nonneg hG.nonneg hG.rows hG.load (fun _ ↦ le_rfl) univ

theorem path_bound_of_critical (hG : IsSystem G m)
    (h : ∀ A : Finset R, A.Nonempty → ∀ z : {r // r ∈ A} → ℝ, (∀ r, 0 < z r) →
      (∀ r, count (G.comap (rowsOf A)) (m ∘ rowsOf A) z univ /
        count (G.comap (rowsOf A)) (m ∘ rowsOf A) z (univ.erase r) = √(z r ^ 2 + 4 * z r)) →
      ∏ r, lam (z r) ≤ count (G.comap (rowsOf A)) (m ∘ rowsOf A) z univ)
    {z : R → ℝ} (hz : ∀ r, 0 ≤ z r) : ∏ r, lam (z r) ≤ count G m z univ := by
  have pos : ∀ A : Finset R, ∀ w : R → ℝ, (∀ r, 0 ≤ w r) → 0 < FreeLabel.count G m w A :=
    fun A w hw ↦ FreeLabel.count_pos_of_nonneg hG.nonneg hG.rows hG.load hw A
  have key := FreeLabel.sum_log_root_le_of_critical hG.nonneg hG.rows hG.load
    (fun A hA w hw0 hw heq ↦ ?_) univ hz
  · have hr : ∀ r, 0 < FreeLabel.root (z r) := fun r ↦ FreeLabel.root_pos (hz r)
    rw [← Real.log_prod fun r _ ↦ (hr r).ne', Real.log_le_log_iff (prod_pos fun r _ ↦ hr r)
      (pos univ z hz)] at key
    rwa [count_eq_count]
  · have h1 := h A hA (fun r ↦ w r) (fun r ↦ hw r r.2) fun r ↦ by
      rw [CheckFree.count_comap, CheckFree.count_comap_erase]
      exact heq r r.2
    rw [CheckFree.count_comap] at h1
    have hr : ∀ r, 0 < FreeLabel.root (w r) := fun r ↦ FreeLabel.root_pos (hw0 r)
    rw [← Real.log_prod fun r _ ↦ (hr r).ne', ← prod_coe_sort]
    exact Real.log_le_log (prod_pos fun r _ ↦ hr r) h1

theorem one_le_of_critical (hG : IsSystem G m)
    (h : ∀ A : Finset R, A.Nonempty → ∀ z : {r // r ∈ A} → ℝ, (∀ r, 0 < z r) →
      (∀ r, count (G.comap (rowsOf A)) (m ∘ rowsOf A) z univ /
        count (G.comap (rowsOf A)) (m ∘ rowsOf A) z (univ.erase r) = √(z r ^ 2 + 4 * z r)) →
      ∏ r, lam (z r) ≤ count (G.comap (rowsOf A)) (m ∘ rowsOf A) z univ) :
    1 ≤ plainCount G m := by
  have h1 := path_bound_of_critical hG h (z := 0) fun _ ↦ le_rfl
  rw [CheckFree.plainCount_eq, ← count_eq_count]
  refine (le_of_eq ?_).trans h1
  exact (prod_eq_one fun r _ ↦ FreeLabel.root_zero).symm

theorem transversals_of_critical {d : ℕ}
    (h : ∀ (R : Type u) (L : R → Type v) [Fintype R] [Nonempty R] [∀ r, Fintype (L r)]
      (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ) (z : R → ℝ), IsSystem G m →
        (∀ r, 0 < z r) →
        (∀ r, count G m z univ / count G m z (univ.erase r) = √(z r ^ 2 + 4 * z r)) →
          ∏ r, lam (z r) ≤ count G m z univ)
    (hd : 0 < d) (G : SimpleGraph (Σ r, L r)) (rows : ∀ r, Fintype.card (L r) = 2 * d)
    (degree : ∀ v : Σ r, L r, #{u | u.1 ≠ v.1 ∧ G.Adj v u} ≤ d) :
    d ^ Fintype.card R ≤ #{x : ∀ r, L r | ∀ r s, r ≠ s → ¬ G.Adj ⟨r, x r⟩ ⟨s, x s⟩} := by
  have hG := CheckFree.isSystem_of_graph hd G rows degree
  have h1 := one_le_of_critical hG fun A hA z hz heq ↦ by
    have : Nonempty {r // r ∈ A} := hA.to_subtype
    exact h _ _ _ _ _ (CheckFree.comap hG A) hz fun r ↦ by convert heq r
  have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ d ^ Fintype.card R)
  rw [CheckFree.plainCount_graph hd, one_mul] at h2
  exact_mod_cast h2

#print axioms plainCount_pos
#print axioms path_bound_of_critical
#print axioms one_le_of_critical
#print axioms transversals_of_critical
