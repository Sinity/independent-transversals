module

public import ClearRows.Certificates.Soundness
public import ClearRows.Systems.Conflicts
import Mathlib.Tactic.Linarith

/-!
# The meaning of a certificate

* `RowSystem.ofGraph`: rows of labels with conflicts in a graph, as a system for the checker.
* `Certificate.mean_nonneg`: if a certificate passes the check for a goal, then the mean of the goal
  is nonnegative for all systems in which all conflict loads are at most `1 / 2`.
-/

@[expose] public section

namespace ClearRows

open Finset

variable {n : ℕ} {V : Type*} [Fintype V]

/-- The rows with the distributions `w`, and the conflicts in the graph `G`. -/
def RowSystem.ofGraph (G : SimpleGraph V) [DecidableRel G.Adj] {w : Fin n → V → ℝ}
    (w0 : ∀ i u, 0 ≤ w i u) (w1 : ∀ i, ∑ u, w i u = 1) : RowSystem n V where
  prob := w
  prob_nonneg := w0
  sum_prob := w1
  c := conf G
  c_eq u v := by
    unfold conf
    split_ifs <;> simp
  c_symm u v := by simp [conf, G.adj_comm]

variable [NeZero n]

lemma meanSum_terms_nonneg (S : RowSystem n V) (half : S.Half) {l : List Term}
    (h : l.all (Term.valid n) = true) (c : List ℕ) :
    0 ≤ meanSum S (List.zipWith (Term.smul n) l c) := by
  induction l generalizing c with
  | nil => simp [meanSum]
  | cons t l ih =>
    rcases c with _ | ⟨a, c⟩
    · simp [meanSum]
    simp only [List.all_cons, Bool.and_eq_true] at h
    have h1 : 0 ≤ S.mean (eval S (t.smul n a)) := by
      rw [Term.smul]
      cases Nat.beq a 0
      · have e : eval S (Poly.smul (a : ℤ) (t.poly n)) = fun y ↦ (a : ℝ) * eval S (t.poly n) y :=
          funext fun y ↦ by rw [Poly.eval_smul, Int.cast_natCast]
        rw [Bool.cond_false, e, S.mean_mul_left]
        exact mul_nonneg (Nat.cast_nonneg a) (t.mean_nonneg S half h.1)
      · simp [eval, RowSystem.mean]
    have e : meanSum S (List.zipWith (Term.smul n) (t :: l) (a :: c)) =
        S.mean (eval S (t.smul n a)) + meanSum S (List.zipWith (Term.smul n) l c) := by
      simp [meanSum]
    rw [e]
    exact add_nonneg h1 (ih h.2 c)

/-- **A certificate proves that the mean of the goal is nonnegative.** -/
theorem Certificate.mean_nonneg (C : Certificate n) (hC : C.valid = true) {goal : Poly} {k : ℕ}
    (hk : C.check goal k = true) (S : RowSystem n V) (half : S.Half) :
    0 ≤ S.mean (eval S goal) := by
  simp only [valid, Bool.and_eq_true] at hC
  unfold check at hk
  split at hk
  · exact absurd hk Bool.false_ne_true
  rename_i r _
  simp only [Bool.and_eq_true, Nat.blt_eq] at hk
  have h1 := Frame.meanSum_eq_zero S hC.1 hk.2
  have h2 := meanSum_terms_nonneg S half hC.2 r.coeffs
  have e : eval S (Poly.smul (-(r.scale : ℤ)) goal) = fun y ↦ -(r.scale : ℝ) * eval S goal y :=
    funext fun y ↦ by rw [Poly.eval_smul, Int.cast_neg, Int.cast_natCast]
  have e1 : meanSum S (C.polys goal r) = -(r.scale : ℝ) * S.mean (eval S goal) +
      meanSum S (List.zipWith (Term.smul n) C.terms r.coeffs) := by
    rw [← S.mean_mul_left, ← e]
    simp [meanSum, polys]
  have h3 : (0 : ℝ) < r.scale := by exact_mod_cast hk.1
  exact nonneg_of_mul_nonneg_right (a := (r.scale : ℝ)) (by linarith) h3

end ClearRows
