module

public import ClearRows.Blocked.Model
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Drawing the label of one row first

If the label `u` of the row `o` is fixed, then the labels in conflict with `u` are blocked in the
other rows.

* `sum_eq_mean_ok`: the probability of no conflict as a mean.
* `mean_draw`: the label of one row is drawn first.
* `sum_eq_draw_two`: the labels of two rows are drawn first.
-/

@[expose] public section

namespace ClearRows

open Finset Function

variable {I V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {P : I → V → ℝ}

variable (G) in
/-- The labels that are in conflict with `u`. -/
def near (u : V) : Finset V := {v | G.Adj u v}

lemma sum_near (i : I) (u : V) : ∑ v ∈ near G u, P i v = rowLoad G P i u := by
  simp [near, rowLoad, conf, sum_filter]

variable [DecidableEq I] [DecidableEq V] {B : I → Finset V}

/-- The row `o` in the condition for no conflict. -/
lemma ok_erase {t : Finset I} {o : I} (ho : o ∈ t) (x : I → V) : ok G B t x =
    (1 - if x o ∈ B o then 1 else 0) * ok G (fun i ↦ B i ∪ near G (x o)) (t.erase o) x := by
  by_cases hB : x o ∈ B o
  · rw [ok, ite_eq_right fun h ↦ h.1 o ho hB, ite_eq_left hB, sub_self, zero_mul]
  rw [ite_eq_right hB, sub_zero, one_mul]
  unfold ok
  simp only [mem_union, near, mem_filter, mem_univ, true_and, not_or]
  refine if_congr ⟨fun ⟨h1, h2⟩ ↦ ⟨fun i hi ↦ ⟨h1 i (mem_of_mem_erase hi),
    h2 o ho i (mem_of_mem_erase hi)⟩, fun i hi j hj ↦ h2 i (mem_of_mem_erase hi) j
      (mem_of_mem_erase hj)⟩, fun ⟨h1, h2⟩ ↦ ⟨fun i hi ↦ ?_, fun i hi j hj ↦ ?_⟩⟩ rfl rfl
  · by_cases e : i = o
    · rwa [e]
    · exact (h1 i (mem_erase.mpr ⟨e, hi⟩)).1
  · by_cases ei : i = o <;> by_cases ej : j = o
    · rw [ei, ej]
      exact G.loopless.irrefl _
    · rw [ei]
      exact (h1 j (mem_erase.mpr ⟨ej, hj⟩)).2
    · rw [ej]
      exact fun h ↦ (h1 i (mem_erase.mpr ⟨ei, hi⟩)).2 h.symm
    · exact h2 i (mem_erase.mpr ⟨ei, hi⟩) j (mem_erase.mpr ⟨ej, hj⟩)

variable [Fintype I]

/-- **The label of the row `o` is drawn first.** -/
lemma mean_draw (h1 : ∀ i, ∑ v, P i v = 1) {t : Finset I} {o : I} (ho : o ∈ t) (f : V → ℝ) :
    mean P (fun x ↦ f (x o) * ok G B t x) = ∑ u, P o u * (f u * ((1 - if u ∈ B o then 1 else 0) *
      mean P (ok G (fun i ↦ B i ∪ near G u) (t.erase o)))) := by
  simp only [ok_erase ho]
  rw [mean_update h1 o]
  have e (x : I → V) (u : V) : ok G (fun i ↦ B i ∪ near G u) (t.erase o) (update x o u) =
      ok G (fun i ↦ B i ∪ near G u) (t.erase o) x :=
    ok_congr fun k hk ↦ update_of_ne (ne_of_mem_erase hk) _ _
  simp only [update_self, e, mean_sum, mean_mul_left]

/-- The probability of no conflict as a mean. -/
lemma sum_eq_mean_ok : ∑ x : I → V with ∀ i j, ¬ G.Adj (x i) (x j), ∏ i, P i (x i) =
    mean P (ok G (fun _ ↦ ∅) univ) := by
  rw [mean, sum_filter]
  exact sum_congr rfl fun x _ ↦ by simp [ok, prob]

/-- The label of the row `o` is drawn first. -/
lemma sum_eq_draw (h1 : ∀ i, ∑ v, P i v = 1) (o : I) :
    ∑ x : I → V with ∀ i j, ¬ G.Adj (x i) (x j), ∏ i, P i (x i) =
      ∑ u, P o u * mean P (ok G (fun _ ↦ near G u) (univ.erase o)) := by
  have h := mean_draw (G := G) (B := fun _ ↦ ∅) h1 (mem_univ o) fun _ ↦ 1
  simpa only [one_mul, ← sum_eq_mean_ok, notMem_empty, ite_false, sub_zero, empty_union] using h

/-- The labels of the rows `o` and `o'` are drawn first. -/
lemma sum_eq_draw_two (h1 : ∀ i, ∑ v, P i v = 1) {o o' : I} (h : o ≠ o') :
    ∑ x : I → V with ∀ i j, ¬ G.Adj (x i) (x j), ∏ i, P i (x i) =
      ∑ u, ∑ v, P o u * P o' v * ((1 - conf G u v) *
        mean P (ok G (fun _ ↦ near G u ∪ near G v) ((univ.erase o).erase o'))) := by
  rw [sum_eq_draw h1 o]
  refine sum_congr rfl fun u _ ↦ ?_
  have h2 := mean_draw (G := G) (B := fun _ ↦ near G u) h1 (mem_erase.mpr ⟨h.symm, mem_univ o'⟩)
    fun _ ↦ 1
  simp only [one_mul] at h2
  rw [h2, mul_sum]
  exact sum_congr rfl fun v _ ↦ by simp [near, conf, mul_assoc]

end ClearRows
