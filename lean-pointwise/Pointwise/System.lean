import Pointwise.Law

/-!
# Lists of labels

A state of the process is a family `Λ` of lists, one for each row. A row that has its label already
has the empty list. Degrees count the conflicts between labels in the lists.
-/

set_option linter.unusedSectionVars false

namespace Pointwise
open Finset Function
open scoped Classical
noncomputable section

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]

/-- a conflict between two labels in the lists -/
def conf (G : SimpleGraph (ι × α)) (Λ : ι → Finset α) (u v : ι × α) : Prop :=
  u.2 ∈ Λ u.1 ∧ v.2 ∈ Λ v.1 ∧ G.Adj u v

/-- degree within the lists -/
def deg (G : SimpleGraph (ι × α)) (Λ : ι → Finset α) (u : ι × α) : ℝ := ∑ v, ind (conf G Λ u v)

/-- local degree within the lists -/
def ldeg (G : SimpleGraph (ι × α)) (Λ : ι → Finset α) (u : ι × α) (r : ι) : ℝ :=
  ∑ b, ind (conf G Λ u (r, b))

variable {G : SimpleGraph (ι × α)} {Λ Λ' : ι → Finset α}

lemma conf_symm {u v : ι × α} (h : conf G Λ u v) : conf G Λ v u := ⟨h.2.1, h.1, h.2.2.symm⟩
lemma conf_comm {u v : ι × α} : conf G Λ u v ↔ conf G Λ v u := ⟨conf_symm, conf_symm⟩
lemma conf_mono (h : ∀ r, Λ' r ⊆ Λ r) {u v : ι × α} (hc : conf G Λ' u v) : conf G Λ u v :=
  ⟨h _ hc.1, h _ hc.2.1, hc.2.2⟩

lemma deg_eq (u : ι × α) : deg G Λ u = ∑ r, ldeg G Λ u r := by
  unfold deg ldeg; rw [Fintype.sum_prod_type]
lemma deg_nonneg (u : ι × α) : 0 ≤ deg G Λ u := sum_nonneg fun _ _ => ind_nonneg _
lemma ldeg_nonneg (u : ι × α) (r : ι) : 0 ≤ ldeg G Λ u r := sum_nonneg fun _ _ => ind_nonneg _
lemma deg_card (u : ι × α) : deg G Λ u = #{v | conf G Λ u v} := sum_ind _
lemma ldeg_card (u : ι × α) (r : ι) : ldeg G Λ u r = #{v : ι × α | conf G Λ u v ∧ v.1 = r} := by
  rw [← sum_ind, Fintype.sum_prod_type, sum_eq_single r]
  · exact sum_congr rfl fun b _ => ind_congr ⟨fun h => ⟨h, rfl⟩, fun h => h.1⟩
  · exact fun r' _ hr => sum_eq_zero fun b _ => ind_false fun h => hr h.2
  · exact fun h => absurd (mem_univ _) h
lemma ldeg_le_deg (u : ι × α) (r : ι) : ldeg G Λ u r ≤ deg G Λ u := by
  rw [deg_eq]
  exact single_le_sum (f := fun r => ldeg G Λ u r) (fun r _ => ldeg_nonneg u r) (mem_univ r)
lemma ldeg_mono (h : ∀ r, Λ' r ⊆ Λ r) (u : ι × α) (r : ι) : ldeg G Λ' u r ≤ ldeg G Λ u r :=
  sum_le_sum fun _ _ => ind_mono (conf_mono h)
lemma deg_mono (h : ∀ r, Λ' r ⊆ Λ r) (u : ι × α) : deg G Λ' u ≤ deg G Λ u :=
  sum_le_sum fun _ _ => ind_mono (conf_mono h)
lemma deg_out {u : ι × α} (h : u.2 ∉ Λ u.1) : deg G Λ u = 0 :=
  sum_eq_zero fun _ _ => ind_false fun hc => h hc.1

/-- The sum of the degrees in one row. -/
lemma row_deg {D : ℝ} (h : ∀ u, deg G Λ u ≤ D) (r : ι) : ∑ a, deg G Λ (r, a) ≤ #(Λ r) * D := by
  calc ∑ a, deg G Λ (r, a) = ∑ a ∈ Λ r, deg G Λ (r, a) :=
        (sum_subset (subset_univ _) fun a _ ha => deg_out ha).symm
    _ ≤ ∑ _a ∈ Λ r, D := sum_le_sum fun a _ => h _
    _ = _ := by rw [sum_const, nsmul_eq_mul]

/-- The parameters of a state: lengths of the nonempty lists in `[L, U]`, degrees at most `D`,
local degrees at most `s`. -/
structure Inv (G : SimpleGraph (ι × α)) (L U D s : ℝ) (Λ : ι → Finset α) : Prop where
  low : ∀ r, Λ r = ∅ ∨ L ≤ #(Λ r)
  up : ∀ r, #(Λ r) ≤ U
  deg : ∀ u, deg G Λ u ≤ D
  loc : ∀ u r, ldeg G Λ u r ≤ s

end
end Pointwise
