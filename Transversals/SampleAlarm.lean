module

public import Transversals.Sample

@[expose] public section

/-! A bad insertion needs an incident pair and an excessive load off that pair. -/
namespace Transversals.Sparse.Sample
open Finset Transversals.Batch
open scoped Classical
noncomputable section
variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α]

theorem restricted (P : (ι → α) → Prop) (f : (ι → α) → ℝ) :
    restrictAvg P f = avg (fun u => if P u then f u else 0) := by
  simp [restrictAvg,safeAvg,avoid]

theorem mass_eq (P : (ι → α) → Prop) : mass P = prob P := by
  exact restricted P (fun _ => 1)

theorem mass_nonneg (P : (ι → α) → Prop) : 0 ≤ mass P :=
  safeAvg_nonneg _ _ (fun _ => zero_le_one)

theorem prob_nonneg (P : (ι → α) → Prop) : 0 ≤ prob P :=
  (mass_eq P).symm ▸ mass_nonneg P

theorem prob_union {P Q R : (ι → α) → Prop} (h : ∀ u, P u → Q u ∨ R u) :
    prob P ≤ prob Q + prob R := by
  unfold prob
  rw [← avg_add]
  apply avg_mono
  intro u
  split_ifs <;> norm_num
  specialize h u
  tauto

theorem avg_sum {δ Ω : Type} [Fintype Ω] (J : Finset δ) (f : δ → Ω → ℝ) :
    avg (fun u => ∑ j ∈ J, f j u) = ∑ j ∈ J, avg (f j) := by
  unfold avg
  rw [sum_comm]
  simp only [div_eq_mul_inv, sum_mul]

theorem prob_cover {δ : Type} (J : Finset δ) (P : (ι → α) → Prop)
    (Q : δ → (ι → α) → Prop) (h : ∀ u, P u → ∃ j ∈ J, Q j u) :
    prob P ≤ ∑ j ∈ J, prob (Q j) := by
  unfold prob
  rw [← avg_sum J (fun j u => if Q j u then (1:ℝ) else 0)]
  apply avg_mono
  intro u
  simp only [sum_boole]
  split
  · rename_i hh
    obtain ⟨j,hj,hq⟩ := h u hh
    have hp : 1 ≤ (J.filter fun j => Q j u).card := card_pos.mpr ⟨j,mem_filter.mpr ⟨hj,hq⟩⟩
    exact_mod_cast hp
  · positivity

theorem prob_split [Nonempty α] (J : Finset ι) (P Q : (ι → α) → Prop)
    (hp : ∀ u v, (∀ i ∈ J, u i = v i) → (P u ↔ P v))
    (hq : ∀ u v, (∀ i ∉ J, u i = v i) → (Q u ↔ Q v)) :
    prob (fun u => P u ∧ Q u) = prob P * prob Q := by
  unfold prob
  rw [← avg_indep J _ _ (fun u v hu => by simp only [hp u v hu])
    (fun u v hu => by simp only [hq u v hu])]
  congr 1
  funext u
  split_ifs <;> norm_num
  all_goals tauto

variable {n d D : ℕ} {L : ℝ} {G : SimpleGraph (V n d)}

def loadsFit (G : SimpleGraph (V n d)) (D : ℕ) (L : ℝ) : Prop :=
  ∀ (P : Draw n d D → Prop), controlled P (toll D) →
  ∀ (a b : V n D) (v : V n d) (r : Option (Fin n)),
    restrictAvg P (fun u => if bound D L r - 1 < load (probe G a b v r) u then 1 else 0)
      ≤ 1/(D:ℝ)^4 * mass P

private def fix_edges (G : SimpleGraph (V n d)) (a b : V n D) (x : Fin (2*d)) (u : Draw n d D) : Prop :=
  u a = x ∧ G.Adj (point u a) (point u b)

private theorem fix_sum (G : SimpleGraph (V n d)) (a b : V n D) :
    ∑ x, prob (fix_edges G a b x) = risk G a b := by
  unfold risk prob
  simp only [avg,div_eq_mul_inv, ← sum_mul]
  rw [sum_comm]
  apply congrArg (· * _ )
  apply sum_congr rfl
  intro u _
  by_cases he : G.Adj (point u a) (point u b)
  · simp [fix_edges,he]
  · simp [fix_edges,he]

private theorem omit_endpoints (a b : V n D) (v : V n d) (r : Option (Fin n))
    (u w : Draw n d D) (huw : ∀ i ∉ ({a,b} : State n D), u i = w i) :
    load (probe G a b v r) u = load (probe G a b v r) w := by
  apply sum_congr rfl
  intro i hi
  by_cases he : i ∈ ({a,b} : State n D)
  · simp only [mem_insert,mem_singleton] at he
    rcases he with rfl | rfl <;> simp [probe]
  · rw [huw i he]

private theorem one_alarm [Nonempty (Fin (2*d))] (hf : loadsFit G D L)
    (P : Draw n d D → Prop) (hc : controlled P (toll D))
    (a b : V n D) (hp : ∀ u v : Draw n d D, (∀ i ∉ ({a,b} : State n D), u i = v i) → (P u ↔ P v))
    (r : Option (Fin n)) :
    prob (fun u => P u ∧ G.Adj (point u a) (point u b) ∧
       bound D L r - 1 < load (probe G a b (point u a) r) u) ≤
    risk G a b * (1/(D:ℝ)^4 * mass P) := by
  let Q (x : Fin (2*d)) (u : Draw n d D) := P u ∧
    bound D L r - 1 < load (probe G a b (a.1,x) r) u
  refine (prob_cover univ _ (fun x u => fix_edges G a b x u ∧ Q x u) ?_).trans ?_
  · rintro u ⟨hu,he,hl⟩
    exact ⟨u a,mem_univ _,⟨rfl,he⟩,hu,hl⟩
  rw [← fix_sum, sum_mul]
  refine sum_le_sum fun x _ => ?_
  rw [prob_split {a,b} (fix_edges G a b x) (Q x) ?_ ?_]
  · apply mul_le_mul_of_nonneg_left _ (prob_nonneg _)
    refine le_trans (le_of_eq ?_) (hf P hc a b (a.1,x) r)
    rw [restricted,prob]
    congr 1
    funext u
    by_cases hu : P u <;> simp [Q,hu]
  · intro u v hu
    simp only [fix_edges,point,hu a (by simp),hu b (by simp)]
  · intro u v hu
    simp only [Q,hp u v hu,omit_endpoints a b (a.1,x) r u v hu (G := G)]

theorem alarm_bound [Nonempty (Fin (2*d))] (hf : loadsFit G D L)
    (P : Draw n d D → Prop) (hc : controlled P (toll D))
    (a b : V n D) (hp : ∀ u v : Draw n d D, (∀ i ∉ ({a,b} : State n D), u i = v i) → (P u ↔ P v)) :
    prob (fun u => P u ∧ alarm G L a b u) ≤
    2 * risk G a b * (1/(D:ℝ)^4 * mass P) := by
  refine le_trans (prob_union (Q := fun u => P u ∧ G.Adj (point u a) (point u b) ∧
    bound D L (none : Option (Fin n)) - 1 < load (probe G a b (point u a) none) u)
    (R := fun u => P u ∧ G.Adj (point u a) (point u b) ∧
    bound D L (some b.1) - 1 < load (probe G a b (point u a) (some b.1)) u) ?_) ?_
  · rintro u ⟨hu,he,r,hr,hl⟩
    simp only [mem_insert,mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact Or.inl ⟨hu,he,hl⟩
    · exact Or.inr ⟨hu,he,hl⟩
  · rw [two_mul (risk G a b),add_mul]
    exact add_le_add (one_alarm hf P hc a b hp _) (one_alarm hf P hc a b hp _)
end
end Transversals.Sparse.Sample
