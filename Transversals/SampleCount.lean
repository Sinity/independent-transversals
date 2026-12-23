module

public import Transversals.Sample

@[expose] public section

/-! Expected transversal count under independent sampling with replacement. -/
namespace Transversals.Sparse.Sample

open Finset Transversals.Batch OMA.S_independent_transversals_count_at_twice_maximum_degree
open scoped Classical

variable {n d D : ℕ}

private theorem average_sum {α β : Type} [Fintype α] (s : Finset β) (g : β → α → ℝ) :
    avg (fun u => ∑ i ∈ s, g i u) = ∑ i ∈ s, avg (g i) := by
  unfold avg
  rw [sum_comm]
  simp only [div_eq_mul_inv,sum_mul]

/-- Reading the sampled label at a fixed position in each row gives a uniform
assignment, since those positions have distinct first coordinates. -/
private theorem assignment_prob (hd : 1 ≤ d) (f : Fin n → Fin (2*D)) (g : Fin n → Fin (2*d)) :
    avg (fun u : Draw n d D => if (fun i => u (i,f i)) = g then (1 : ℝ) else 0) =
      (1 / (2 * (d : ℝ))) ^ n := by
  let : Nonempty (Fin (2*d)) := ⟨⟨0,by omega⟩⟩
  let e : Fin n → V n D := fun i => (i,f i)
  let h : V n D → Fin (2*d) → ℝ := fun v x => if x = g v.1 then 1 else 0
  have inj : Function.Injective e := fun _ _ he => congrArg Prod.fst he
  have av (v : V n D) : avg (h v) = 1 / (2 * (d : ℝ)) := by simp [avg,h]
  calc
    _ = avg (fun u : Draw n d D => ∏ v ∈ univ.image e, h v (u v)) := by
      apply congrArg avg
      funext u
      rw [prod_image inj.injOn]
      simp only [h,e,Fintype.prod_boole,funext_iff]
      split_ifs <;> rfl
    _ = ∏ v ∈ univ.image e, avg (h v) := avg_product _ h
    _ = _ := by
      simp only [av,prod_const,card_image_of_injective _ inj,
      card_univ,Fintype.card_fin]

theorem sample_count (hd : 1 ≤ d) (G : SimpleGraph (V n d)) :
    avg (fun u : Draw n d D => (transversalCount n D (induced G u) : ℝ)) =
      ((D : ℝ)/d)^n * (transversalCount n d G : ℝ) := by
  let S := univ.filter (fun g : Fin n → Fin (2*d) =>
    ∀ i j : Fin n, i ≠ j → ¬G.Adj (i,g i) (j,g j))
  have count (u : Draw n d D) : (transversalCount n D (induced G u) : ℝ) =
      ∑ f : Fin n → Fin (2*D), ∑ g ∈ S, if (fun i => u (i,f i)) = g then (1 : ℝ) else 0 := by
    simp only [sum_ite_eq, S, mem_filter, mem_univ, true_and, sum_boole]
    rfl
  simp_rw [count,average_sum,assignment_prob hd]
  change _ = ((D : ℝ)/d)^n * (S.card : ℝ)
  rw [sum_const,nsmul_eq_mul,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fun,
    Fintype.card_fin,Fintype.card_fin,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat,
    mul_left_comm,← mul_pow]
  have e : (2 * (D : ℝ)) * (1 / (2 * (d : ℝ))) = (D : ℝ) / d := by ring
  rw [e,mul_comm]

end Transversals.Sparse.Sample
