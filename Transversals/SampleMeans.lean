module

public import Transversals.Sample

@[expose] public section

namespace Transversals.Sparse.Sample
open Finset Transversals.Batch
open scoped Classical
noncomputable section

private theorem avgSum {ι α : Type} [Fintype ι] [Fintype α] (f : ι → α → ℝ) :
    avg (fun x => ∑ i, f i x) = ∑ i, avg (f i) := by
  unfold avg
  rw [sum_comm]
  simp only [div_eq_mul_inv,sum_mul]

section Pair
variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [Nonempty α]

private theorem avgEval (i : ι) (f : α → ℝ) :
    avg (fun u : ι → α => f (u i)) = avg f := by
  simpa only [prod_singleton] using avg_product {i} (fun _ => f)

private theorem avgTwo {a b : ι} (hab : a ≠ b) (f : α → α → ℝ) :
    avg (fun u : ι → α => f (u a) (u b)) = avg (fun x => avg (f x)) := by
  let g (x y : α) : ℝ := if y = x then 1 else 0
  have h (x : α) : avg (fun u : ι → α => g x (u a) * f x (u b)) =
      avg (f x) / Fintype.card α := by
    rw [avg_indep {a} (fun u => g x (u a)) (fun u => f x (u b))
      (fun u v e => congrArg (g x) (e a (mem_singleton_self _)))
      (fun u v e => congrArg (f x) (e b (by simp [Ne.symm hab]))),
      avgEval,avgEval]
    simp [g,avg,div_eq_mul_inv,mul_comm]
  calc
    _ = avg (fun u : ι → α => ∑ x, g x (u a) * f x (u b)) := by simp [g,ite_mul]
    _ = ∑ x, avg (fun u : ι → α => g x (u a) * f x (u b)) :=
      avgSum (fun x (u : ι → α) => g x (u a) * f x (u b))
    _ = _ := by simp only [h]; simp only [avg,div_eq_mul_inv,sum_mul]

end Pair

variable {n d D : ℕ} {G : SimpleGraph (V n d)} {L : ℝ}

private def fraction (G : SimpleGraph (V n d)) (v : V n d) (i : Fin n) : ℝ :=
  ((nbrs G v i).card : ℝ) / (2*d)

private theorem adjacentMean (G : SimpleGraph (V n d)) (v : V n d) (i : Fin n) :
    avg (fun x : Fin (2*d) => if G.Adj v (i,x) then 1 else 0) = fraction G v i := by
  simp only [avg, fraction, nbrs, sum_boole, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat]

private theorem totalFraction (hd : 1 ≤ d) (hG : Bounded G) (v : V n d) :
    (∑ b : V n D, fraction G v b.1) ≤ (D : ℝ) := by
  have degree : (∑ i, (nbrs G v i).card) ≤ d := by
    simpa only [nbrs,V,card_filter,Fintype.sum_prod_type] using hG v
  have hr : (∑ i, ((nbrs G v i).card : ℝ)) ≤ (d : ℝ) := by exact_mod_cast degree
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  rw [Fintype.sum_prod_type]
  simp only [fraction,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_mul,Nat.cast_ofNat,← mul_sum,div_eq_mul_inv,← sum_mul]
  rw [← mul_assoc,← div_eq_mul_inv,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α := ℝ) D)]

theorem risk_sum (hd : 1 ≤ d) (hG : Bounded G) (a : V n D) :
    (∑ b, risk G a b) ≤ D := by
  have : Nonempty (Fin (2*d)) := ⟨⟨0,by omega⟩⟩
  calc
    _ ≤ ∑ b : V n D, avg (fun x : Fin (2*d) => fraction G (a.1,x) b.1) := by
      refine sum_le_sum fun b _ => ?_
      by_cases he : a = b
      · subst b
        simp only [risk,prob,G.irrefl,ite_false,avg_const]
        exact avg_nonneg fun _ => by unfold fraction; positivity
      · unfold risk prob point
        refine le_of_eq ?_
        exact (avgTwo he (fun x y : Fin (2*d) =>
          if G.Adj (a.1,x) (b.1,y) then 1 else 0)).trans
          (congrArg avg (funext fun x => adjacentMean G (a.1,x) b.1))
    _ = avg (fun x : Fin (2*d) => ∑ b : V n D, fraction G (a.1,x) b.1) :=
      (avgSum (fun b : V n D => fun x => fraction G (a.1,x) b.1)).symm
    _ ≤ avg (fun _ : Fin (2*d) => (D:ℝ)) := avg_mono fun _ => totalFraction hd hG _
    _ = _ := avg_const _

private theorem probeBound (G : SimpleGraph (V n d)) (a b : V n D) (v : V n d)
    (r : Option (Fin n)) (i : V n D) :
    avg (probe G a b v r i) ≤ if within r i then fraction G v i.1 else 0 := by
  by_cases h : within r i
  · rw [ite_eq_left h, ← adjacentMean]
    apply avg_mono
    intro x
    unfold probe
    split
    next he => rw [ite_eq_left he.2.2.2]
    next => split <;> simp
  · simp only [probe,h,false_and,and_false,ite_false,avg]
    simp

theorem probe_mean (hd : 1 ≤ d) (hD : 1 ≤ D) (hG : Bounded G)
    (hl : Local G (L*d/(2*D))) (a b : V n D) (v : V n d) (r : Option (Fin n)) :
    avg (load (probe G a b v r)) ≤ (match r with | none => (D:ℝ) | some _ => L/2) := by
  have : Nonempty (Fin (2*d)) := ⟨⟨0,by omega⟩⟩
  rw [avg_load]
  refine (sum_le_sum fun i _ => probeBound G a b v r i).trans ?_
  cases r with
  | none => simpa [within] using totalFraction (D := D) hd hG v
  | some t =>
    have hd' : (0:ℝ) < d := by exact_mod_cast hd
    have hD' : (0:ℝ) < D := by exact_mod_cast hD
    rw [Fintype.sum_prod_type]
    simp only [within,reduceCtorEq,false_or,Option.some.injEq,sum_const,
      card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum,sum_ite_eq,mem_univ,ite_true,
      Nat.cast_mul,Nat.cast_ofNat,fraction]
    calc
      _ ≤ 2*(D : ℝ) * ((L*d/(2*D))/(2*d)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hl v t) (by positivity))
          (by positivity)
      _ = L/2 := by field_simp

end
end Transversals.Sparse.Sample
