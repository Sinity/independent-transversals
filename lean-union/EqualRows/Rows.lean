module

public import EqualRows.Entropy
public import Mathlib.Data.Fintype.CardEmbedding

/-!
# Equal rows

Consider `n` rows that are copies of the same set `V` of labels, all with the same weights. Two
labels in different rows are in conflict if they are copies of the same label or of adjacent labels.
A choice `f : Fin n → V` of one label from every row has no conflict exactly if its values form an
independent set of size `n`, and every such set comes from `n!` choices. So the capacity form and
the entropy form of the greedy bound become statements about `n` equal rows.
-/

@[expose] public section

namespace EqualRows
open Finset Real

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {n : ℕ} {q : V → ℝ}

/-- The labels chosen in different rows are different and not adjacent. -/
def NoConflict (G : SimpleGraph V) (f : Fin n → V) : Prop :=
  ∀ i j, i ≠ j → f i ≠ f j ∧ ¬G.Adj (f i) (f j)

omit [Fintype V] in
theorem NoConflict.injective {f : Fin n → V} (h : NoConflict G f) : Function.Injective f :=
  fun i j hij => by_contra fun hne => (h i j hne).1 hij

omit [Fintype V] in
open scoped Classical in
theorem NoConflict.isNIndepSet {f : Fin n → V} (h : NoConflict G f) :
    G.IsNIndepSet n (univ.image f) := by
  refine ⟨fun x hx y hy hxy => ?_, ?_⟩
  · obtain ⟨i, -, rfl⟩ := mem_image.1 (mem_coe.1 hx)
    obtain ⟨j, -, rfl⟩ := mem_image.1 (mem_coe.1 hy)
    exact (h i j fun hij => hxy (by rw [hij])).2
  · rw [card_image_of_injective _ h.injective, card_univ, Fintype.card_fin]

open scoped Classical in
/-- Every independent set of size `n` comes from `n!` choices. -/
theorem card_fibre {S : Finset V} (hS : G.IsNIndepSet n S) :
    #{f : Fin n → V | NoConflict G f ∧ univ.image f = S} = n.factorial := by
  have : ({f : Fin n → V | NoConflict G f ∧ univ.image f = S} : Finset (Fin n → V)) =
      (univ : Finset (Fin n ↪ S)).image fun e i => (e i : V) := by
    ext f
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · rintro ⟨h, rfl⟩
      exact ⟨⟨fun i => ⟨f i, mem_image_of_mem f (mem_univ i)⟩,
        fun i j hij => h.injective (congrArg Subtype.val hij)⟩, rfl⟩
    · rintro ⟨e, rfl⟩
      have inj : Function.Injective fun i => (e i : V) := Subtype.val_injective.comp e.injective
      refine ⟨fun i j hij => ⟨inj.ne hij, hS.isIndepSet (e i).2 (e j).2 (inj.ne hij)⟩, ?_⟩
      refine eq_of_subset_of_card_le (image_subset_iff.2 fun i _ => (e i).2) ?_
      rw [card_image_of_injective _ inj, card_univ, Fintype.card_fin, hS.card_eq]
  rw [this, card_image_of_injective, card_univ, Fintype.card_embedding_eq, Fintype.card_fin,
    Fintype.card_coe, hS.card_eq, Nat.descFactorial_self]
  exact fun e e' h => DFunLike.ext _ _ fun i => Subtype.ext (congrFun h i)

open scoped Classical in
/-- Sums over the choices without conflict are sums over independent sets. -/
theorem sum_noConflict (G : SimpleGraph V) (n : ℕ) (g : Finset V → ℝ) :
    ∑ f : Fin n → V with NoConflict G f, g (univ.image f) =
      n.factorial * ∑ S : Finset V with G.IsNIndepSet n S, g S := by
  rw [← sum_fiberwise_of_maps_to (t := {S : Finset V | G.IsNIndepSet n S})
    (g := fun f : Fin n → V => univ.image f)
    (fun f hf => by simpa using (mem_filter.1 hf).2.isNIndepSet), mul_sum]
  refine sum_congr rfl fun S hS => ?_
  rw [filter_filter, sum_congr rfl fun f hf => by rw [(mem_filter.1 hf).2.2], sum_const,
    card_fibre (mem_filter.1 hS).2, nsmul_eq_mul]

open scoped Classical in
theorem light_mul (light : ∀ x, n * (q x + ∑ y with G.Adj x y, q y) ≤ 1) :
    LightNeighbourhoods G fun x => n * q x := fun x => by
  rw [← mul_sum, ← mul_add]
  exact light x

open scoped Classical in
/-- **Equal rows.** Every row has the law `q`, and every label together with the labels adjacent to
it has weight at most `1 / n` in each row. Then independent choices from the `n` rows have no
conflict with probability at least `n! / n ^ n`. -/
theorem factorial_div_le (hq : ∀ x, 0 ≤ q x) (total : ∑ x, q x = 1)
    (light : ∀ x, n * (q x + ∑ y with G.Adj x y, q y) ≤ 1) :
    (n.factorial : ℝ) / n ^ n ≤ ∑ f : Fin n → V with NoConflict G f, ∏ i, q (f i) := by
  have hQ : ∀ x, 0 ≤ n * q x := fun x => mul_nonneg n.cast_nonneg (hq x)
  have key : 1 ≤ indepSum G n fun x => n * q x := by
    refine le_of_eq_of_le ?_ (prod_div_rpow_le_indepSum hQ (by rw [← mul_sum, total, mul_one])
      (light_mul light) hQ)
    refine (prod_eq_one fun x _ => ?_).symm
    obtain h | h := (hQ x).eq_or_lt
    · rw [← h, rpow_zero]
    · rw [div_self h.ne', one_rpow]
  have scale : indepSum G n (fun x => n * q x) = n ^ n * indepSum G n q := by
    simp only [indepSum, mul_sum]
    refine sum_congr rfl fun S hS => ?_
    rw [prod_mul_distrib, prod_const, (mem_filter.1 hS).2.card_eq]
  have count : ∑ f : Fin n → V with NoConflict G f, ∏ i, q (f i) =
      n.factorial * indepSum G n q := by
    rw [indepSum, ← sum_noConflict]
    refine sum_congr rfl fun f hf => ?_
    rw [prod_image fun i _ j _ h => (mem_filter.1 hf).2.injective h]
  have pos : (0 : ℝ) < n ^ n := by
    exact_mod_cast Nat.pow_self_pos
  rw [count, div_le_iff₀ pos, mul_assoc, mul_comm (indepSum G n q), ← scale]
  exact le_mul_of_one_le_right n.factorial.cast_nonneg key

open scoped Classical in
/-- **Equal rows, counting form.** If there are `r` labels and every label is adjacent to at most
`r / n - 1` others, then at least `r ^ n * n! / n ^ n` of the `r ^ n` choices have no conflict. -/
theorem card_pow_mul_factorial_le (G : SimpleGraph V) (n : ℕ)
    (light : ∀ x, n * (1 + #{y | G.Adj x y}) ≤ Fintype.card V) :
    Fintype.card V ^ n * n.factorial ≤ n ^ n * #{f : Fin n → V | NoConflict G f} := by
  obtain h | h := (Fintype.card V).eq_zero_or_pos
  · obtain rfl | hn := n.eq_zero_or_pos
    · have : 1 ≤ #{f : Fin 0 → V | NoConflict G f} := Nat.succ_le_of_lt <|
        card_pos.2 ⟨fun i => i.elim0, mem_filter.2 ⟨mem_univ _, fun i => i.elim0⟩⟩
      simpa only [pow_zero, one_mul, Nat.factorial_zero] using this
    · simp [h, hn.ne']
  · have r0 : (0 : ℝ) < Fintype.card V := by exact_mod_cast h
    have key := factorial_div_le (G := G) (n := n) (q := fun _ => (Fintype.card V : ℝ)⁻¹)
      (fun _ => by positivity) (by simp [r0.ne']) fun x => by
        rw [sum_const, nsmul_eq_mul, ← one_add_mul, ← mul_assoc, ← div_eq_mul_inv,
          div_le_one r0]
        exact_mod_cast light x
    have pos : (0 : ℝ) < n ^ n := by exact_mod_cast Nat.pow_self_pos
    simp only [prod_const, card_univ, Fintype.card_fin, sum_const, nsmul_eq_mul, inv_pow] at key
    rw [← div_eq_mul_inv, div_le_div_iff₀ pos (by positivity)] at key
    have : (Fintype.card V : ℝ) ^ n * n.factorial ≤
        n ^ n * #{f : Fin n → V | NoConflict G f} := by linarith
    exact_mod_cast this

open scoped Classical in
/-- **Entropy form for equal rows.** There is a random choice `f` without conflict that chooses
every label in every row with its probability `q x`, and whose relative entropy with respect to
independent choices is at most `log (n ^ n / n!)`. -/
theorem exists_row_law (hq : ∀ x, 0 ≤ q x) (total : ∑ x, q x = 1)
    (light : ∀ x, n * (q x + ∑ y with G.Adj x y, q y) ≤ 1) :
    ∃ ν : (Fin n → V) → ℝ, (∀ f, 0 ≤ ν f) ∧ (∀ f, ¬NoConflict G f → ν f = 0) ∧ ∑ f, ν f = 1 ∧
      (∀ i x, ∑ f with f i = x, ν f = q x) ∧
      ∑ f, ν f * log (ν f / ∏ i, q (f i)) ≤ log (n ^ n / n.factorial) := by
  obtain ⟨μ, ⟨μ0, supp, μ1, entropy⟩, marginal⟩ := exists_law (n := n)
    (fun x => mul_nonneg n.cast_nonneg (hq x)) (by rw [← mul_sum, total, mul_one])
    (light_mul light)
  have fac : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  let ν : (Fin n → V) → ℝ := fun f => if NoConflict G f then μ (univ.image f) / n.factorial else 0
  have ν0 : ∀ f, 0 ≤ ν f := fun f => by
    simp only [ν]
    split_ifs
    exacts [div_nonneg (μ0 _) fac.le, le_rfl]
  -- a sum over `f` becomes a sum over independent sets
  have transfer : ∀ g : Finset V → ℝ, ∑ f, ν f * g (univ.image f) = ∑ S, μ S * g S := by
    intro g
    have := sum_noConflict G n fun S => μ S / n.factorial * g S
    simp only [ν, ite_mul, zero_mul, ← sum_filter]
    rw [this, mul_sum, sum_filter]
    refine sum_congr rfl fun S _ => ?_
    split_ifs with hS
    · field_simp
    · rw [supp S hS, zero_mul]
  have ν1 : ∑ f, ν f = 1 := by simpa [μ1] using transfer fun _ => 1
  -- all rows have the same law
  have same : ∀ i j x, ∑ f with f i = x, ν f = ∑ f with f j = x, ν f := by
    intro i j x
    have invariant : ∀ f : Fin n → V, ν (f ∘ Equiv.swap i j) = ν f := by
      intro f
      have h1 : NoConflict G (f ∘ Equiv.swap i j) ↔ NoConflict G f := by
        refine ⟨fun h k l hkl => ?_, fun h k l hkl => h _ _ ((Equiv.swap i j).injective.ne hkl)⟩
        simpa using h (Equiv.swap i j k) (Equiv.swap i j l) ((Equiv.swap i j).injective.ne hkl)
      have h2 : univ.image (f ∘ Equiv.swap i j) = univ.image f := by
        rw [← image_image, image_univ_equiv]
      simp only [ν, h1, h2]
    rw [sum_filter, sum_filter, ← (Equiv.arrowCongr (Equiv.swap i j) (Equiv.refl V)).sum_comp]
    refine sum_congr rfl fun f _ => ?_
    have : (Equiv.arrowCongr (Equiv.swap i j) (Equiv.refl V)) f = f ∘ Equiv.swap i j := by
      funext k
      simp [Equiv.arrowCongr]
    rw [this, invariant]
    simp
  have row : ∀ i x, ∑ f with f i = x, ν f = q x := by
    intro i x
    have n0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Fin.pos i).ne'
    have h1 : ∑ j : Fin n, ∑ f with f j = x, ν f = n * ∑ f with f i = x, ν f := by
      rw [sum_congr rfl fun j _ => same j i x]
      simp
    have h2 : ∑ j : Fin n, ∑ f with f j = x, ν f = n * q x := by
      rw [← marginal x, sum_filter]
      have := transfer fun S => if x ∈ S then 1 else 0
      simp only [mul_ite, mul_one, mul_zero] at this
      rw [← this]
      simp only [sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun f _ => ?_
      by_cases hf : NoConflict G f
      · by_cases hx : x ∈ univ.image f
        · obtain ⟨j, -, rfl⟩ := mem_image.1 hx
          rw [ite_eq_left hx, sum_eq_single j
            (fun k _ hk => ite_eq_right (hf.injective.ne hk)) (by simp), ite_eq_left rfl]
        · rw [ite_eq_right hx]
          exact sum_eq_zero fun j _ => ite_eq_right fun h : f j = x =>
            hx (h ▸ mem_image_of_mem f (mem_univ j))
      · simp [ν, hf]
    exact mul_left_cancel₀ n0 (h1.symm.trans h2)
  refine ⟨ν, ν0, fun f hf => ite_eq_right hf, ν1, row, ?_⟩
  -- the relative entropy
  have term : ∀ f, ν f * log (ν f / ∏ i, q (f i)) =
      ν f * (log (μ (univ.image f)) - log n.factorial) - ∑ i, ν f * log (q (f i)) := by
    intro f
    obtain h | h := (ν0 f).eq_or_lt
    · simp [← h]
    · have hf : NoConflict G f := by
        by_contra hf
        simp [ν, hf] at h
      have q0 : ∀ i, 0 < q (f i) := fun i => by
        rw [← row i (f i)]
        exact h.trans_le (single_le_sum (fun f _ => ν0 f) (by simp))
      have e : ν f = μ (univ.image f) / n.factorial := ite_eq_left hf
      have hμ : μ (univ.image f) ≠ 0 := fun h0 => by simp [e, h0] at h
      rw [log_div h.ne' (prod_pos fun i _ => q0 i).ne', log_prod fun i _ => (q0 i).ne', ← mul_sum,
        ← mul_sub]
      congr 2
      rw [e, log_div hμ fac.ne']
  have part : ∀ i : Fin n, ∑ f, ν f * log (q (f i)) = ∑ x, q x * log (q x) := by
    intro i
    rw [← sum_fiberwise_of_maps_to (t := univ) (g := fun f : Fin n → V => f i)
      fun _ _ => mem_univ _]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_congr rfl fun f hf => by rw [(mem_filter.1 hf).2], ← sum_mul, row]
  have large : ∑ x, negMulLog (n * q x) = -(n * log n) - n * ∑ x, q x * log (q x) := by
    have e : ∀ x, negMulLog (n * q x) = -(n * log n) * q x - n * (q x * log (q x)) := by
      intro x
      rw [negMulLog_mul, negMulLog, negMulLog]
      ring
    simp only [e, sum_sub_distrib, ← mul_sum, total, mul_one]
  have first : ∑ f, ν f * (log (μ (univ.image f)) - log n.factorial) =
      -∑ S, negMulLog (μ S) - log n.factorial := by
    rw [transfer fun S => log (μ S) - log n.factorial]
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, μ1, one_mul, negMulLog, neg_mul,
      sum_neg_distrib, neg_neg]
  have pos : (0 : ℝ) < n ^ n := by exact_mod_cast Nat.pow_self_pos
  simp only [term, sum_sub_distrib, first]
  rw [sum_comm, sum_congr rfl fun i _ => part i, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, log_div pos.ne' fac.ne', log_pow]
  linarith

end EqualRows
