module

public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Prescribed.SmallRows

/-!
# At most one or two conflicts for every label

Let `k` be `1` or `2`, and let every label `v` have at most `min k (size v - k)` conflicts. Then
there is a random partial transversal that contains every label `v` with probability `1 / size v`.
If all rows have at most `2 k` labels, this is the theorem for rows of different sizes. Otherwise
delete a random label from a row with more than `2 k` labels, and use induction: in this row a
label remains with probability `(n - 1) / n`, and then it is chosen with probability `1 / (n -
1)`.
-/

@[expose] public section

namespace Prescribed
open Finset

variable {V ι : Type*} [Fintype V] [DecidableEq V] [DecidableEq ι]
  {G : SimpleGraph V} {row : V → ι}

/-- The number of labels of `Z` in the row of `v`. -/
def sizeIn (row : V → ι) (Z : Finset V) (v : V) : ℕ := #{u ∈ Z | row u = row v}

/-- Some random partial transversal contains every label `v` with probability `p v`. -/
def Attains (G : SimpleGraph V) (row : V → ι) (p : V → ℝ) : Prop :=
  ∃ μ, IsLaw (partials G row) μ ∧ ∀ v, marginal μ v = p v

omit [DecidableEq ι] in
/-- The mean of finitely many attained functions is attained. -/
theorem Attains.mean {α : Type*} {T : Finset α} (hT : T.Nonempty) {p : α → V → ℝ}
    (h : ∀ u ∈ T, Attains G row (p u)) : Attains G row fun v => (∑ u ∈ T, p u v) / #T := by
  choose! μ law hμ using h
  have pos : (0 : ℝ) < #T := Nat.cast_pos.2 (card_pos.2 hT)
  refine ⟨fun S => (∑ u ∈ T, μ u S) / #T, ⟨fun S => ?_, fun S hS => ?_, ?_⟩, fun v => ?_⟩
  · exact div_nonneg (sum_nonneg fun u hu => (law u hu).nonneg S) pos.le
  · rw [sum_eq_zero fun u hu => (law u hu).supp S hS, zero_div]
  · rw [← sum_div, sum_comm, sum_congr rfl fun u hu => (law u hu).total, sum_const, nsmul_eq_mul,
      mul_one, div_self pos.ne']
  · rw [marginal, ← sum_div, sum_comm]
    exact congrArg (· / _) (sum_congr rfl fun u hu => hμ u hu v)

omit [DecidableEq ι] in
/-- A random partial transversal of the labels in `Z` is one of all labels. -/
theorem Attains.of_subtype {Z : Finset V} {p : V → ℝ} (hp : ∀ v ∉ Z, p v = 0)
    (h : Attains (G.comap ((↑) : Z → V)) (fun v : Z => row v) fun v => p v) : Attains G row p := by
  obtain ⟨μ, law, hμ⟩ := h
  let e : Finset Z ↪ Finset V := mapEmbedding (Function.Embedding.subtype _) |>.toEmbedding
  have mem : ∀ (S : Finset Z) (v : V), v ∈ e S ↔ ∃ h : v ∈ Z, (⟨v, h⟩ : Z) ∈ S := by
    intro S v
    simp [e, mapEmbedding_apply]
  -- the law of the same set, as a set of labels in `V`
  let ν : Finset V → ℝ := fun S => ∑ T with e T = S, μ T
  have sum_ν : ∀ q : Finset V → Prop, [DecidablePred q] →
      ∑ S with q S, ν S = ∑ T with q (e T), μ T := by
    intro q _
    simp only [ν]
    rw [sum_comm' (t' := {T | q (e T)}) (s' := fun T => {e T})]
    · simp
    · intro S T
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨fun h => ⟨h.2.symm, h.2 ▸ h.1⟩, fun h => ⟨h.1 ▸ h.2, h.1.symm⟩⟩
  refine ⟨ν, ⟨fun S => sum_nonneg fun T _ => law.nonneg T, fun S hS => ?_, ?_⟩, fun v => ?_⟩
  · refine sum_eq_zero fun T hT => law.supp T fun hT' => hS ?_
    obtain rfl := (mem_filter.1 hT).2
    have h := mem_partials.1 hT'
    refine mem_partials.2 ⟨fun x hx y hy hxy => ?_, fun x hx y hy => ?_⟩
    all_goals
      obtain ⟨hxZ, hx⟩ := (mem T x).1 hx
      obtain ⟨hyZ, hy⟩ := (mem T y).1 hy
    · exact congrArg Subtype.val (h.inj _ hx _ hy hxy)
    · exact h.indep _ hx _ hy
  · have := sum_ν fun _ => True
    simp only [filter_true] at this
    rw [this, law.total]
  · rw [marginal, sum_ν fun S => v ∈ S]
    by_cases hv : v ∈ Z
    · refine Eq.trans ?_ (hμ ⟨v, hv⟩)
      rw [marginal]
      refine sum_congr (filter_congr fun T _ => ?_) fun _ _ => rfl
      rw [mem]
      exact ⟨fun h => h.2, fun h => ⟨hv, h⟩⟩
    · rw [hp v hv]
      refine sum_eq_zero fun T hT => absurd ((mem T v).1 (mem_filter.1 hT).2).1 hv

open scoped Classical in
/-- **At most one or two conflicts**, for the labels in a set `Z`. -/
theorem attains_of_few_conflicts {k : ℕ} (hk₀ : 1 ≤ k) (hk : k ≤ 2) (Z : Finset V)
    (few : ∀ v ∈ Z, #{u ∈ Z | G.Adj v u} ≤ k ∧ #{u ∈ Z | G.Adj v u} + k ≤ sizeIn row Z v) :
    Attains G row fun v => if v ∈ Z then (sizeIn row Z v : ℝ)⁻¹ else 0 := by
  induction h : #Z using Nat.strong_induction_on generalizing Z with
  | _ N ih =>
  by_cases large : ∃ x ∈ Z, 2 * k < sizeIn row Z x
  · -- delete a random label from the row of `x`
    obtain ⟨x, -, hx⟩ := large
    set T : Finset V := {u ∈ Z | row u = row x} with hT
    have cardT : #T = sizeIn row Z x := rfl
    have ne : T.Nonempty := card_pos.1 (by omega)
    have same : ∀ v, row v = row x → sizeIn row Z v = #T := fun v hv => by
      rw [cardT, sizeIn, sizeIn, hv]
    have deleted : ∀ u ∈ T, ∀ v, sizeIn row (Z.erase u) v =
        if row v = row x then #T - 1 else sizeIn row Z v := by
      intro u hu v
      obtain ⟨hu, hux⟩ := mem_filter.1 hu
      rw [sizeIn, filter_erase]
      split_ifs with hv
      · rw [card_erase_of_mem (mem_filter.2 ⟨hu, hux.trans hv.symm⟩), ← same v hv, sizeIn]
      · rw [erase_eq_of_notMem fun h => hv ((mem_filter.1 h).2.symm.trans hux), sizeIn]
    have step := Attains.mean ne fun u hu =>
      ih _ (h ▸ card_erase_lt_of_mem (mem_filter.1 hu).1) (Z.erase u) (fun v hv => by
        have old := few v (mem_of_mem_erase hv)
        have le : #{t ∈ Z.erase u | G.Adj v t} ≤ #{t ∈ Z | G.Adj v t} :=
          card_le_card (filter_subset_filter _ (erase_subset u Z))
        rw [deleted u hu v]
        split_ifs <;> omega) rfl
    convert step using 2 with v
    have pos : (0 : ℝ) < #T := Nat.cast_pos.2 (card_pos.2 ne)
    rw [eq_div_iff pos.ne']
    by_cases hv : v ∈ Z
    · by_cases hvx : row v = row x
      · have hvT : v ∈ T := mem_filter.2 ⟨hv, hvx⟩
        have one : (1 : ℝ) < #T := by
          have : 1 < #T := by omega
          exact_mod_cast this
        rw [ite_eq_left hv, same v hvx, inv_mul_cancel₀ pos.ne', ← add_sum_erase T _ hvT,
          ite_eq_right (notMem_erase v Z), zero_add,
          sum_congr rfl fun u hu => by
            rw [ite_eq_left (mem_erase.2 ⟨(ne_of_mem_erase hu).symm, hv⟩),
              deleted u (mem_of_mem_erase hu) v, ite_eq_left hvx],
          sum_const, card_erase_of_mem hvT, nsmul_eq_mul]
        refine (mul_inv_cancel₀ ?_).symm
        rw [Nat.cast_pred (card_pos.2 ne)]
        linarith
      · rw [ite_eq_left hv, sum_congr rfl fun u hu => by
            rw [ite_eq_left (mem_erase.2
                ⟨fun h => hvx ((congrArg row h).trans (mem_filter.1 hu).2), hv⟩),
              deleted u hu v, ite_eq_right hvx], sum_const, nsmul_eq_mul, mul_comm]
    · rw [ite_eq_right hv, zero_mul,
        sum_eq_zero fun u _ => ite_eq_right fun h => hv (mem_of_mem_erase h)]
  · -- now every row has at most `2 k` labels
    push Not at large
    refine Attains.of_subtype (Z := Z) (fun v hv => ite_eq_right hv) ?_
    have count : ∀ q : V → Prop, [DecidablePred q] → #{u : Z | q u} = #{u ∈ Z | q u} := by
      intro q _
      rw [← card_map (Function.Embedding.subtype _)]
      congr 1
      ext v
      simp [and_comm]
    have hsize : ∀ v : Z, size (fun u : Z => row u) v = sizeIn row Z v := fun v =>
      count fun u => row u = row v
    obtain ⟨H, hH⟩ : ∃ H, H = G.comap ((↑) : Z → V) := ⟨_, rfl⟩
    have degree : ∀ v, #{u | H.Adj v u} = #{u ∈ Z | G.Adj v u} := fun v => by
      rw [← count fun u => G.Adj v u]
      exact congrArg card (filter_congr fun u _ => by rw [hH, SimpleGraph.comap_adj])
    rw [← hH]
    have main := exists_law_of_small_rows (G := H)
      (row := fun u : Z => row u) (b := 2 * k) (fun x y _ => ?_)
      (fun v => (hsize v).trans_le (large v v.2)) fun v hv => ?_
    · obtain ⟨μ, law, hμ⟩ := main
      exact ⟨μ, law, fun v => by rw [hμ, hsize]; exact (ite_eq_left v.2).symm⟩
    · rw [filter_or, hsize, hsize]
      refine (card_union_le _ _).trans ((Nat.add_le_add (degree x).le (degree y).le).trans ?_)
      have := few x x.2
      have := few y y.2
      exact le_min (by omega) (by omega)
    · rw [hsize] at hv
      refine (degree v).trans_le ?_
      have := few v v.2
      omega

end Prescribed
