module

public import FreeSets.Identity
public import FreeSets.IdentityThree
public import FreeSets.Mass
public import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# One label from each row

`sum4_free4_eq` writes the sum over four labels as a mean over the choices `x` of one label from
each row: it is `24` times the mean number of sets of four rows without conflict. For three labels
this is `sum4_free3_eq`.
-/

@[expose] public section

open Finset Function

namespace FreeSets

variable {I V : Type*} [Fintype I] [DecidableEq I] [Fintype V]

/-- The mean of a function of the labels in some rows. -/
lemma sum_choice_comp {A : Type*} [Fintype A] [DecidableEq A] {w : I → V → ℝ}
    (w1 : ∀ i, ∑ v, w i v = 1) (e : A ↪ I) (g : (A → V) → ℝ) :
    ∑ x : I → V, (∏ i, w i (x i)) * g (x ∘ e) = ∑ z : A → V, (∏ a, w (e a) (z a)) * g z := by
  classical
  rw [← sum_fiberwise univ fun (y : I → V) ↦ y ∘ e]
  refine sum_congr rfl fun z _ ↦ ?_
  have h (y : I → V) (hy : y ∈ univ.filter fun y : I → V ↦ y ∘ e = z) :
      (∏ p, w p (y p)) * g (y ∘ e) = (∏ p, w p (y p)) * g z := by rw [(mem_filter.mp hy).2]
  rw [sum_congr rfl h, ← sum_mul]
  congr 1
  have : (univ.filter fun y : I → V ↦ y ∘ e = z) =
      Fintype.piFinset fun p ↦ univ.filter fun v ↦ ∀ a, e a = p → v = z a := by
    ext y
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, funext_iff, comp_apply]
    exact ⟨fun h p a ha ↦ ha ▸ h a, fun h a ↦ h _ a rfl⟩
  rw [this, ← prod_univ_sum _ w, ← prod_subset (subset_univ (univ.map e)) fun p _ hp ↦ ?_, prod_map]
  · refine prod_congr rfl fun a _ ↦ ?_
    simp only [e.injective.eq_iff, forall_eq]
    rw [sum_filter, sum_eq_single (z a)] <;> simp +contextual
  · simp only [mem_map, mem_univ, true_and, not_exists] at hp
    simp [hp, w1]

/-- Each set of `k` rows has `k !` orders. -/
lemma sum_embedding (k : ℕ) (F : Finset I → ℝ) :
    ∑ f : Fin k ↪ I, F (univ.map f) = k.factorial * ∑ T ∈ powersetCard k univ, F T := by
  classical
  have maps (f : Fin k ↪ I) (_ : f ∈ univ) : univ.map f ∈ powersetCard k (univ : Finset I) := by
    simp [mem_powersetCard]
  rw [← sum_fiberwise_of_maps_to maps, mul_sum]
  refine sum_congr rfl fun T hT ↦ ?_
  have hT := (mem_powersetCard.mp hT).2
  rw [sum_congr rfl fun f hf ↦ congrArg F (mem_filter.mp hf).2, sum_const, nsmul_eq_mul]
  congr 1
  let e : {f : Fin k ↪ I // univ.map f = T} ≃ (Fin k ≃ T) :=
    { toFun := fun f ↦ Equiv.ofBijective
        (fun a ↦ ⟨f.1 a, f.2.subset (mem_map_of_mem _ (mem_univ a))⟩)
        ⟨fun a b h ↦ f.1.injective (congrArg Subtype.val h), fun ⟨i, hi⟩ ↦ by
          obtain ⟨a, _, h⟩ := mem_map.mp (f.2.symm.subset hi)
          exact ⟨a, Subtype.ext h⟩⟩
      invFun := fun g ↦ ⟨g.toEmbedding.trans (Embedding.subtype _), by
        ext i
        simp only [mem_map, mem_univ, true_and, Embedding.trans_apply, Equiv.coe_toEmbedding,
          Embedding.coe_subtype]
        exact ⟨fun ⟨a, h⟩ ↦ h ▸ (g a).2, fun h ↦ ⟨g.symm ⟨i, h⟩, by simp⟩⟩⟩
      left_inv := fun f ↦ rfl
      right_inv := fun g ↦ Equiv.ext fun _ ↦ rfl }
  rw [← Fintype.card_subtype, Fintype.card_congr e,
    Fintype.card_equiv (Fintype.equivOfCardEq (by simp [hT])), Fintype.card_fin]

/-- The rows `μ i` with the conflicts of the graph `G`. -/
def ofGraph (μ : I → V → ℝ) (nonneg : ∀ i v, 0 ≤ μ i v) (sum_one : ∀ i, ∑ v, μ i v = 1)
    (G : SimpleGraph (I × V)) (row_ne : ∀ p q, G.Adj p q → p.1 ≠ q.1) : System I (I × V) where
  row := Prod.fst
  w p := μ p.1 p.2
  nonneg p := nonneg p.1 p.2
  total i := by
    rw [Fintype.sum_prod_type, sum_eq_single i (fun j _ h ↦ by simp [h]) (by simp)]
    simp [sum_one]
  Adj := G.Adj
  symm _ _ h := h.symm
  row_ne := row_ne

variable {μ : I → V → ℝ} {nonneg : ∀ i v, 0 ≤ μ i v} {sum_one : ∀ i, ∑ v, μ i v = 1}
  {G : SimpleGraph (I × V)} {row_ne : ∀ p q, G.Adj p q → p.1 ≠ q.1}

open scoped Classical in
/-- A sum over `k` labels in different rows without conflict, as a mean over the choices. -/
lemma sum_tuples (sum_one : ∀ i, ∑ v, μ i v = 1) (G : SimpleGraph (I × V)) {k : ℕ}
    (g : (Fin k → I × V) → ℝ)
    (g0 : ∀ (f : Fin k → I) (z : Fin k → V), ¬ Injective f → g (fun a ↦ (f a, z a)) = 0)
    (g1 : ∀ (f : Fin k ↪ I) (z : Fin k → V), g (fun a ↦ (f a, z a)) =
      if ∀ a b, ¬ G.Adj (f a, z a) (f b, z b) then 1 else 0) :
    ∑ y : Fin k → I × V, (∏ a, μ (y a).1 (y a).2) * g y =
      k.factorial * ∑ x : I → V, (∏ i, μ i (x i)) *
        #{T ∈ powersetCard k univ | ∀ i ∈ T, ∀ j ∈ T, ¬ G.Adj (i, x i) (j, x j)} := by
  have h2 : ∑ y : Fin k → I × V, (∏ a, μ (y a).1 (y a).2) * g y =
      ∑ f : Fin k → I, ∑ z : Fin k → V, (∏ a, μ (f a) (z a)) * g fun a ↦ (f a, z a) := by
    rw [← (Equiv.arrowProdEquivProdArrow (Fin k) (fun _ ↦ I) fun _ ↦ V).symm.sum_comp,
      Fintype.sum_prod_type]
    rfl
  rw [h2, ← Fintype.sum_of_injective (fun f : Fin k ↪ I ↦ (f : Fin k → I))
    DFunLike.coe_injective (fun f ↦ ∑ z : Fin k → V, (∏ a, μ (f a) (z a)) * g fun a ↦ (f a, z a)) _
    (fun f hf ↦ sum_eq_zero fun z _ ↦ by
      rw [g0 f z (fun h ↦ hf ⟨⟨f, h⟩, rfl⟩), mul_zero]) fun f ↦ rfl]
  have h3 (f : Fin k ↪ I) : ∑ z : Fin k → V, (∏ a, μ (f a) (z a)) * g (fun a ↦ (f a, z a)) =
      ∑ x : I → V, (∏ i, μ i (x i)) *
        if ∀ i ∈ univ.map f, ∀ j ∈ univ.map f, ¬ G.Adj (i, x i) (j, x j) then 1 else 0 := by
    rw [← sum_choice_comp sum_one f fun z ↦ g fun a ↦ (f a, z a)]
    refine sum_congr rfl fun x _ ↦ ?_
    simp [g1]
  simp only [h3]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [← mul_sum, sum_embedding k fun T ↦
    if ∀ i ∈ T, ∀ j ∈ T, ¬ G.Adj (i, x i) (j, x j) then 1 else 0, sum_boole]
  ring

lemma ofGraph_same (f : I) (g : I) (u v : V) :
    (ofGraph μ nonneg sum_one G row_ne).s (f, u) (g, v) = if f = g then 1 else 0 := rfl

open scoped Classical in
/-- **The sum over four labels as a mean.** -/
theorem sum4_free4_eq : (ofGraph μ nonneg sum_one G row_ne).sum4 Pattern.free4 =
    24 * ∑ x : I → V, (∏ i, μ i (x i)) *
      #{T ∈ powersetCard 4 univ | ∀ i ∈ T, ∀ j ∈ T, ¬ G.Adj (i, x i) (j, x j)} := by
  set S := ofGraph μ nonneg sum_one G row_ne with hS
  have h1 : S.sum4 Pattern.free4 = ∑ y : Fin 4 → I × V, (∏ k, μ (y k).1 (y k).2) *
      (Pattern.free4 (S.pattern (y 0) (y 1) (y 2) (y 3)) : ℝ) := by
    let e : (I × V) × (I × V) × (I × V) × (I × V) ≃ (Fin 4 → I × V) :=
      { toFun := fun p ↦ ![p.1, p.2.1, p.2.2.1, p.2.2.2]
        invFun := fun y ↦ (y 0, y 1, y 2, y 3)
        left_inv := fun p ↦ rfl
        right_inv := fun y ↦ by ext k <;> fin_cases k <;> rfl }
    rw [← e.sum_comp]
    simp only [Fintype.sum_prod_type (α₁ := I × V), System.sum4]
    refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ sum_congr rfl fun c _ ↦
      sum_congr rfl fun d _ ↦ ?_
    rw [Fin.prod_univ_four]
    rfl
  rw [h1, sum_tuples sum_one G _ ?_ ?_]
  · simp [Nat.factorial]
  · intro f z hf
    simp only [Injective, not_forall] at hf
    obtain ⟨k, l, h, hkl⟩ := hf
    have hs (a b : Fin 4) (h : f a = f b) :
        S.s (f a, z a) (f b, z b) = 1 ∧ S.e (f a, z a) (f b, z b) = 0 := by
      have : S.s (f a, z a) (f b, z b) = 1 := by simp [hS, ofGraph_same, h]
      exact ⟨this, S.e_eq_zero this⟩
    obtain ⟨h3, h4⟩ := hs k l h
    obtain ⟨h5, h6⟩ := hs l k h.symm
    simp only [Pattern.free4, System.pattern]
    fin_cases k <;> fin_cases l <;> simp_all
  · intro f z
    have hs (a b : Fin 4) (h : a ≠ b) : S.s (f a, z a) (f b, z b) = 0 := by
      simp [hS, ofGraph_same, h]
    have he (a b : Fin 4) : S.e (f a, z a) (f b, z b) =
        if G.Adj (f a, z a) (f b, z b) then 1 else 0 := rfl
    simp only [Pattern.free4, System.pattern, hs 0 1 (by decide), hs 0 2 (by decide),
      hs 0 3 (by decide), hs 1 2 (by decide), hs 1 3 (by decide), hs 2 3 (by decide)]
    split_ifs with h
    · simp [he, h]
    · push Not at h
      obtain ⟨k, l, h⟩ := h
      have h3 := (he k l).trans (ite_eq_left h)
      have h4 := (he l k).trans (ite_eq_left h.symm)
      have h5 : k ≠ l := fun h5 ↦ by simp [h5] at h
      fin_cases k <;> fin_cases l <;> simp_all

open scoped Classical in
/-- **The sum over three labels as a mean.** -/
theorem sum4_free3_eq : (ofGraph μ nonneg sum_one G row_ne).sum4 (fun p ↦ p.free3 * p.s03) =
    6 * ∑ x : I → V, (∏ i, μ i (x i)) *
      #{T ∈ powersetCard 3 univ | ∀ i ∈ T, ∀ j ∈ T, ¬ G.Adj (i, x i) (j, x j)} := by
  set S := ofGraph μ nonneg sum_one G row_ne with hS
  have h1 : S.sum4 (fun p ↦ p.free3 * p.s03) = ∑ y : Fin 3 → I × V, (∏ k, μ (y k).1 (y k).2) *
      (Pattern.free3 (S.pattern (y 0) (y 1) (y 2) (y 2)) : ℝ) := by
    let e : (I × V) × (I × V) × (I × V) ≃ (Fin 3 → I × V) :=
      { toFun := fun p ↦ ![p.1, p.2.1, p.2.2]
        invFun := fun y ↦ (y 0, y 1, y 2)
        left_inv := fun p ↦ rfl
        right_inv := fun y ↦ by ext k <;> fin_cases k <;> rfl }
    rw [← e.sum_comp]
    simp only [Fintype.sum_prod_type (α₁ := I × V), System.sum4]
    refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ sum_congr rfl fun c _ ↦ ?_
    have h2 (d : I × V) : S.w a * S.w b * S.w c * S.w d *
        (((S.pattern a b c d).free3 * (S.pattern a b c d).s03 : ℤ) : ℝ) =
        S.w a * S.w b * S.w c * ((S.pattern a b c c).free3 : ℝ) * (S.w d * S.same a d) := by
      simp only [Pattern.free3, System.pattern, System.same]
      push_cast
      ring
    rw [sum_congr rfl fun d _ ↦ h2 d, ← mul_sum, show ∑ d, S.w d * S.same a d = 1 from
      S.int_same a, mul_one, Fin.prod_univ_three]
    rfl
  rw [h1, sum_tuples sum_one G _ ?_ ?_]
  · simp [Nat.factorial]
  · intro f z hf
    simp only [Injective, not_forall] at hf
    obtain ⟨k, l, h, hkl⟩ := hf
    have hs (a b : Fin 3) (h : f a = f b) :
        S.s (f a, z a) (f b, z b) = 1 ∧ S.e (f a, z a) (f b, z b) = 0 := by
      have : S.s (f a, z a) (f b, z b) = 1 := by simp [hS, ofGraph_same, h]
      exact ⟨this, S.e_eq_zero this⟩
    obtain ⟨h3, h4⟩ := hs k l h
    obtain ⟨h5, h6⟩ := hs l k h.symm
    simp only [Pattern.free3, System.pattern]
    fin_cases k <;> fin_cases l <;> simp_all
  · intro f z
    have hs (a b : Fin 3) (h : a ≠ b) : S.s (f a, z a) (f b, z b) = 0 := by
      simp [hS, ofGraph_same, h]
    have he (a b : Fin 3) : S.e (f a, z a) (f b, z b) =
        if G.Adj (f a, z a) (f b, z b) then 1 else 0 := rfl
    simp only [Pattern.free3, System.pattern, hs 0 1 (by decide), hs 0 2 (by decide),
      hs 1 2 (by decide)]
    split_ifs with h
    · simp [he, h]
    · push Not at h
      obtain ⟨k, l, h⟩ := h
      have h3 := (he k l).trans (ite_eq_left h)
      have h4 := (he l k).trans (ite_eq_left h.symm)
      have h5 : k ≠ l := fun h5 ↦ by simp [h5] at h
      fin_cases k <;> fin_cases l <;> simp_all

end FreeSets
