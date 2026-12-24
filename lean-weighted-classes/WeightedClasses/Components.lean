module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import WeightedClasses.Reduce

/-!
# Conflict components as columns

A system has rows, labels with probabilities `p`, and a graph of conflicts between labels of
different rows. The conflicts of a label have probability at most `1 / 2`, and two neighbours of a
label are adjacent if they are in different rows. A component is narrow if it meets at most two rows;
all others are complete multipartite and have probability at most `3 / 4`. If no narrow component has
probability more than `1`, the components can serve as the columns of a matrix.
-/

@[expose] public noncomputable section
open Finset Real
open scoped Classical
namespace WeightedClasses

variable {ι V : Type*} [Fintype ι] [Fintype V]

/-- A system of rows of labels with conflicts. -/
structure Sys (row : V → ι) (G : SimpleGraph V) (p : V → ℝ) : Prop where
  nonneg : ∀ v, 0 ≤ p v
  sum : ∀ i, ∑ v, (if row v = i then p v else 0) = 1
  cross : ∀ u v, G.Adj u v → row u ≠ row v
  closed : ∀ v a b, G.Adj v a → G.Adj v b → row a ≠ row b → G.Adj a b
  load : ∀ v, ∑ u, (if G.Adj v u then p u else 0) ≤ 1 / 2

/-- The choices of one label in every row without conflicts. -/
def choices (row : V → ι) (G : SimpleGraph V) : Finset (ι → V) :=
  {f | (∀ i, row (f i) = i) ∧ ∀ i j, ¬G.Adj (f i) (f j)}

theorem mem_choices {row : V → ι} {G : SimpleGraph V} {f : ι → V} :
    f ∈ choices row G ↔ (∀ i, row (f i) = i) ∧ ∀ i j, ¬G.Adj (f i) (f j) := by
  simp [choices]

/-- The bound for a system, for all weights. -/
def SysBound (row : V → ι) (G : SimpleGraph V) (p : V → ℝ) : Prop :=
  ∀ w : V → ℝ, (∀ v, 0 < w v) →
    2 * ∏ v, (w v / p v) ^ p v ≤ 2 ^ Fintype.card ι * ∑ f ∈ choices row G, ∏ i, w (f i)

/-- The component of `v` meets at most two rows. -/
def Narrow (row : V → ι) (G : SimpleGraph V) (c : G.ConnectedComponent) : Prop :=
  ∃ a b, ∀ v, G.connectedComponentMk v = c → row v = a ∨ row v = b

/-- The probability of a component. -/
def compMass (G : SimpleGraph V) (p : V → ℝ) (c : G.ConnectedComponent) : ℝ :=
  ∑ v, if G.connectedComponentMk v = c then p v else 0

variable {row : V → ι} {G : SimpleGraph V} {p : V → ℝ}

omit [Fintype ι] [Fintype V] in
theorem comp_eq_of_adj {u v : V} (h : G.Adj u v) :
    G.connectedComponentMk u = G.connectedComponentMk v :=
  SimpleGraph.ConnectedComponent.eq.mpr h.reachable

section Shape

variable (hS : Sys row G p)

/-- `v` has neighbours in two different rows. -/
def Rich (row : V → ι) (G : SimpleGraph V) (v : V) : Prop :=
  ∃ a b, G.Adj v a ∧ G.Adj v b ∧ row a ≠ row b

include hS

omit [Fintype ι] in
theorem rich_step {v w : V} (hv : Rich row G v) (h : G.Adj v w) : Rich row G w := by
  obtain ⟨a, b, ha, hb, hab⟩ := hv
  by_cases h1 : row a = row w
  · have h2 : row w ≠ row b := fun h2 => hab (h1.trans h2)
    exact ⟨v, b, h.symm, hS.closed v w b h hb h2, hS.cross v b hb⟩
  · exact ⟨v, a, h.symm, hS.closed v w a h ha fun h2 => h1 h2.symm, hS.cross v a ha⟩

omit [Fintype ι] in
theorem rich_of_not_narrow {v : V} (hn : ¬Narrow row G (G.connectedComponentMk v)) :
    Rich row G v := by
  by_contra hv
  apply hn
  have same : ∀ {u}, ¬Rich row G u → ∀ a b, G.Adj u a → G.Adj u b → row a = row b :=
    fun hu a b ha hb => by
      by_contra h
      exact hu ⟨a, b, ha, hb, h⟩
  obtain ⟨b, hb⟩ : ∃ b, ∀ n, G.Adj v n → row n = b := by
    by_cases h : ∃ w, G.Adj v w
    · obtain ⟨w, hw⟩ := h
      exact ⟨row w, fun n hn => same hv n w hn hw⟩
    · push Not at h
      exact ⟨row v, fun n hn => absurd hn (h n)⟩
  refine ⟨row v, b, fun u hu => ?_⟩
  have hr : Relation.ReflTransGen G.Adj v u :=
    (SimpleGraph.reachable_iff_reflTransGen v u).mp (SimpleGraph.ConnectedComponent.eq.mp hu.symm)
  have key : ¬Rich row G u ∧ (row u = row v ∨ row u = b) ∧
      ∀ n, G.Adj u n → row n = row v ∨ row n = b := by
    clear hu
    induction hr with
    | refl => exact ⟨hv, Or.inl rfl, fun n hn => Or.inr (hb n hn)⟩
    | tail _ h ih =>
      rename_i x y _
      have hy : ¬Rich row G y := fun hy => ih.1 (rich_step hS hy h.symm)
      exact ⟨hy, ih.2.2 y h, fun n hn => same hy x n h.symm hn ▸ ih.2.1⟩
  exact key.2.1

omit [Fintype ι] in
/-- A component that meets three rows is complete multipartite. -/
theorem adj_of_not_narrow {u v : V} (hn : ¬Narrow row G (G.connectedComponentMk u))
    (huv : G.connectedComponentMk u = G.connectedComponentMk v) (hrow : row u ≠ row v) :
    G.Adj u v := by
  have hr : Relation.ReflTransGen G.Adj u v :=
    (SimpleGraph.reachable_iff_reflTransGen u v).mp (SimpleGraph.ConnectedComponent.eq.mp huv)
  have key : Rich row G v ∧ ((row u ≠ row v ∧ G.Adj u v) ∨
      (row u = row v ∧ ∃ t, G.Adj u t ∧ G.Adj v t)) := by
    clear hrow huv
    induction hr with
    | refl =>
      have h := rich_of_not_narrow hS hn
      obtain ⟨a, _, ha, _⟩ := h
      exact ⟨rich_of_not_narrow hS hn, Or.inr ⟨rfl, a, ha, ha⟩⟩
    | tail _ h ih =>
      rename_i x y _
      refine ⟨rich_step hS ih.1 h, ?_⟩
      rcases ih.2 with ⟨_, h2⟩ | ⟨h1, t, ht, ht'⟩
      · by_cases h3 : row u = row y
        · exact Or.inr ⟨h3, x, h2, h.symm⟩
        · exact Or.inl ⟨h3, hS.closed x u y h2.symm h h3⟩
      · have h3 : row u ≠ row y := h1 ▸ hS.cross x y h
        refine Or.inl ⟨h3, ?_⟩
        by_cases h4 : row t = row y
        · obtain ⟨n, hn, h5⟩ : ∃ n, G.Adj x n ∧ row n ≠ row t := by
            obtain ⟨a, b, ha, hb, hab⟩ := ih.1
            by_cases h6 : row a = row t
            · exact ⟨b, hb, fun h7 => hab (h6.trans h7.symm)⟩
            · exact ⟨a, ha, h6⟩
          have h6 : G.Adj t n := hS.closed x t n ht' hn h5.symm
          have h7 : G.Adj u n :=
            hS.closed t u n ht.symm h6 (h1 ▸ hS.cross x n hn)
          have h8 : G.Adj n y := hS.closed x n y hn h (h4 ▸ h5)
          exact hS.closed n u y h7.symm h8 h3
        · have h5 : G.Adj t y := hS.closed x t y ht' h h4
          exact hS.closed t u y ht.symm h5 h3
  rcases key.2 with h | h
  · exact h.2
  · exact absurd h.1 hrow

omit [Fintype ι] in
theorem compMass_le {c : G.ConnectedComponent} (hn : ¬Narrow row G c) :
    compMass G p c ≤ 3 / 4 := by
  have hn' := hn
  unfold Narrow at hn'
  push Not at hn'
  obtain ⟨v₀, rfl⟩ := c.exists_rep
  change ¬Narrow row G (G.connectedComponentMk v₀) at hn
  change compMass G p (G.connectedComponentMk v₀) ≤ 3 / 4
  obtain ⟨v₁, h1, h1', _⟩ := hn' (row v₀) (row v₀)
  obtain ⟨v₂, h2, h2', h2''⟩ := hn' (row v₀) (row v₁)
  replace h1 : G.connectedComponentMk v₁ = G.connectedComponentMk v₀ := h1
  replace h2 : G.connectedComponentMk v₂ = G.connectedComponentMk v₀ := h2
  have adj : ∀ v, G.connectedComponentMk v = G.connectedComponentMk v₀ → ∀ u,
      G.connectedComponentMk u = G.connectedComponentMk v₀ → row u ≠ row v → G.Adj v u :=
    fun v hv u hu h => adj_of_not_narrow hS (hv ▸ hn) (hv.trans hu.symm) h.symm
  have key : 2 * compMass G p (G.connectedComponentMk v₀) ≤
      ∑ u, (if G.Adj v₀ u then p u else 0) + ∑ u, (if G.Adj v₁ u then p u else 0) +
        ∑ u, (if G.Adj v₂ u then p u else 0) := by
    rw [compMass, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun u _ => ?_
    have p0 := hS.nonneg u
    have nn : ∀ v, 0 ≤ if G.Adj v u then p u else 0 := fun v => by
      split_ifs <;> [exact p0; exact le_rfl]
    have n0 := nn v₀
    have n1 := nn v₁
    have n2 := nn v₂
    by_cases hu : G.connectedComponentMk u = G.connectedComponentMk v₀
    · rw [ite_eq_left hu]
      have e : ∀ v, G.connectedComponentMk v = G.connectedComponentMk v₀ → row u ≠ row v →
          (if G.Adj v u then p u else 0) = p u := fun v hv h => ite_eq_left (adj v hv u hu h)
      by_cases r0 : row u = row v₀
      · rw [e v₁ h1 fun h => h1' (h ▸ r0), e v₂ h2 fun h => h2' (h ▸ r0)]
        linarith
      · by_cases r1 : row u = row v₁
        · rw [e v₀ rfl r0, e v₂ h2 fun h => h2'' (h ▸ r1)]
          linarith
        · rw [e v₀ rfl r0, e v₁ h1 r1]
          linarith
    · rw [ite_eq_right hu]
      linarith
  have := hS.load v₀
  have := hS.load v₁
  have := hS.load v₂
  linarith

end Shape

/-- The inequality of the means for many entries. -/
theorem merge_entries {κ : Type*} (s : Finset κ) {w p : κ → ℝ} (hw : ∀ v, 0 < w v)
    (hp : ∀ v, 0 ≤ p v) :
    ∏ v ∈ s, (w v / p v) ^ p v ≤ ((∑ v ∈ s, w v) / ∑ v ∈ s, p v) ^ ∑ v ∈ s, p v := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha, sum_insert ha]
    refine (mul_le_mul_of_nonneg_left ih (rpow_nonneg (div_nonneg (hw a).le (hp a)) _)).trans
      (merge_entry (hw a).le (sum_nonneg fun v _ => (hw v).le) (hp a)
        (sum_nonneg fun v _ => hp v) (fun _ => (hw a).ne') fun h => ?_)
    obtain ⟨v, hv, _⟩ := exists_ne_zero_of_sum_ne_zero h
    exact (sum_pos (fun v _ => hw v) ⟨v, hv⟩).ne'

/-- The labels of row `i` in component `c`. -/
def cell (row : V → ι) (G : SimpleGraph V) (i : ι) (c : G.ConnectedComponent) : Finset V :=
  {v | (row v, G.connectedComponentMk v) = (i, c)}

/-- **Systems without heavy narrow components.** -/
theorem sysBound_terminal [Nonempty ι] (hS : Sys row G p)
    (light : ∀ c, Narrow row G c → compMass G p c ≤ 1) : SysBound row G p := by
  intro w hw
  let P : ι → G.ConnectedComponent → ℝ := fun i c => ∑ v ∈ cell row G i c, p v
  let Q : ι → G.ConnectedComponent → ℝ := fun i c => ∑ v ∈ cell row G i c, w v
  have P0 : ∀ i c, 0 ≤ P i c := fun i c => sum_nonneg fun v _ => hS.nonneg v
  have col : ∀ c, ∑ i, P i c = compMass G p c := by
    intro c
    simp only [P, cell, sum_filter, compMass]
    rw [sum_comm]
    refine sum_congr rfl fun v _ => ?_
    by_cases h : G.connectedComponentMk v = c <;> simp [h]
  have valid : Valid P := by
    refine ⟨P0, fun i => ?_, fun c => ?_⟩
    · rw [← hS.sum i]
      simp only [P, cell, sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun v _ => ?_
      by_cases h : row v = i <;> simp [h]
    · rw [col, cap]
      by_cases hn : Narrow row G c
      · have h2 : arity P c ≤ 2 := by
          obtain ⟨a, b, hab⟩ := hn
          refine (card_le_card (t := {a, b}) fun i hi => ?_).trans (card_le_two)
          obtain ⟨v, hv, _⟩ := exists_ne_zero_of_sum_ne_zero (mem_filter.mp hi).2
          have hv := Prod.mk.inj (mem_filter.mp hv).2
          rw [mem_insert, mem_singleton, ← hv.1]
          exact hab v hv.2
        rw [ite_eq_left h2]
        exact light c hn
      · have h := compMass_le hS hn
        split_ifs <;> linarith
  have adm : Adm P Q := by
    refine ⟨fun i c => sum_nonneg fun v _ => (hw v).le, fun i c h => ?_⟩
    obtain ⟨v, hv, _⟩ := exists_ne_zero_of_sum_ne_zero h
    exact (sum_pos (fun v _ => hw v) ⟨v, hv⟩).ne'
  have h1 := bound valid Q adm
  have h2 : ∏ v, (w v / p v) ^ p v ≤ geo Q P := by
    rw [← prod_fiberwise univ (fun v => (row v, G.connectedComponentMk v)), Fintype.prod_prod_type,
      geo]
    refine prod_le_prod₀ (fun i _ => prod_nonneg fun c _ => prod_nonneg fun v _ =>
      rpow_nonneg (div_nonneg (hw v).le (hS.nonneg v)) _) fun i _ =>
      prod_le_prod₀ (fun c _ => prod_nonneg fun v _ =>
        rpow_nonneg (div_nonneg (hw v).le (hS.nonneg v)) _) fun c _ => ?_
    exact merge_entries (cell row G i c) hw hS.nonneg
  have h3 : total Q ≤ ∑ f ∈ choices row G, ∏ i, w (f i) := by
    simp only [total, Q]
    rw [sum_congr rfl fun f _ => prod_univ_sum (fun i => cell row G i (f i)) fun _ v => w v,
      ← sum_biUnion]
    · refine sum_le_sum_of_subset_of_nonneg (fun g hg => ?_) fun g _ _ =>
        prod_nonneg fun i _ => (hw _).le
      obtain ⟨f, hf, hg⟩ := mem_biUnion.mp hg
      have hf := (mem_filter.mp hf).2
      have hg : ∀ i, row (g i) = i ∧ G.connectedComponentMk (g i) = f i := fun i =>
        Prod.mk.inj (mem_filter.mp (Fintype.mem_piFinset.mp hg i)).2
      refine mem_filter.mpr ⟨mem_univ g, fun i => (hg i).1, fun i j h => ?_⟩
      have h5 : i = j := hf ((hg i).2.symm.trans ((comp_eq_of_adj h).trans (hg j).2))
      exact G.irrefl (h5 ▸ h)
    · intro f _ f' _ hff
      refine disjoint_left.mpr fun g hg hg' => hff (funext fun i => ?_)
      have a := (Prod.mk.inj (mem_filter.mp (Fintype.mem_piFinset.mp hg i)).2).2
      have b := (Prod.mk.inj (mem_filter.mp (Fintype.mem_piFinset.mp hg' i)).2).2
      exact a.symm.trans b
  calc _ ≤ 2 * geo Q P := mul_le_mul_of_nonneg_left h2 zero_le_two
    _ ≤ _ := h1
    _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)

end WeightedClasses
