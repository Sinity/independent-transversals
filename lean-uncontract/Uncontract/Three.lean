module

public import Uncontract.Link
public import Uncontract.Copies

/-! # Theorem 3: at all `d` the reductions remove nothing -/

@[expose] public section

open Finset Filter Topology
open scoped Classical

set_option linter.unusedSectionVars false

namespace Uncontract

variable {ι V : Type} [Fintype ι] [Fintype V] {row : V → ι} {d : ℕ} {G : SimpleGraph V}

theorem conflicts_eq (row : V → ι) (G : SimpleGraph V) (i j : ι) : conflicts row G i j =
    #{p : V × V | row p.1 = i ∧ row p.2 = j ∧ G.Adj p.1 p.2} := by
  rw [conflicts, ← Set.ncard_coe_finset]; congr 1; ext; simp

theorem card_nbrs (G : SimpleGraph V) (x : V) : {y | G.Adj x y}.ncard = #{y | G.Adj x y} := by
  rw [← Set.ncard_coe_finset]; congr 1; ext; simp

/-- A connected row graph has a conflict across every cut. -/
theorem exists_crossing (h : (rowGraph row G).Connected) {S : Set ι} (hS : IsCut S) :
    ∃ x y, G.Adj x y ∧ row x ∈ S ∧ row y ∉ S := by
  obtain ⟨⟨a, ha⟩, b, hb⟩ := hS
  obtain ⟨p⟩ := h.preconnected a b
  obtain ⟨e, -, h1, h2⟩ := p.exists_boundary_dart S ha hb
  have := (SimpleGraph.fromRel_adj _ _ _).1 e.adj
  obtain ⟨-, ⟨x, y, hx, hy, hxy⟩ | ⟨x, y, hx, hy, hxy⟩⟩ := this
  · exact ⟨x, y, hxy, hx ▸ h1, hy ▸ h2⟩
  · exact ⟨y, x, hxy.symm, hy ▸ h1, hx ▸ h2⟩

/-- The number of copies of the conflicts `xy` with `P x y` that remain without the part `D`. -/
theorem card_bundle {t s : ℕ} {D : Fin t → Fin t → Prop} (hD : ∀ i, #{l | D i l} = s)
    (P : V → V → Prop) :
    #{p : (V × Fin t) × (V × Fin t) | P p.1.1 p.2.1 ∧ ¬ D p.1.2 p.2.2} =
      #{p : V × V | P p.1 p.2} * (t * (t - s)) := by
  have h1 : t * (t - s) = #{p : Fin t × Fin t | ¬ D p.1 p.2} := by
    rw [card_filter, Fintype.sum_prod_type]
    simp_rw [← card_filter, card_not hD]
    simp
  rw [h1, ← card_product]
  refine card_equiv (Equiv.prodProdProdComm V (Fin t) V (Fin t)) fun p => ?_
  simp

/-- `θ (t d) ≤ t² / 2` for large `t`. -/
theorem eventually_theta {θ : ℕ → ℝ} (hθ : Tendsto (fun d : ℕ => θ d / (d : ℝ) ^ 2) atTop (𝓝 0))
    {d : ℕ} (hd : 0 < d) (c : ℝ) (hc : 0 < c) : ∀ᶠ t : ℕ in atTop, θ (t * d) ≤ c * (t : ℝ) ^ 2 := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 : Tendsto (fun t : ℕ => t * d) atTop atTop :=
    tendsto_id.atTop_mul_const' hd
  have h2 := (hθ.comp h1).eventually (gt_mem_nhds (show 0 < c / (d : ℝ) ^ 2 by positivity))
  filter_upwards [h2, eventually_gt_atTop 0] with t ht ht0
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht0
  simp only [Function.comp_apply, Nat.cast_mul] at ht
  rw [div_lt_div_iff₀ (by positivity) (by positivity)] at ht
  have h3 : θ (t * d) * (d : ℝ) ^ 2 < c * (t : ℝ) ^ 2 * (d : ℝ) ^ 2 := by
    calc _ < c * (↑t * ↑d) ^ 2 := ht
      _ = _ := by ring
  exact (lt_of_mul_lt_mul_right h3 (by positivity)).le

/-- All conflicts of `x` are in one row. -/
def Single (row : V → ι) (G : SimpleGraph V) (x : V) : Prop :=
  (∃ y, G.Adj x y) ∧ ∀ y z, G.Adj x y → G.Adj x z → row y = row z

/-- A partner in a third row for every label with conflicts in one row only. -/
theorem exists_partner (hn : 3 ≤ Fintype.card ι)
    (hcon : (rowGraph row G).Connected) : ∃ z : V → V, ∀ x, Single row G x →
      (∃ v, G.Adj (z x) v) ∧ row (z x) ≠ row x ∧ ∀ y, G.Adj x y → row (z x) ≠ row y := by
  have : ∀ x, ∃ z, Single row G x →
      (∃ v, G.Adj z v) ∧ row z ≠ row x ∧ ∀ y, G.Adj x y → row z ≠ row y := by
    intro x
    by_cases hx : Single row G x
    · obtain ⟨⟨y, hy⟩, h⟩ := hx
      obtain ⟨c, hc⟩ : ∃ c, c ∉ ({row x, row y} : Finset ι) := by
        by_contra hc; push Not at hc
        have := card_le_card (fun c _ => hc c : univ ⊆ ({row x, row y} : Finset ι))
        rw [card_univ] at this
        have := card_le_two (a := row x) (b := row y)
        omega
      simp only [mem_insert, mem_singleton, not_or] at hc
      obtain ⟨z, v, hzv, hz, -⟩ := exists_crossing hcon (S := {c})
        ⟨Set.singleton_nonempty c, row x, fun h => hc.1 h.symm⟩
      have hz : row z = c := hz
      exact ⟨z, fun _ => ⟨⟨v, hzv⟩, hz ▸ hc.1, fun y' hy' => by rw [hz, h y' y hy' hy]; exact hc.2⟩⟩
    · exact ⟨x, fun h => absurd h hx⟩
  choose z hz using this
  exact ⟨z, hz⟩

/-- The pairs joined by a perfect matching of their copies. -/
def Matched (row : V → ι) (G : SimpleGraph V) (z : V → V) (x y : V) : Prop :=
  (Single row G x ∧ y = z x) ∨ (Single row G y ∧ x = z y)

/-- The system of Theorem 3. -/
def thinned (row : V → ι) (G : SimpleGraph V) (z : V → V)
    (hz : ∀ x, Single row G x → row (z x) ≠ row x) {t : ℕ} (D : Fin t → Fin t → Prop)
    (hD : ∀ i l, D i l → D l i) : SimpleGraph (V × Fin t) where
  Adj x y := (G.Adj x.1 y.1 ∧ ¬ D x.2 y.2) ∨ (Matched row G z x.1 y.1 ∧ x.2 = y.2)
  symm := ⟨fun x y h => h.imp (fun h => ⟨h.1.symm, fun h' => h.2 (hD _ _ h')⟩)
    fun h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun x h => by
    rcases h with h | ⟨h | h, -⟩
    · exact G.irrefl h.1
    · exact hz _ h.1 (congrArg row h.2.symm)
    · exact hz _ h.1 (congrArg row h.2.symm)⟩

section
variable (hG : IsSystem row d G) {z : V → V}
  (hz : ∀ x, Single row G x →
      (∃ v, G.Adj (z x) v) ∧ row (z x) ≠ row x ∧ ∀ y, G.Adj x y → row (z x) ≠ row y)
  {t s : ℕ} {D : Fin t → Fin t → Prop} (hD : ∀ i l, D i l → D l i) (hDs : ∀ i, #{l | D i l} = s)
  (hs : s < t)

include hz in
theorem matched_conflict {x y : V} (h : Matched row G z x y) : ∃ v, G.Adj x v := by
  rcases h with h | ⟨h, rfl⟩
  · exact h.1.1
  · exact (hz _ h).1

theorem size_copies (hG : IsSystem row d G) (t : ℕ) (i : ι) :
    {x : V × Fin t | row x.1 = i}.ncard = 2 * (t * d) := by
  have h : {x : V × Fin t | row x.1 = i} =
      (({x | row x = i} : Finset V) ×ˢ (univ : Finset (Fin t)) : Finset (V × Fin t)) := by
    ext x; simp
  have h' : #{x | row x = i} = 2 * d := by
    rw [← hG.size i, ← Set.ncard_coe_finset]; congr 1; ext; simp
  rw [h, Set.ncard_coe_finset, card_product, h', card_univ, Fintype.card_fin]; ring

include hG hDs hs in
theorem thinned_isSystem (hV : Fintype.card V ≤ s) :
    IsSystem (fun x : V × Fin t => row x.1) (t * d)
      (thinned row G z (fun x hx => (hz x hx).2.1) D hD) where
  size := size_copies hG t
  rows x y h := by
    rcases h with h | ⟨h | h, -⟩
    · exact hG.rows _ _ h.1
    · rw [h.2]; exact (hz _ h.1).2.1.symm
    · rw [h.2]; exact (hz _ h.1).2.1
  degree x := by
    obtain ⟨x, i⟩ := x
    set H := thinned row G z (fun x hx => (hz x hx).2.1) D hD
    by_cases hx : ∃ v, G.Adj x v
    · have h1 : {y | H.Adj (x, i) y} ⊆
          ((({y | G.Adj x y} : Finset V) ×ˢ ({l | ¬ D i l} : Finset (Fin t)) ∪
            (univ : Finset V) ×ˢ {i} : Finset (V × Fin t)) : Set (V × Fin t)) := by
        rintro ⟨y, l⟩ h
        simp only [coe_union, Set.mem_union, mem_coe, mem_product, mem_filter, mem_univ, true_and,
          mem_singleton]
        exact h.imp id fun h => h.2.symm
      refine (Set.ncard_le_ncard h1 (Set.toFinite _)).trans ?_
      rw [Set.ncard_coe_finset]
      refine (card_union_le _ _).trans ?_
      rw [card_product, card_product, card_not hDs, card_singleton, mul_one, card_univ, ← card_nbrs]
      have h2 := hG.degree x
      have h3 : 0 < {y | G.Adj x y}.ncard := (Set.ncard_pos (Set.toFinite _)).2 hx
      set δ := {y | G.Adj x y}.ncard
      obtain ⟨r, rfl⟩ : ∃ r, t = s + r := ⟨t - s, by omega⟩
      rw [Nat.add_sub_cancel_left]
      nlinarith [Nat.mul_le_mul_right r h2, Nat.mul_le_mul_right s (h3.trans_le h2)]
    · have h1 : {y | H.Adj (x, i) y} = ∅ := by
        ext ⟨y, l⟩
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro (h | h)
        · exact hx ⟨_, h.1⟩
        · exact hx (matched_conflict hz h.1)
      rw [h1, Set.ncard_empty]; exact Nat.zero_le _

include hDs hs in
theorem exists_not (i : Fin t) : ∃ l, ¬ D i l := by
  have h : 0 < #{l | ¬ D i l} := by rw [card_not hDs]; omega
  obtain ⟨l, hl⟩ := card_pos.1 h
  exact ⟨l, (mem_filter.1 hl).2⟩

include hDs hs in
theorem thinned_twoRows : TwoRows (fun x : V × Fin t => row x.1)
    (thinned row G z (fun x hx => (hz x hx).2.1) D hD) := by
  rintro ⟨x, i⟩ ⟨y, l⟩ h
  obtain ⟨l', hl'⟩ := exists_not hDs hs i
  have hx : ∃ v, G.Adj x v := by
    rcases h with h | h
    · exact ⟨_, h.1⟩
    · exact matched_conflict hz h.1
  -- two conflicts of `(x, i)` in different rows
  have h2 : ∃ a b : V × Fin t, (thinned row G z (fun x hx => (hz x hx).2.1) D hD).Adj (x, i) a ∧
      (thinned row G z (fun x hx => (hz x hx).2.1) D hD).Adj (x, i) b ∧ row a.1 ≠ row b.1 := by
    by_cases hs : Single row G x
    · obtain ⟨v, hv⟩ := hx
      exact ⟨(z x, i), (v, l'), Or.inr ⟨Or.inl ⟨hs, rfl⟩, rfl⟩, Or.inl ⟨hv, hl'⟩, (hz x hs).2.2 v hv⟩
    · have : ∃ a b, G.Adj x a ∧ G.Adj x b ∧ row a ≠ row b := by
        by_contra h'; push Not at h'
        exact hs ⟨hx, fun a b ha hb => h' a b ha hb⟩
      obtain ⟨a, b, ha, hb, hab⟩ := this
      exact ⟨(a, l'), (b, l'), Or.inl ⟨ha, hl'⟩, Or.inl ⟨hb, hl'⟩, hab⟩
  obtain ⟨a, b, ha, hb, hab⟩ := h2
  by_cases h' : row a.1 = row y
  · exact ⟨b, hb, fun h => hab (h'.trans h.symm)⟩
  · exact ⟨a, ha, h'⟩

include hDs in
theorem thinned_crossing {x y : V} (hxy : G.Adj x y) (S : Set ι) (hx : row x ∈ S) (hy : row y ∉ S) :
    t * (t - s) ≤ crossing (fun x : V × Fin t => row x.1)
      (thinned row G z (fun x hx => (hz x hx).2.1) D hD) S := by
  have h1 : t * (t - s) = #{p : Fin t × Fin t | ¬ D p.1 p.2} := by
    rw [card_filter, Fintype.sum_prod_type]
    simp_rw [← card_filter, card_not hDs]
    simp
  rw [h1, ← Set.ncard_coe_finset, crossing]
  refine Set.ncard_le_ncard_of_injOn (fun p => ((x, p.1), (y, p.2))) ?_ ?_ (Set.toFinite _)
  · intro p hp
    exact ⟨hx, hy, Or.inl ⟨hxy, (mem_filter.1 (mem_coe.1 hp)).2⟩⟩
  · intro p _ q _ h
    simp only [Prod.mk.injEq, true_and] at h
    exact Prod.ext h.1 h.2

include hDs in
theorem thinned_conflicts (i j : ι) :
    conflicts row G i j * (t * (t - s)) ≤ conflicts (fun x : V × Fin t => row x.1)
      (thinned row G z (fun x hx => (hz x hx).2.1) D hD) i j ∧
    conflicts (fun x : V × Fin t => row x.1)
      (thinned row G z (fun x hx => (hz x hx).2.1) D hD) i j ≤
      conflicts row G i j * (t * (t - s)) + Fintype.card V ^ 2 * t := by
  rw [conflicts_eq, conflicts_eq]
  have hb : #{p : (V × Fin t) × (V × Fin t) | (row p.1.1 = i ∧ row p.2.1 = j ∧
      G.Adj p.1.1 p.2.1) ∧ ¬ D p.1.2 p.2.2} =
      #{p : V × V | row p.1 = i ∧ row p.2 = j ∧ G.Adj p.1 p.2} * (t * (t - s)) := by
    convert card_bundle hDs fun x y => row x = i ∧ row y = j ∧ G.Adj x y
  rw [← hb]
  constructor
  · refine card_le_card fun p hp => ?_
    simp only [mem_filter, mem_univ, true_and] at hp ⊢
    exact ⟨hp.1.1, hp.1.2.1, Or.inl ⟨hp.1.2.2, hp.2⟩⟩
  · have hc : Fintype.card V ^ 2 * t = #((univ : Finset ((V × V) × Fin t)).map
        ⟨fun q => ((q.1.1, q.2), (q.1.2, q.2)), fun a b h => by
          simp only [Prod.mk.injEq] at h
          exact Prod.ext (Prod.ext h.1.1 h.2.1) h.1.2⟩) := by
      rw [card_map, card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, sq]
    rw [hc]
    refine (card_le_card fun p hp => ?_).trans (card_union_le _ _)
    simp only [mem_filter, mem_univ, true_and, mem_union, Finset.mem_map] at hp ⊢
    obtain ⟨h1, h2, h | h⟩ := hp
    · exact Or.inl ⟨⟨h1, h2, h.1⟩, h.2⟩
    · exact Or.inr ⟨((p.1.1, p.2.1), p.1.2), Prod.ext rfl (Prod.ext rfl h.2)⟩

end

/-- (a) excludes complete links. -/
theorem not_completeLink (hd : 0 < d) (hG : IsSystem row d G) (h : TwoRows row G) :
    ¬ ∃ A B X Y, IsCompleteLink row d G A B X Y := by
  rintro ⟨A, B, X, Y, l⟩
  obtain ⟨x, hx⟩ := card_pos.1 (l.left.2 ▸ hd : 0 < #X)
  obtain ⟨y, hy⟩ := card_pos.1 (l.right.2 ▸ hd : 0 < #Y)
  obtain ⟨z, hz, hne⟩ := h x y (l.complete x hx y hy)
  exact hne ((l.right.1 z (l.only_right hG hx hz)).trans (l.right.1 y hy).symm)

/-- **Theorem 3.** -/
theorem theoremThree : TheoremThree := by
  intro θ δ hθ hδ ι V _ _ row d G w hG hn hcon hw
  obtain ⟨z, hz⟩ := exists_partner hn hcon
  -- there is a conflict, so `d > 0`
  have hcross : ∀ S, IsCut S → ∃ x y, G.Adj x y ∧ row x ∈ S ∧ row y ∉ S := fun S hS =>
    exists_crossing hcon hS
  have hd : 0 < d := by
    have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
    obtain ⟨a, b, hab⟩ := exists_pair_ne ι
    obtain ⟨x, y, hxy, -, -⟩ := hcross {a} ⟨Set.singleton_nonempty a, b, fun h => hab h.symm⟩
    exact ((Set.ncard_pos (Set.toFinite _)).2 ⟨y, hxy⟩).trans_le (hG.degree x)
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  set v := Fintype.card V with hv
  set s := v + 1
  set A := allChoices row w
  have hA : 0 ≤ A := allChoices_nonneg row fun x => (hw x).le
  have ev : ∀ᶠ t : ℕ in atTop, 2 * s ≤ t ∧ θ (t * d) ≤ 1 / 2 * (t : ℝ) ^ 2 ∧
      (v : ℝ) ^ 2 * s / δ ≤ t ∧ s * A / δ ≤ t :=
    (eventually_ge_atTop _).and ((eventually_theta hθ hd _ (by norm_num)).and
      ((tendsto_natCast_atTop_atTop.eventually_ge_atTop _).and
        (tendsto_natCast_atTop_atTop.eventually_ge_atTop _)))
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.1 ev
  refine ⟨t₀, fun t ht => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := ht₀ t ht
  have hs : s < t := by omega
  have ht0 : 0 < t := by omega
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht0
  have hs1 : (1 : ℝ) ≤ s := by simp only [s]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) v]
  have hst : (2 : ℝ) * s ≤ t := by exact_mod_cast h1
  have hts : ((t - s : ℕ) : ℝ) = t - s := by rw [Nat.cast_sub hs.le]
  obtain ⟨D, hD, hDs⟩ := exists_regular s t ht0 hs.le
  refine ⟨thinned row G z (fun x hx => (hz x hx).2.1) D hD, ?_⟩
  have hsys := thinned_isSystem hG hz hD hDs hs (by omega)
  have htwo := thinned_twoRows hz hD hDs hs
  refine ⟨hsys, htwo, not_completeLink (by positivity) hsys htwo, ?_, ?_, ?_⟩
  · intro S hS
    obtain ⟨x, y, hxy, hx, hy⟩ := hcross S hS
    have h5 : ((t * (t - s) : ℕ) : ℝ) ≤ _ := Nat.cast_le.2 (thinned_crossing hz hD hDs hxy S hx hy)
    refine h2.trans (le_trans ?_ h5)
    rw [Nat.cast_mul, hts]
    nlinarith
  · intro i j
    obtain ⟨l1, l2⟩ := thinned_conflicts hz hD hDs i j
    have hcv : conflicts row G i j ≤ v ^ 2 := by
      rw [conflicts_eq]
      refine (card_le_univ _).trans ?_
      rw [Fintype.card_prod, sq]
    have l1' : ((conflicts row G i j * (t * (t - s)) : ℕ) : ℝ) ≤ _ := Nat.cast_le.2 l1
    have l2' : _ ≤ ((conflicts row G i j * (t * (t - s)) + v ^ 2 * t : ℕ) : ℝ) := Nat.cast_le.2 l2
    have hcv' : (conflicts row G i j : ℝ) ≤ (v : ℝ) ^ 2 := by exact_mod_cast hcv
    push_cast at l1' l2'
    rw [hts] at l1' l2'
    simp only [mass]
    set c : ℝ := ((conflicts row G i j : ℕ) : ℝ)
    set c' : ℝ := ((conflicts (fun x : V × Fin t => row x.1)
      (thinned row G z (fun x hx => (hz x hx).2.1) D hD) i j : ℕ) : ℝ)
    have hc0 : 0 ≤ c := Nat.cast_nonneg _
    have e : c' / ((t * d : ℕ) : ℝ) ^ 2 - c / (d : ℝ) ^ 2 =
        (c' - c * (t : ℝ) ^ 2) / ((t : ℝ) ^ 2 * (d : ℝ) ^ 2) := by
      push_cast; field_simp
    have hb : |c' - c * (t : ℝ) ^ 2| ≤ (v : ℝ) ^ 2 * s * t := by
      rw [abs_le]
      have q1 : c * (s * t) ≤ (v : ℝ) ^ 2 * (s * t) := by gcongr
      have q2 : (v : ℝ) ^ 2 * t * 1 ≤ (v : ℝ) ^ 2 * t * s := by gcongr
      have q3 : 0 ≤ c * (s * t) := by positivity
      constructor <;> nlinarith
    rw [e, abs_div, abs_of_pos (show (0 : ℝ) < (t : ℝ) ^ 2 * (d : ℝ) ^ 2 by positivity),
      div_le_iff₀ (by positivity)]
    refine hb.trans ?_
    rw [div_le_iff₀ hδ] at h3
    have hd1 : (1 : ℝ) ≤ (d : ℝ) ^ 2 := by exact_mod_cast Nat.one_le_pow _ _ hd
    calc (v : ℝ) ^ 2 * s * t ≤ t * δ * t := by gcongr
      _ = δ * ((t : ℝ) ^ 2 * 1) := by ring
      _ ≤ _ := by gcongr
  · have h5 := total_copies_le row G (fun x => (hw x).le) ht0 hDs
      (thinned row G z (fun x hx => (hz x hx).2.1) D hD) (fun x y i l h h' => Or.inl ⟨h, h'⟩)
    have hdn : (1 : ℝ) ≤ (d : ℝ) ^ Fintype.card ι := by exact_mod_cast Nat.one_le_pow _ _ hd
    rw [Z_eq, Z_eq, div_le_iff₀ (by positivity)]
    refine h5.trans ?_
    rw [div_le_iff₀ hδ] at h4
    have h6 : s / t * A ≤ δ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ ht']; linarith
    push_cast
    rw [mul_pow, add_mul]
    have h7 : total row G w / (d : ℝ) ^ Fintype.card ι * ((t : ℝ) ^ Fintype.card ι *
        (d : ℝ) ^ Fintype.card ι) = (t : ℝ) ^ Fintype.card ι * total row G w := by
      field_simp
    rw [h7, mul_add]
    change _ + _ * (s / t * A) ≤ _
    have h8 : (0 : ℝ) < (t : ℝ) ^ Fintype.card ι := by positivity
    have h9 : (t : ℝ) ^ Fintype.card ι * (s / t * A) ≤ (t : ℝ) ^ Fintype.card ι * δ := by gcongr
    have h10 : (t : ℝ) ^ Fintype.card ι * δ * 1 ≤
        (t : ℝ) ^ Fintype.card ι * δ * (d : ℝ) ^ Fintype.card ι := by gcongr
    nlinarith

end Uncontract
