module

public import Uncontract.Connected

/-! # Theorem 4: the third case contains the question `N ≥ d ^ n`

`k` copies of the system in a circle, every label with `t` copies. An `s`-regular part of every bundle
`K_{t,t}` goes to the next copy of the system. -/

@[expose] public section

open Finset Filter Topology
open scoped Classical

set_option linter.unusedSectionVars false

namespace Uncontract

/-- A function that does not change along a cyclic order is constant. -/
theorem const_of_cycle {α β : Type} [Finite α] (f : Equiv.Perm α) (g : α → β)
    (h : ∀ x, g (f x) = g x) {x y : α} (hxy : f.SameCycle x y) : g x = g y := by
  obtain ⟨n, rfl⟩ := hxy.exists_nat_pow_eq
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, h, ← ih ⟨n, by simp⟩]

/-- The step to the next copy. -/
def turn (k : ℕ) : Equiv.Perm (Fin k) := finRotate k

theorem turn_ne {k : ℕ} (hk : 2 ≤ k) (j : Fin k) : turn k j ≠ j := by
  have : j ∈ (finRotate k).supportFinset := by
    rw [supportFinset_finRotate_of_le hk]; exact mem_univ j
  exact Equiv.Perm.mem_supportFinset_iff.1 this

theorem turn_sameCycle {k : ℕ} (hk : 2 ≤ k) (i j : Fin k) : (turn k).SameCycle i j :=
  (isCycle_finRotate_of_le hk).sameCycle (turn_ne hk i) (turn_ne hk j)

variable {ι V : Type} [Fintype ι] [Fintype V]

/-- The system of Theorem 4. The numbers `e x` give every conflict a direction. -/
def circle (G : SimpleGraph V) (e : V → ℕ) (k : ℕ) {t : ℕ} (D : Fin t → Fin t → Prop)
    (hD : ∀ i l, D i l → D l i) : SimpleGraph (Fin k × V × Fin t) where
  Adj x y := G.Adj x.2.1 y.2.1 ∧ ((x.1 = y.1 ∧ ¬ D x.2.2 y.2.2) ∨
    (D x.2.2 y.2.2 ∧ ((e x.2.1 < e y.2.1 ∧ y.1 = turn k x.1) ∨
      (e y.2.1 < e x.2.1 ∧ x.1 = turn k y.1))))
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp (fun h => ⟨h.1.symm, fun h' => h.2 (hD _ _ h')⟩)
    fun h => ⟨hD _ _ h.1, h.2.symm⟩⟩⟩
  loopless := ⟨fun _ h => G.irrefl h.1⟩

/-- The rows of the circle. -/
def circleRow (row : V → ι) (k t : ℕ) (x : Fin k × V × Fin t) : Fin k × ι := (x.1, row x.2.1)

section
variable {row : V → ι} {d : ℕ} {G : SimpleGraph V} (hG : IsSystem row d G) {e : V → ℕ}
  (he : Function.Injective e) {k : ℕ} (hk : 2 ≤ k) {t s : ℕ} {D : Fin t → Fin t → Prop}
  (hD : ∀ i l, D i l → D l i) (hDs : ∀ i, #{l | D i l} = s) (hs0 : 0 < s) (hs : s < t)

include hG in
theorem circle_isSystem : IsSystem (circleRow row k t) (t * d) (circle G e k D hD) where
  size := by
    rintro ⟨j, i⟩
    rw [← size_copies hG t i, ← Set.ncard_image_of_injective {x : V × Fin t | row x.1 = i}
      (Prod.mk_right_injective j)]
    congr 1
    ext ⟨j', x⟩
    simp only [Set.mem_ofPred_eq, circleRow, Prod.mk.injEq, Set.mem_image]
    constructor
    · rintro ⟨rfl, h⟩; exact ⟨x, h, rfl, rfl⟩
    · rintro ⟨y, h, rfl, rfl⟩; exact ⟨rfl, h⟩
  rows x y h h' := hG.rows _ _ h.1 (congrArg Prod.snd h')
  degree x := by
    have h1 : {y | (circle G e k D hD).Adj x y}.ncard ≤
        ((({y | G.Adj x.2.1 y} : Finset V) ×ˢ (univ : Finset (Fin t)) : Finset (V × Fin t)) :
          Set (V × Fin t)).ncard := by
      refine Set.ncard_le_ncard_of_injOn Prod.snd ?_ ?_ (Set.toFinite _)
      · intro y hy
        simp only [coe_product, coe_filter, mem_univ, true_and, coe_univ, Set.mem_prod, Set.mem_univ,
          and_true]
        exact hy.1
      · rintro ⟨j, y, l⟩ h ⟨j', y', l'⟩ h' hyy
        simp only [Prod.mk.injEq] at hyy
        obtain ⟨rfl, rfl⟩ := hyy
        refine Prod.ext ?_ rfl
        obtain ⟨-, h | ⟨h1, h2⟩⟩ := h <;> obtain ⟨-, h' | ⟨h1', h2'⟩⟩ := h'
        · exact h.1.symm.trans h'.1
        · exact absurd h1' h.2
        · exact absurd h1 h'.2
        · simp only at h2 h2' ⊢
          rcases h2 with h2 | h2 <;> rcases h2' with h2' | h2'
          · exact h2.2.trans h2'.2.symm
          · exact absurd h2.1 (not_lt.2 h2'.1.le)
          · exact absurd h2.1 (not_lt.2 h2'.1.le)
          · exact (turn k).injective (h2.2.symm.trans h2'.2)
    refine h1.trans ?_
    rw [Set.ncard_coe_finset, card_product, card_univ, Fintype.card_fin, ← card_nbrs, mul_comm t]
    exact Nat.mul_le_mul_right t (hG.degree _)

include hk he hDs hs0 hs in
theorem circle_twoRows : TwoRows (circleRow row k t) (circle G e k D hD) := by
  rintro ⟨j, x, i⟩ y h
  have hxy : G.Adj x y.2.1 := h.1
  obtain ⟨l, hl⟩ := exists_not hDs hs i
  obtain ⟨l', hl'⟩ := card_pos.1 (by rw [hDs i]; exact hs0 : 0 < #{l | D i l})
  replace hl' := (mem_filter.1 hl').2
  obtain ⟨j', hj', hjj⟩ : ∃ j', (circle G e k D hD).Adj (j, x, i) (j', y.2.1, l') ∧ j ≠ j' := by
    rcases Nat.lt_trichotomy (e x) (e y.2.1) with h | h | h
    · exact ⟨turn k j, ⟨hxy, Or.inr ⟨hl', Or.inl ⟨h, rfl⟩⟩⟩, (turn_ne hk j).symm⟩
    · exact absurd (he h) hxy.ne
    · refine ⟨(turn k).symm j, ⟨hxy, Or.inr ⟨hl', Or.inr ⟨h, ((turn k).apply_symm_apply j).symm⟩⟩⟩, ?_⟩
      intro h'
      exact turn_ne hk ((turn k).symm j) (by rw [Equiv.apply_symm_apply]; exact h')
  by_cases h' : j = y.1
  · exact ⟨_, hj', fun h'' => hjj (h'.trans (congrArg Prod.fst h'').symm)⟩
  · exact ⟨(j, y.2.1, l), ⟨hxy, Or.inl ⟨rfl, hl⟩⟩, fun h'' => h' (congrArg Prod.fst h'')⟩

include hk he hDs in
/-- Every cut is crossed by `t (t - s)` or by `t s` conflicts. -/
theorem circle_cut (hn : 2 ≤ Fintype.card ι)
    (hcross : ∀ S, IsCut S → ∃ x y, G.Adj x y ∧ row x ∈ S ∧ row y ∉ S)
    (S : Set (Fin k × ι)) (hS : IsCut S) :
    min (t * (t - s)) (t * s) ≤ crossing (circleRow row k t) (circle G e k D hD) S := by
  by_cases h : ∃ j, IsCut {i | (j, i) ∈ S}
  · obtain ⟨j, hj⟩ := h
    obtain ⟨x, y, hxy, hx, hy⟩ := hcross _ hj
    refine (min_le_left _ _).trans ?_
    have h1 : t * (t - s) = #{p : Fin t × Fin t | ¬ D p.1 p.2} := by
      rw [card_filter, Fintype.sum_prod_type]
      simp_rw [← card_filter, card_not hDs]
      simp
    rw [h1, ← Set.ncard_coe_finset, crossing]
    refine Set.ncard_le_ncard_of_injOn (fun p => ((j, x, p.1), (j, y, p.2))) ?_ ?_ (Set.toFinite _)
    · intro p hp
      exact ⟨hx, hy, hxy, Or.inl ⟨rfl, (mem_filter.1 (mem_coe.1 hp)).2⟩⟩
    · intro p _ q _ h
      simp only [Prod.mk.injEq, true_and] at h
      exact Prod.ext h.1 h.2
  · -- no copy is split
    push Not at h
    have hc : ∀ j i i', (j, i) ∈ S → (j, i') ∈ S := by
      intro j i i' hi
      by_contra hi'
      exact h j ⟨⟨i, hi⟩, i', hi'⟩
    obtain ⟨⟨⟨a, i⟩, ha⟩, ⟨b, i'⟩, hb⟩ := hS
    obtain ⟨j, hj⟩ : ∃ j, ¬ ((turn k j, i) ∈ S ↔ (j, i) ∈ S) := by
      by_contra h'
      push Not at h'
      have := const_of_cycle (turn k) (fun j => (j, i) ∈ S) (fun j => propext (h' j))
        (turn_sameCycle hk a b)
      exact hb (hc b i i' (this ▸ ha))
    -- a conflict of the system, in its direction
    obtain ⟨x, y, hxy, hlt⟩ : ∃ x y, G.Adj x y ∧ e x < e y := by
      have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
      obtain ⟨c, c', hcc⟩ := exists_pair_ne ι
      obtain ⟨x, y, hxy, -, -⟩ := hcross {c} ⟨Set.singleton_nonempty c, c', fun h => hcc h.symm⟩
      rcases Nat.lt_trichotomy (e x) (e y) with h | h | h
      · exact ⟨x, y, hxy, h⟩
      · exact absurd (he h) hxy.ne
      · exact ⟨y, x, hxy.symm, h⟩
    refine (min_le_right _ _).trans ?_
    rw [← card_pairs hDs, ← Set.ncard_coe_finset, crossing]
    by_cases hjS : (j, i) ∈ S
    · have hj' : (turn k j, i) ∉ S := fun h => hj ⟨fun _ => hjS, fun _ => h⟩
      refine Set.ncard_le_ncard_of_injOn (fun p => ((j, x, p.1), (turn k j, y, p.2))) ?_ ?_
        (Set.toFinite _)
      · intro p hp
        exact ⟨hc _ _ _ hjS, fun h => hj' (hc _ _ _ h), hxy,
          Or.inr ⟨(mem_filter.1 (mem_coe.1 hp)).2, Or.inl ⟨hlt, rfl⟩⟩⟩
      · intro p _ q _ h
        simp only [Prod.mk.injEq, true_and] at h
        exact Prod.ext h.1 h.2
    · have hj' : (turn k j, i) ∈ S := by
        by_contra h; exact hj ⟨fun h' => absurd h' h, fun h' => absurd h' hjS⟩
      refine Set.ncard_le_ncard_of_injOn (fun p => ((turn k j, y, p.1), (j, x, p.2))) ?_ ?_
        (Set.toFinite _)
      · intro p hp
        exact ⟨hc _ _ _ hj', fun h => hjS (hc _ _ _ h), hxy.symm,
          Or.inr ⟨(mem_filter.1 (mem_coe.1 hp)).2, Or.inr ⟨hlt, rfl⟩⟩⟩
      · intro p _ q _ h
        simp only [Prod.mk.injEq, true_and] at h
        exact Prod.ext h.1 h.2

theorem conflicts_le (hG : IsSystem row d G) (i j : ι) : conflicts row G i j ≤ 2 * d * d := by
  have h1 : #{x | row x = i} = 2 * d := by
    rw [← hG.size i, ← Set.ncard_coe_finset]; congr 1; ext; simp
  rw [conflicts_eq, card_filter, Fintype.sum_prod_type, ← h1, ← smul_eq_mul, ← sum_const, sum_filter]
  refine sum_le_sum fun x _ => ?_
  rw [← card_filter]
  split_ifs with h
  · refine le_trans ?_ (hG.degree x)
    rw [card_nbrs]
    exact card_le_card fun y hy => by
      simp only [mem_filter, mem_univ, true_and] at hy ⊢; exact hy.2.2
  · rw [filter_false_of_mem (fun y _ h' => h h'.1), card_empty]

include hDs in
/-- Rows in different copies share only moved conflicts. -/
theorem circle_conflicts_le (hG : IsSystem row d G) {p q : Fin k × ι} (hpq : q.1 ≠ p.1) :
    conflicts (circleRow row k t) (circle G e k D hD) p q ≤ 2 * d * d * (t * s) := by
  refine le_trans ?_ (Nat.mul_le_mul_right _ (conflicts_le hG p.2 q.2))
  rw [conflicts_eq row, ← card_pairs hDs, ← card_product, conflicts, ← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard_of_injOn
    (fun a => ((a.1.2.1, a.2.2.1), (a.1.2.2, a.2.2.2))) ?_ ?_ (Set.toFinite _)
  · rintro ⟨x, y⟩ ⟨h1, h2, h3, h4⟩
    simp only [coe_product, Set.mem_prod, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
    refine ⟨⟨congrArg Prod.snd h1, congrArg Prod.snd h2, h3⟩, ?_⟩
    rcases h4 with h4 | h4
    · refine absurd ?_ hpq
      rw [← h1, ← h2]; exact h4.1.symm
    · exact h4.1
  · rintro ⟨⟨a, x, i⟩, b, y, l⟩ ⟨h1, h2, -⟩ ⟨⟨a', x', i'⟩, b', y', l'⟩ ⟨h1', h2', -⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := h
    have e1 := (congrArg Prod.fst h1).trans (congrArg Prod.fst h1').symm
    have e2 := (congrArg Prod.fst h2).trans (congrArg Prod.fst h2').symm
    simp only [circleRow] at e1 e2
    rw [e1, e2]

/-- Without the moved conflicts the copies are independent. -/
theorem circle_total_le {w : V → ℝ} (hw : ∀ x, 0 ≤ w x) (H : SimpleGraph (V × Fin t))
    (hH : ∀ x y, H.Adj x y → G.Adj x.1 y.1 ∧ ¬ D x.2 y.2) :
    total (circleRow row k t) (circle G e k D hD) (fun x => w x.2.1) ≤
      total (fun x : V × Fin t => row x.1) H (fun x => w x.1) ^ k := by
  have h1 : total (fun x : V × Fin t => row x.1) H (fun x => w x.1) ^ k =
      ∑ f ∈ Fintype.piFinset fun _ : Fin k => transversals (fun x : V × Fin t => row x.1) H,
        ∏ j, ∏ i, w (f j i).1 := by
    refine Eq.trans ?_ (prod_univ_sum
      (fun _ : Fin k => transversals (fun x : V × Fin t => row x.1) H)
      (fun _ T => ∏ i, w (T i).1))
    rw [prod_const, card_univ, Fintype.card_fin]; rfl
  rw [h1]
  unfold total
  refine sum_le_sum_of_injOn (fun T j i => (T (j, i)).2) ?_ ?_ ?_ ?_
  · intro T hT T' hT' h
    have r1 := (mem_transversals.1 (mem_coe.1 hT)).1
    have r2 := (mem_transversals.1 (mem_coe.1 hT')).1
    funext ⟨j, i⟩
    refine Prod.ext ?_ (congrFun (congrFun h j) i)
    exact (congrArg Prod.fst (r1 (j, i))).trans (congrArg Prod.fst (r2 (j, i))).symm
  · intro f hf
    obtain ⟨T, hT, rfl⟩ := mem_image.1 hf
    obtain ⟨r, a⟩ := mem_transversals.1 hT
    refine Fintype.mem_piFinset.2 fun j => mem_transversals.2 ⟨fun i => ?_, fun i i' h => ?_⟩
    · exact congrArg Prod.snd (r (j, i))
    · obtain ⟨h1, h2⟩ := hH _ _ h
      refine a (j, i) (j, i') ⟨h1, Or.inl ⟨?_, h2⟩⟩
      exact (congrArg Prod.fst (r (j, i))).trans (congrArg Prod.fst (r (j, i'))).symm
  · intro T _
    exact le_of_eq (Fintype.prod_prod_type _)
  · exact fun _ _ _ => prod_nonneg fun _ _ => prod_nonneg fun _ _ => hw _

theorem circle_geomMeans (hd : 0 < d) (ht : 0 < t) {w : V → ℝ} (hw : ∀ x, 0 < w x) :
    geomMeans (circleRow row k t) (t * d) (fun x => w x.2.1) = geomMeans row d w ^ k := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have hP : 0 ≤ ∏ x, w x := prod_nonneg fun x _ => (hw x).le
  rw [geomMeans_eq _ _ fun x => (hw _).le, geomMeans_eq _ _ fun x => (hw x).le,
    Fintype.prod_prod_type]
  simp only [Fintype.prod_prod_type, prod_const, card_univ, Fintype.card_fin]
  rw [prod_pow, ← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul hP, ← Real.rpow_natCast,
    ← Real.rpow_mul hP]
  congr 1
  push_cast
  field_simp

/-- `f n / n → 0` excludes `e ^ (-f (k n)) ≤ ρ ^ k` for all `k ≥ 2`, if `ρ < 1`. -/
theorem no_decay {f : ℕ → ℝ} (hf : Tendsto (fun n : ℕ => f n / n) atTop (𝓝 0)) {n : ℕ} (hn : 0 < n)
    {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) (h : ∀ k, 2 ≤ k → Real.exp (-f (k * n)) ≤ ρ ^ k) : False := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hl : Real.log ρ < 0 := Real.log_neg h0 h1
  have h2 := (hf.comp (tendsto_id.atTop_mul_const' hn)).eventually
    (gt_mem_nhds (show 0 < -Real.log ρ / n by apply div_pos <;> linarith))
  obtain ⟨k, hk, hk2⟩ := (h2.and (eventually_ge_atTop 2)).exists
  have hk' : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have h3 := h k hk2
  rw [← Real.exp_log h0, ← Real.exp_natCast_mul, Real.exp_le_exp] at h3
  simp only [Function.comp_apply, id, Nat.cast_mul] at hk
  rw [div_lt_div_iff₀ (by positivity) hn'] at hk
  have h4 : f (k * n) < -Real.log ρ * k := by
    refine lt_of_mul_lt_mul_right ?_ hn'.le
    calc _ < -Real.log ρ * (k * n) := hk
      _ = _ := by ring
  linarith

/-- Copies in a circle of a connected system below the geometric means are in the third case, and
their weight decays exponentially with the number of copies. -/
theorem exists_circle {θ : ℕ → ℝ} {δ : ℝ}
    (hθ : Tendsto (fun d : ℕ => θ d / (d : ℝ) ^ 2) atTop (𝓝 0)) (hδ : 0 < δ)
    (hG : IsSystem row d G) (hd : 0 < d) (hn : 2 ≤ Fintype.card ι)
    (hcross : ∀ S, IsCut S → ∃ x y, G.Adj x y ∧ row x ∈ S ∧ row y ∉ S)
    {w : V → ℝ} (hw : ∀ x, 0 < w x)
    (hlt : total row G w < (d : ℝ) ^ Fintype.card ι * geomMeans row d w) :
    ∃ (t : ℕ) (ρ : ℝ), 0 < t ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ k, 2 ≤ k →
      ∃ G' : SimpleGraph (Fin k × V × Fin t),
        IsThirdCase θ δ (circleRow row k t) (t * d) G' ∧
        total (circleRow row k t) G' (fun x => w x.2.1) ≤
          ρ ^ k * ((t * d : ℕ) : ℝ) ^ (k * Fintype.card ι) *
            geomMeans (circleRow row k t) (t * d) (fun x => w x.2.1) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hgm := geomMeans_pos row d hw
  set M := (d : ℝ) ^ Fintype.card ι * geomMeans row d w with hM
  have hMp : 0 < M := by positivity
  set A := allChoices row w
  have hA : 0 ≤ A := allChoices_nonneg row fun x => (hw x).le
  have hT := total_nonneg row G fun x => (hw x).le
  set r := total row G w / M with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := (div_lt_one hMp).2 hlt
  have hrM : total row G w = r * M := by rw [hr]; field_simp
  -- the share of the moved conflicts
  let ε := min (δ / 2) (min ((1 - r) * M / (2 * (A + 1))) (1 / 2))
  have hε : 0 < ε := by
    refine lt_min (by positivity) (lt_min ?_ (by norm_num))
    have : 0 < 1 - r := by linarith
    positivity
  have hε1 : ε ≤ δ / 2 := min_le_left _ _
  have hε2 : ε ≤ (1 - r) * M / (2 * (A + 1)) := (min_le_right _ _).trans (min_le_left _ _)
  have hε3 : ε ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨t, ht1, ht2⟩ := ((eventually_theta hθ hd (ε / 2) (by positivity)).and
    (tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 / ε))).exists
  rw [div_le_iff₀ hε] at ht2
  have ht' : (0 : ℝ) < t := by
    by_contra h
    have : (t : ℝ) * ε ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) hε.le
    linarith
  have ht : 0 < t := by exact_mod_cast ht'
  let s := ⌊(t : ℝ) * ε⌋₊
  have hs1 : (s : ℝ) ≤ t * ε := Nat.floor_le (by positivity)
  have hs2 : (t : ℝ) * ε < s + 1 := Nat.lt_floor_add_one _
  have hs3 : (t : ℝ) * ε / 2 ≤ s := by linarith
  have hs0 : 0 < s := by
    have : (0 : ℝ) < s := by linarith
    exact_mod_cast this
  have hst' : (s : ℝ) ≤ t / 2 := by nlinarith
  have hst : s < t := by
    have : (s : ℝ) < t := by linarith
    exact_mod_cast this
  have hts : ((t - s : ℕ) : ℝ) = t - s := by rw [Nat.cast_sub hst.le]
  have hsε : (s : ℝ) / t ≤ ε := by rw [div_le_iff₀ ht']; linarith
  obtain ⟨D, hD, hDs⟩ := exists_regular s t ht hst.le
  have he : Function.Injective fun x : V => (Fintype.equivFin V x : ℕ) :=
    Fin.val_injective.comp (Fintype.equivFin V).injective
  refine ⟨t, (1 + r) / 2, ht, by linarith, by linarith, fun k hk => ?_⟩
  have hk0 : 0 < k := by omega
  refine ⟨circle G (fun x => (Fintype.equivFin V x : ℕ)) k D hD,
    ⟨circle_isSystem hG hD, circle_twoRows he hk hD hDs hs0 hst, ?_, ?_⟩, ?_⟩
  · -- (b)
    intro S hS
    have h1 : ((min (t * (t - s)) (t * s) : ℕ) : ℝ) ≤ _ :=
      Nat.cast_le.2 (circle_cut he hk hD hDs hn hcross S hS)
    refine ht1.trans (le_trans ?_ h1)
    rw [Nat.cast_min, Nat.cast_mul, Nat.cast_mul, hts]
    refine le_min ?_ ?_
    · nlinarith
    · nlinarith
  · -- (c')
    intro next hnext
    have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
    obtain ⟨p, hp⟩ : ∃ p, (next p).1 ≠ p.1 := by
      by_contra h
      push Not at h
      let i₀ : ι := Classical.arbitrary ι
      have := const_of_cycle next Prod.fst h
        (hnext.2 (Set.mem_univ ((⟨0, hk0⟩ : Fin k), i₀)) (Set.mem_univ ((⟨1, by omega⟩ : Fin k), i₀)))
      simp at this
    refine ⟨p, ?_⟩
    have h1 : ((conflicts (circleRow row k t) (circle G (fun x => (Fintype.equivFin V x : ℕ)) k D hD)
      p (next p) : ℕ) : ℝ) ≤ ((2 * d * d * (t * s) : ℕ) : ℝ) :=
      Nat.cast_le.2 (circle_conflicts_le hD hDs hG hp)
    rw [mass, div_le_iff₀ (by positivity)]
    refine h1.trans ?_
    push_cast
    have h2 : (s : ℝ) ≤ t * (δ / 2) := hs1.trans (by gcongr)
    calc 2 * (d : ℝ) * d * (t * s) ≤ 2 * (d : ℝ) * d * (t * (t * (δ / 2))) := by gcongr
      _ = _ := by ring
  · -- the weight
    let H : SimpleGraph (V × Fin t) :=
      { Adj := fun x y => G.Adj x.1 y.1 ∧ ¬ D x.2 y.2
        symm := ⟨fun x y h => ⟨h.1.symm, fun h' => h.2 (hD _ _ h')⟩⟩
        loopless := ⟨fun x h => G.irrefl h.1⟩ }
    have h1 := circle_total_le (row := row) (e := fun x => (Fintype.equivFin V x : ℕ)) (k := k) hD
      (fun x => (hw x).le) H fun x y h => h
    have h2 := total_copies_le row G (fun x => (hw x).le) ht hDs H fun x y i l h h' => ⟨h, h'⟩
    have h3 : total row G w + s / t * A ≤ (1 + r) / 2 * M := by
      have h4 : (s : ℝ) / t * A ≤ (1 - r) / 2 * M := by
        calc (s : ℝ) / t * A ≤ (1 - r) * M / (2 * (A + 1)) * (A + 1) := by
              refine mul_le_mul (hsε.trans hε2) (by linarith) hA ?_
              have : 0 < 1 - r := by linarith
              positivity
          _ = _ := by field_simp
      rw [hrM]; linarith
    have h5 : total (fun x : V × Fin t => row x.1) H (fun x => w x.1) ≤
        (1 + r) / 2 * (((t * d : ℕ) : ℝ) ^ Fintype.card ι * geomMeans row d w) := by
      refine h2.trans ?_
      calc (t : ℝ) ^ Fintype.card ι * (total row G w + s / t * A)
          ≤ (t : ℝ) ^ Fintype.card ι * ((1 + r) / 2 * M) := by gcongr
        _ = _ := by rw [hM]; push_cast; ring
    have h6 := total_nonneg (fun x : V × Fin t => row x.1) H (w := fun x => w x.1)
      fun x => (hw _).le
    refine h1.trans ((pow_le_pow_left₀ h6 h5 k).trans (le_of_eq ?_))
    rw [circle_geomMeans hd ht hw, mul_pow, mul_pow, mul_comm k, pow_mul]
    ring

end

/-- The common part of the two forms of Theorem 4. -/
theorem third_case {θ f : ℕ → ℝ} {δ : ℝ}
    (hθ : Tendsto (fun d : ℕ => θ d / (d : ℝ) ^ 2) atTop (𝓝 0)) (hδ : 0 < δ)
    (hf : Tendsto (fun n : ℕ => f n / n) atTop (𝓝 0))
    {ι V : Type} [Fintype ι] [Fintype V] (row : V → ι) {d : ℕ} (hd : 0 < d) (G : SimpleGraph V)
    (hG : IsSystem row d G) {w : V → ℝ} (hw : ∀ x, 0 < w x)
    -- the bound for the third case, for restrictions and copies of `w`
    (H : ∀ (ι' V' : Type) [Fintype ι'] [Fintype V'] (row' : V' → ι') (d' : ℕ) (G' : SimpleGraph V')
      (g : V' → V), 0 < d' → 3 ≤ Fintype.card ι' → IsThirdCase θ δ row' d' G' →
      Real.exp (-f (Fintype.card ι')) * ((d' : ℝ) ^ Fintype.card ι' *
        geomMeans row' d' fun x => w (g x)) ≤ total row' G' fun x => w (g x)) :
    (d : ℝ) ^ Fintype.card ι * geomMeans row d w ≤ total row G w := by
  by_contra hlt
  obtain ⟨ι₁, V₁, _, _, row₁, G₁, g, hG₁, hn, hcross, hlt₁⟩ :=
    exists_connected hd _ ι V row G w rfl hG hw (not_le.1 hlt)
  obtain ⟨t, ρ, ht, h0, h1, hk⟩ :=
    exists_circle hθ hδ hG₁ hd hn hcross (fun x => hw (g x)) hlt₁
  refine no_decay hf (show 0 < Fintype.card ι₁ by omega) h0 h1 fun k hk2 => ?_
  obtain ⟨G₂, hthird, hle⟩ := hk k hk2
  have hcard : Fintype.card (Fin k × ι₁) = k * Fintype.card ι₁ := by
    rw [Fintype.card_prod, Fintype.card_fin]
  have h2 := H (Fin k × ι₁) (Fin k × V₁ × Fin t) (circleRow row₁ k t) (t * d) G₂
    (fun x => g x.2.1) (by positivity) (by rw [hcard]; nlinarith) hthird
  rw [hcard] at h2
  have h3 := geomMeans_pos (circleRow row₁ k t) (t * d) (w := fun x => w (g x.2.1)) fun x => hw _
  have h4 : (0 : ℝ) < ((t * d : ℕ) : ℝ) := by exact_mod_cast (by positivity : 0 < t * d)
  have h5 := h2.trans hle
  rw [mul_assoc] at h5
  exact le_of_mul_le_mul_right h5 (by positivity)

/-- **Theorem 4, count.** -/
theorem theoremFour : TheoremFour := by
  intro θ f δ hθ hδ hf H ι V _ _ row d G hG
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rcases Nat.eq_zero_or_pos (Fintype.card ι) with h | h
    · have := Fintype.card_eq_zero_iff.1 h
      rw [h, pow_zero]
      exact card_pos.2 ⟨isEmptyElim, mem_transversals.2 ⟨fun i => isEmptyElim i,
        fun i => isEmptyElim i⟩⟩
    · rw [zero_pow h.ne']; exact Nat.zero_le _
  · have h := third_case hθ hδ hf row hd G hG (w := fun _ => 1) (fun _ => one_pos)
      fun ι' V' _ _ row' d' G' _ hd' hn' h' => by
        rw [total_one, geomMeans_one, mul_one]; exact H ι' V' row' d' G' hd' hn' h'
    rw [total_one, geomMeans_one, mul_one] at h
    exact_mod_cast h

/-- **Theorem 4 with `C`.** -/
theorem theoremFourC : TheoremFourC := by
  intro θ f δ hθ hδ hf H ι V _ _ row d G hd hG
  refine le_C row d G fun w hw => ?_
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h := third_case hθ hδ hf row hd G hG hw fun ι' V' _ _ row' d' G' g hd₁ hn' h' => by
    have h1 := (H ι' V' row' d' G' hd₁ hn' h').trans (C_le row' d' G' (w := fun x => w (g x))
      fun x => hw _)
    have h2 := geomMeans_pos row' d' (w := fun x => w (g x)) fun x => hw _
    have h3 : (0 : ℝ) < d' := by exact_mod_cast hd₁
    rw [Z_eq, div_div, le_div_iff₀ (by positivity)] at h1
    exact h1
  rw [Z_eq, div_div, le_div_iff₀ (mul_pos (by positivity) (geomMeans_pos row d hw)), one_mul]
  exact h

end Uncontract
