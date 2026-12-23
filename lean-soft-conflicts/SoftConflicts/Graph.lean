module

public import SoftConflicts.Main
public import SoftConflicts.Statement
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

/-!
# Graphs

A graph on the labels gives a system with conflicts `0` and `1`. `ringBound` is the ring bound for
graphs.
-/

namespace SoftConflicts

open Finset
open scoped BigOperators Classical

/-! ### The system of a graph -/

section
variable {n d : ℕ}

/-- The system of a graph. -/
noncomputable def ofGraph (G : SimpleGraph (Fin n × Fin (2 * d)))
    (hG : ∀ v, {w | w.1 ≠ v.1 ∧ G.Adj v w}.ncard ≤ d) : Sys (Fin n) (Fin (2 * d)) where
  c i j a b := if i ≠ j ∧ G.Adj (i, a) (j, b) then 1 else 0
  symm i j a b := by simp only [ne_comm, G.adj_comm]
  diag i a b := by simp
  nonneg i j a b := by split_ifs <;> norm_num
  le_one i j a b := by split_ifs <;> norm_num
  load_le i a := by
    have e : ∑ j, 𝔼 b, (if i ≠ j ∧ G.Adj (i, a) (j, b) then (1 : ℝ) else 0) =
        ({w | w.1 ≠ i ∧ G.Adj (i, a) w}.ncard : ℝ) / (2 * d) := by
      rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred, card_filter]
      simp only [Fintype.expect_eq_sum_div_card, Fintype.card_fin, ← sum_div]
      rw [← sum_product', univ_product_univ]
      push_cast
      congr 1
      exact sum_congr rfl fun w _ => by simp only [ne_comm]
    rw [e]
    have h : ({w | w.1 ≠ i ∧ G.Adj (i, a) w}.ncard : ℝ) ≤ d := by exact_mod_cast hG (i, a)
    exact div_le_of_le_mul₀ (by positivity) (by norm_num) (by linarith)

theorem ofGraph_c (G : SimpleGraph (Fin n × Fin (2 * d)))
    (hG : ∀ v, {w | w.1 ≠ v.1 ∧ G.Adj v w}.ncard ≤ d) (i j : Fin n) (a b : Fin (2 * d)) :
    (ofGraph G hG).c i j a b = if i ≠ j ∧ G.Adj (i, a) (j, b) then 1 else 0 := rfl

theorem total_eq (hd : 1 ≤ d) (G : SimpleGraph (Fin n × Fin (2 * d)))
    (hG : ∀ v, {w | w.1 ≠ v.1 ∧ G.Adj v w}.ncard ≤ d) (u : ℝ) :
    total G u = (2 * d) ^ n * mean (ofGraph G hG).c u univ := by
  have h : ∀ x, weight (ofGraph G hG).c u univ x = (1 - u) ^ conflicts G x := by
    intro x
    unfold weight conflicts
    rw [← prod_const, ← filter_filter]
    conv_rhs => rw [prod_filter]
    refine prod_congr (by simp) fun p hp => ?_
    rw [ofGraph_c]
    have hne : p.1 ≠ p.2 := (mem_filter.mp hp).2.ne
    by_cases h : G.Adj (p.1, x p.1) (p.2, x p.2) <;> simp [hne, h]
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  simp only [mean, h, total, Fintype.expect_eq_sum_div_card, Fintype.card_fun, Fintype.card_fin]
  push_cast
  field_simp

theorem ringTotal_eq (u : ℝ) : ringTotal n d u = (2 * d) ^ n * (big u ^ n + small u ^ n) := by
  unfold ringTotal big small
  rw [mul_add, mul_add, ← mul_pow, ← mul_pow, ← mul_pow, ← mul_pow]
  congr 2 <;> ring

/-! ### Rings -/

/-- A half of the labels as the first half of a splitting. -/
theorem exists_split {A : Finset (Fin (2 * d))} (hA : #A = d) :
    ∃ p : Fin (2 * d) ≃ Bool × Fin d, ∀ a, (p a).1 = true ↔ a ∈ A := by
  have hB : Fintype.card {a // ¬ a ∈ A} = d := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hA]
    omega
  let e1 : {a // a ∈ A} ≃ Fin d := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hA])
  let e2 : {a // ¬ a ∈ A} ≃ Fin d := Fintype.equivFinOfCardEq hB
  refine ⟨(Equiv.sumCompl (· ∈ A)).symm.trans ((Equiv.sumComm _ _).trans
    ((Equiv.sumCongr e2 e1).trans (Equiv.boolProdEquivSum (Fin d)).symm)), fun a => ?_⟩
  by_cases h : a ∈ A
  · simp [h, Equiv.sumCompl_symm_apply_of_pos]
  · simp [h, Equiv.sumCompl_symm_apply_of_neg]

theorem val_add_one [NeZero n] (a : Fin n) :
    (a + 1).val = a.val + 1 ∨ a.val + 1 = n ∧ (a + 1).val = 0 := by
  have ha := a.2
  have e : (a + 1).val = (a.val + 1) % n := by
    rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod]
  rcases Nat.lt_or_ge (a.val + 1) n with h | h
  · exact .inl (by rw [e, Nat.mod_eq_of_lt h])
  · have h' : a.val + 1 = n := by omega
    exact .inr ⟨h', by rw [e, h', Nat.mod_self]⟩

theorem ringNext_iff [NeZero n] (hn : 3 ≤ n) (a b : Fin n) :
    RingNext n a b ↔ a + 1 = b ∨ b + 1 = a := by
  have key : ∀ x y a' b' : ℕ, a' < n → b' < n → x < n → y < n → (x = a' + 1 ∨ a' + 1 = n ∧ x = 0) →
      (y = b' + 1 ∨ b' + 1 = n ∧ y = 0) → (RingNext n a' b' ↔ x = b' ∨ y = a') := by
    intro x y a' b' ha hb hx' hy' hx hy
    unfold RingNext Next
    constructor <;> intro h <;> omega
  rw [Fin.ext_iff, Fin.ext_iff]
  exact key _ _ _ _ a.2 b.2 (a + 1).2 (b + 1).2 (val_add_one a) (val_add_one b)

open scoped Fin.CommRing in
theorem exists_iterate [NeZero n] (a b : Fin n) : ∃ k : ℕ, (· + 1)^[k] a = b :=
  ⟨(b - a).val, by simp [add_right_iterate, nsmul_eq_mul, Fin.cast_val_eq_self]⟩

/-- Links between halves that form one ring are a ring in the sense of the statement. -/
theorem isRing_of_piece (hn : 3 ≤ n) (hd : 1 ≤ d) {G : SimpleGraph (Fin n × Fin (2 * d))}
    {hG : ∀ v, {w | w.1 ≠ v.1 ∧ G.Adj v w}.ncard ≤ d} {H : Halves (Fin n) (Fin (2 * d))}
    (hc : (ofGraph G hG).c = H.c) {g : ℕ → Fin n} (hg : Piece H.link (RingNext n) n g) :
    IsRing G := by
  have : NeZero n := ⟨by omega⟩
  have : Nonempty (Fin (2 * d)) := ⟨⟨0, by omega⟩⟩
  let e : Equiv.Perm (Fin n) := Equiv.ofBijective (fun a => g a) <|
    Finite.injective_iff_bijective.mp fun a b h => Fin.ext (hg.inj a a.2 b b.2 h)
  let σ : Equiv.Perm (Fin n) := e.symm.trans ((Equiv.addRight 1).trans e)
  have hσ : ∀ a, σ (e a) = e (a + 1) := fun a => by simp [σ]
  have hlink : ∀ i j, H.link i j ↔ σ i = j ∨ σ j = i := by
    intro i j
    obtain ⟨a, rfl⟩ := e.surjective i
    obtain ⟨b, rfl⟩ := e.surjective j
    rw [hσ, hσ, e.injective.eq_iff, e.injective.eq_iff, ← ringNext_iff hn]
    constructor
    · intro h
      obtain ⟨k, hk, h1, h2⟩ := (hg.iff a a.2 _).mp h
      rwa [← hg.inj b b.2 k hk h1] at h2
    · exact fun h => (hg.iff a a.2 _).mpr ⟨b, b.2, rfl, h⟩
  have hnext : ∀ i, H.link i (σ i) := fun i => (hlink _ _).mpr (.inl rfl)
  have two : ∀ i, σ (σ i) ≠ i := by
    intro i h
    obtain ⟨a, rfl⟩ := e.surjective i
    rw [hσ, hσ, e.injective.eq_iff] at h
    have h1 := val_add_one a
    have h2 := val_add_one (a + 1)
    rw [h] at h2
    have := a.2
    have := (a + 1).2
    generalize (a + 1).val = y at *
    omega
  have hcard : ∀ i j, H.link i j → #(H.half i j) = d := fun i j h => by
    have := H.card_half i j h
    rw [Fintype.card_fin] at this
    omega
  choose p hp using fun i => exists_split (hcard i (σ i) (hnext i))
  -- the half towards the row before
  have hprev : ∀ i j, σ i = j → ∀ b, b ∈ H.half j i ↔ (p j b).1 = false := by
    rintro i _ rfl b
    have hl := H.link_symm _ _ (hnext i)
    have hdis := H.disj (σ i) i (σ (σ i)) hl (hnext _) (two i).symm
    have hun : H.half (σ i) i ∪ H.half (σ i) (σ (σ i)) = univ := by
      refine eq_univ_of_card _ ?_
      rw [card_union_of_disjoint hdis, hcard _ _ hl, hcard _ _ (hnext _), Fintype.card_fin]
      omega
    rw [← Bool.not_eq_true, hp]
    constructor
    · exact fun h => disjoint_left.mp hdis h
    · exact fun h => (mem_union.mp (hun ▸ mem_univ b)).resolve_right h
  refine ⟨σ, p, ?_, fun i j a b => ?_⟩
  · intro i j
    obtain ⟨a, rfl⟩ := e.surjective i
    obtain ⟨b, rfl⟩ := e.surjective j
    obtain ⟨k, rfl⟩ := exists_iterate a b
    refine ⟨k, ?_⟩
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, hσ, Function.iterate_succ_apply']
  · have h1 : (i ≠ j ∧ G.Adj (i, a) (j, b)) ↔
        H.link i j ∧ a ∈ H.half i j ∧ b ∈ H.half j i := by
      have h := congrFun (congrFun (congrFun (congrFun hc i) j) a) b
      rw [ofGraph_c] at h
      unfold Halves.c ind at h
      constructor
      · intro h2
        rw [ite_eq_left h2] at h
        split_ifs at h with h3 h4 h5 <;> first | exact ⟨h3, h4, h5⟩ | norm_num at h
      · rintro ⟨h2, h3, h4⟩
        rw [ite_eq_left h2, ite_eq_left h3, ite_eq_left h4] at h
        by_contra h5
        rw [ite_eq_right h5] at h
        norm_num at h
    rw [h1, hlink]
    constructor
    · rintro ⟨h | h, h2, h3⟩
      · exact .inl ⟨h, (hp i a).mpr (by rwa [h]), (hprev i j h b).mp h3⟩
      · exact .inr ⟨h, (hp j b).mpr (by rwa [h]), (hprev j i h a).mp h2⟩
    · rintro (⟨h, h2, h3⟩ | ⟨h, h2, h3⟩)
      · exact ⟨.inl h, by simpa [h] using (hp i a).mp h2, (hprev i j h b).mpr h3⟩
      · exact ⟨.inr h, (hprev j i h a).mpr h3, by simpa [h] using (hp j b).mp h2⟩

/-- A ring in the sense of the statement consists of links between halves that form one ring. -/
theorem piece_of_isRing (hn : 3 ≤ n) (hd : 1 ≤ d) {G : SimpleGraph (Fin n × Fin (2 * d))}
    (hG : ∀ v, {w | w.1 ≠ v.1 ∧ G.Adj v w}.ncard ≤ d) (h : IsRing G) :
    ∃ H : Halves (Fin n) (Fin (2 * d)), (ofGraph G hG).c = H.c ∧
      ∃ g : ℕ → Fin n, Piece H.link (RingNext n) n g := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have : Nonempty (Fin (2 * d)) := ⟨⟨0, by omega⟩⟩
  obtain ⟨σ, p, trans, adj⟩ := h
  -- a set that is closed under `σ` contains every row
  have closed : ∀ A : Finset (Fin n), A.Nonempty → (∀ i ∈ A, σ i ∈ A) → n ≤ #A := by
    rintro A ⟨i, hi⟩ h
    have h2 : ∀ k : ℕ, σ^[k] i ∈ A := by
      intro k
      induction k with
      | zero => exact hi
      | succ k ih => rw [Function.iterate_succ_apply']; exact h _ ih
    have : A = univ := eq_univ_of_forall fun j => by
      obtain ⟨k, rfl⟩ := trans i j
      exact h2 k
    rw [this, card_univ, Fintype.card_fin]
  have one : ∀ i, σ i ≠ i := fun i h => by
    have := closed {i} (singleton_nonempty i) (by simpa using h)
    rw [card_singleton] at this
    omega
  have two : ∀ i, σ (σ i) ≠ i := fun i h => by
    have := (closed {i, σ i} (by simp) (by simp [h])).trans card_le_two
    omega
  have hcard : ∀ i (b : Bool), #{a | (p i a).1 = b} = d := by
    intro i b
    have : ({a | (p i a).1 = b} : Finset (Fin (2 * d))) =
        (univ.image fun k : Fin d => (p i).symm (b, k)) := by
      ext a
      simp only [mem_filter, mem_univ, true_and, mem_image, Equiv.symm_apply_eq]
      exact ⟨fun h => ⟨(p i a).2, by rw [← h]⟩, fun ⟨k, hk⟩ => by rw [← hk]⟩
    rw [this, card_image_of_injective _ fun k l h => by simpa using h, card_univ, Fintype.card_fin]
  let H : Halves (Fin n) (Fin (2 * d)) :=
    { link := fun i j => σ i = j ∨ σ j = i
      half := fun i j => univ.filter fun a => (p i a).1 = decide (σ i = j)
      link_symm := fun i j h => h.symm
      irrefl := fun i h => h.elim (one i) (one i)
      card_half := fun i j _ => by rw [hcard, Fintype.card_fin]
      disj := by
        intro i j k hj hk hjk
        rw [disjoint_left]
        intro a h1 h2
        have h3 := (mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2
        rcases hj with hj | hj <;> rcases hk with hk | hk
        · exact hjk (hj.symm.trans hk)
        · have h4 : σ i ≠ k := fun h => two i (by rw [h, hk])
          exact absurd h3 (by rw [decide_eq_true hj, decide_eq_false h4]; exact Bool.noConfusion)
        · have h4 : σ i ≠ j := fun h => two i (by rw [h, hj])
          exact absurd h3 (by rw [decide_eq_true hk, decide_eq_false h4]; exact Bool.noConfusion)
        · exact hjk (σ.injective (hj.trans hk.symm)) }
  refine ⟨H, ?_, ?_⟩
  · ext i j a b
    rw [ofGraph_c]
    have h := adj i j a b
    unfold Halves.c ind
    have m : ∀ i j a, a ∈ H.half i j ↔ (p i a).1 = decide (σ i = j) := fun i j a => by simp [H]
    simp only [m]
    change (if _ then (1 : ℝ) else 0) = if σ i = j ∨ σ j = i then _ else 0
    by_cases h1 : σ i = j
    · have h2 : σ j ≠ i := fun h => two i (by rw [h1, h])
      simp only [h1, h2, true_and, false_and, or_false, decide_true, decide_false,
        h, ← ite_and, mul_ite, mul_one, mul_zero]
      exact if_congr and_comm rfl rfl
    · by_cases h2 : σ j = i
      · simp only [h1, h2, true_and, false_and, false_or, decide_true, decide_false, or_true,
          h, ← ite_and, mul_ite, mul_one, mul_zero]
      · simp [h1, h2, h]
  · have hdeg : ∀ i, deg H.link i = 2 := fun i =>
      deg_eq_two H.card_link_le (r := i) (s := σ i) (t := σ.symm i) (.inl rfl)
        (.inr (σ.apply_symm_apply i)) fun h => two i (by rw [h, σ.apply_symm_apply])
    obtain ⟨m, g, h3, hg⟩ := exists_ring_piece H.link_symm H.irrefl hdeg
    have hm : #((range m).image g) = m := by
      rw [card_image_of_injOn fun i hi j hj e =>
        hg.inj i (by simpa using hi) j (by simpa using hj) e, card_range]
    have h1 := closed ((range m).image g) ((nonempty_range_iff.mpr (by omega)).image g) <| by
      intro r hr
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hr
      obtain ⟨j, hj, h, -⟩ := (hg.iff i (mem_range.mp hi) (σ (g i))).mp (.inl rfl)
      exact h ▸ mem_image_of_mem g (mem_range.mpr hj)
    have h2 := card_le_univ ((range m).image g)
    rw [Fintype.card_fin] at h2
    rw [hm] at h1 h2
    obtain rfl := le_antisymm h1 h2
    exact ⟨g, hg⟩

/-- **The ring bound for soft conflicts**, up to `u = 1 / 220`. -/
theorem ringBound : RingBound (1 / 220) := by
  intro n d G hn hd hG u h0 h1
  have : Nonempty (Fin (2 * d)) := ⟨⟨0, by omega⟩⟩
  have hV : Fintype.card (Fin (2 * d)) = 2 * d := Fintype.card_fin _
  have hR : 3 ≤ Fintype.card (Fin n) := by rwa [Fintype.card_fin]
  have hpos : (0 : ℝ) < (2 * d) ^ n := by
    have : (0 : ℝ) < d := by exact_mod_cast hd
    positivity
  rw [total_eq hd G hG, ringTotal_eq]
  constructor
  · have h := ring_le_mean hV hR (ofGraph G hG) h0 h1
    rw [Fintype.card_fin] at h
    exact mul_le_mul_of_nonneg_left h hpos.le
  · intro hu
    rw [mul_right_inj' hpos.ne']
    constructor
    · intro h
      obtain ⟨H, hc, g, hg⟩ := exists_ring_of_le hV hR (ofGraph G hG) hu h1
        (by rw [Fintype.card_fin]; exact h.le)
      rw [Fintype.card_fin] at hg
      exact isRing_of_piece hn hd hc hg
    · intro h
      obtain ⟨H, hc, g, hg⟩ := piece_of_isRing hn hd hG h
      have h2 := mean_ring H (u := u) (by linarith) hR (g := g) (by rwa [Fintype.card_fin])
      rw [Fintype.card_fin] at h2
      rw [hc, h2]

end

end SoftConflicts
