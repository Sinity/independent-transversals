module

public import DegreeTwo.Equality.TightDefs
public import DegreeTwo.Equality.Marginal
public import DegreeTwo.Cert.Sound

@[expose] public section

/-!
# Deletion certificates at equality and close to it

`exists_sharp`: at equality some rewired graph attains the bound. `exists_near`: below the bound
times `1 + 2 ^ (-13)` the same holds for some rewired graph. `not_tight`: a certificate that
passes `tightOK` excludes equality, given uniform marginals for equality graphs on fewer
rows. -/

noncomputable section
open Classical
namespace DegreeTwo.Equality
open DegreeTwo.Delete DegreeTwo.Cert

variable {R : Type} [Fintype R] {G : Graph R} {D : Finset R}

theorem sum_count {ι : Type} [Fintype ι] (w : ι → ℕ) (M : ι → Move G D) :
    ∑ i, w i * count (rewire (M i)) =
      ∑ x, ∑ i, (if Legal (rewire (M i)) x then w i else 0) := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [count_eq_card, Finset.card_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> simp

theorem card_compl' (D : Finset R) :
    Fintype.card ↥(Dᶜ) = Fintype.card R - D.card := by
  rw [Fintype.card_coe, Finset.card_compl]

theorem pow_split (D : Finset R) (W : ℕ) :
    2 ^ D.card * (W * 2 ^ (Fintype.card ↥(Dᶜ) + 1)) = W * 2 ^ (Fintype.card R + 1) := by
  have := Finset.card_le_univ D
  rw [card_compl', Nat.mul_left_comm, ← pow_add]
  congr 2
  omega

theorem low {ι : Type} [Fintype ι] (w : ι → ℕ) (M : ι → Move G D)
    (hs : ∀ G' : Graph ↥(Dᶜ), Bound G') :
    (∑ i, w i) * 2 ^ (Fintype.card R + 1) ≤ 2 ^ D.card * ∑ i, w i * count (rewire (M i)) := by
  rw [← pow_split D, Finset.sum_mul]
  apply Nat.mul_le_mul_left
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (hs _)

/-- The deletion inequality carries the bound to `G`. -/
theorem bound_of_ineq {ι : Type} [Fintype ι] (w : ι → ℕ) (M : ι → Move G D)
    (hw : 0 < ∑ i, w i) (hs : ∀ G' : Graph ↥(Dᶜ), Bound G')
    (h : 2 ^ D.card * ∑ i, w i * count (rewire (M i)) ≤ (∑ i, w i) * count G) : Bound G :=
  Nat.le_of_mul_le_mul_left (le_trans (low w M hs) h) hw

/-- At equality every rewiring of positive weight attains the bound; there is one. -/
theorem exists_sharp {ι : Type} [Fintype ι] (w : ι → ℕ) (M : ι → Move G D)
    (hw : 0 < ∑ i, w i) (hs : ∀ G' : Graph ↥(Dᶜ), Bound G')
    (h : 2 ^ D.card * ∑ i, w i * count (rewire (M i)) ≤ (∑ i, w i) * count G)
    (hN : count G ≤ 2 ^ (Fintype.card R + 1)) : ∃ i, Sharp (rewire (M i)) := by
  by_contra hno
  push Not at hno
  have hlt : ∑ i, w i * 2 ^ (Fintype.card ↥(Dᶜ) + 1) < ∑ i, w i * count (rewire (M i)) := by
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.pos_iff_ne_zero.mp hw)
    refine Finset.sum_lt_sum (fun j _ => Nat.mul_le_mul_left _ (hs _)) ⟨i, Finset.mem_univ _, ?_⟩
    exact Nat.mul_lt_mul_of_pos_left (lt_of_le_of_ne (hs _) (Ne.symm (hno i)))
      (Nat.pos_of_ne_zero hi)
  rw [← Finset.sum_mul] at hlt
  have h1 := Nat.mul_lt_mul_of_pos_left hlt (show 0 < 2 ^ D.card by positivity)
  rw [pow_split] at h1
  have h2 := Nat.mul_le_mul_left (∑ i, w i) hN
  omega

/-- Fewer than `(1 + 2 ^ (-13)) * 2 ^ (n + 1)` independent transversals. -/
def Near (G : Graph R) : Prop := 8192 * count G < 8193 * 2 ^ (Fintype.card R + 1)

theorem near_of_le (h : count G ≤ 2 ^ (Fintype.card R + 1)) : Near G := by
  have : 0 < 2 ^ (Fintype.card R + 1) := by positivity
  unfold Near
  omega

/-- For at most twelve rows there is no integer in the gap. -/
theorem Near.count_le (h : Near G) (h12 : Fintype.card R ≤ 12) :
    count G ≤ 2 ^ (Fintype.card R + 1) := by
  have : 2 ^ (Fintype.card R + 1) ≤ 2 ^ 13 := Nat.pow_le_pow_right two_pos (by omega)
  unfold Near at h
  omega

theorem Near.lt_add (h : Near G) (h5 : 5 ≤ Fintype.card R) :
    count G < 2 ^ (Fintype.card R + 1) + 2 ^ (Fintype.card R - 5) := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' h5
  unfold Near at h
  rw [hk] at h ⊢
  rw [Nat.add_sub_cancel]
  have : 0 < 2 ^ k := by positivity
  rw [show k + 5 + 1 = k + 6 from rfl, pow_add] at h ⊢
  omega

/-- If the factor of `G` is below `1 + 2 ^ (-13)`, so is that of some rewiring. -/
theorem exists_near {ι : Type} [Fintype ι] (w : ι → ℕ) (M : ι → Move G D)
    (hw : 0 < ∑ i, w i)
    (h : 2 ^ D.card * ∑ i, w i * count (rewire (M i)) ≤ (∑ i, w i) * count G)
    (hN : Near G) : ∃ i, Near (rewire (M i)) := by
  by_contra hno
  simp only [Near, not_exists, not_lt] at hno
  have h1 : 8193 * ((∑ i, w i) * 2 ^ (Fintype.card ↥(Dᶜ) + 1)) ≤
      8192 * ∑ i, w i * count (rewire (M i)) := by
    rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have := Nat.mul_le_mul_left (w i) (hno i)
    linarith
  have h2 := Nat.mul_le_mul_left (2 ^ D.card) h1
  have h3 := Nat.mul_lt_mul_of_pos_left hN hw
  have h4 := pow_split D (∑ i, w i)
  linarith

theorem sumTo_eq (g : ℕ → ℕ) : ∀ n, sumTo g n = ∑ i ∈ Finset.range n, g i
  | 0 => rfl
  | n+1 => by
    have ih := sumTo_eq g n
    unfold sumTo at ih ⊢
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

variable {B : Boundary} {rows : ℕ → R} {f : ℕ → Option (Vertex ↥(Dᶜ))}

/-- **A tested certificate excludes equality.** -/
theorem not_tight (h : Realizes G D B rows f) {mv : List WMove} {opts : List ℕ}
    {mm : List (ℕ × List ℕ)} {W : ℕ} (hc : check B mv opts mm W = true)
    {β : List ℕ} (hβ : tightOK ⟨B, mv, opts, mm, W⟩ β = true)
    (hs : ∀ G' : Graph ↥(Dᶜ), Bound G') (hu : ∀ G' : Graph ↥(Dᶜ), Sharp G' → Uniform G')
    (hN : count G ≤ 2 ^ (Fintype.card R + 1)) : False := by
  obtain ⟨hopts, hmm, hW, hWpos, hwf, hbud, hok⟩ := check_spec hc
  simp only [tightOK, Bool.and_eq_true, beq_iff_eq] at hβ
  obtain ⟨⟨-, hlen⟩, hβ⟩ := hβ
  have hβ' : ∀ S < 2 ^ B.D.length, tightAt B.k W B.forb opts mm β (tot β) S = true :=
    fun S hS => by simpa using allBelow_spec hβ S hS
  subst hopts hmm
  simp only [budgetOK, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    Nat.ble_eq] at hbud
  have hbud' : ∀ i : Fin mv.length,
      (∀ e ∈ (mv.get i).2, e.1 < e.2 ∧ e.2 < B.D.length) ∧
      ∀ j < B.D.length, (mv.get i).2.countP (fun e => e.1 == j || e.2 == j) ≤
        (B.D.getD j []).length := by
    intro i
    obtain ⟨h1, h2⟩ := hbud _ (List.get_mem _ _)
    exact ⟨h1, fun j hj => h2 j (List.mem_range.mpr hj)⟩
  let M : Fin mv.length → Move G D := fun i => move h hwf (mv.get i).2 (hbud' i).2
  let w : Fin mv.length → ℕ := fun i => (mv.get i).1
  let S : Choice ↥(Dᶜ) → ℕ := fun x => selMask (Sel f x) B.D.length
  have hsum : ∑ i, w i = W := by rw [hW]; exact sum_get_fst mv
  have hforb : ∀ x, OutLegal G D x → forbHit B.forb (S x) = false := by
    intro x hx
    rw [Bool.eq_false_iff]
    intro hf
    unfold forbHit at hf
    rw [List.any_eq_true] at hf
    obtain ⟨e, he, hee⟩ := hf
    have heq : edgeMask e &&& S x = edgeMask e := by simpa using hee
    obtain ⟨b1, b2⟩ := bits_of_edgeMask heq
    exact h.forb e he x hx
      ⟨((testBit_selMask _ _ _).mp b1).2, ((testBit_selMask _ _ _).mp b2).2⟩
  -- the chain of inequalities at an independent outside choice
  have hsurv :
      ∀ x, ∑ i, (if Legal (rewire (M i)) x then w i else 0) ≤ survW (mkMoves mv) (S x) := by
    intro x
    rw [survW_mkMoves]
    have hfin := Fin.sum_univ_fun_getElem mv (fun m =>
      if alive (S x) (m.1, m.2.map edgeMask) then m.1 else 0)
    rw [← hfin]
    apply Finset.sum_le_sum
    intro i _
    have hget : mv.get i = mv[i.1] := List.get_eq_getElem
    by_cases hL : Legal (rewire (M i)) x
    · have hA := alive_of_legal h (es := (mv.get i).2) (fun e he => ((hbud' i).1 e he).1)
        (x := x) (fun a b hab => hL a b (Or.inr hab)) (mv.get i).1
      rw [ite_eq_left hL, ← hget, ite_eq_left hA]
    · rw [ite_eq_right hL]
      exact Nat.zero_le _
  have hmid : ∀ x, OutLegal G D x →
      2 ^ B.k * survW (mkMoves mv) (S x) ≤ countC (mkOpts B) (S x) * W := by
    intro x hx
    have hS := hok _ (selMask_lt (Sel f x) B.D.length)
    simp only [okAt] at hS
    rw [show selMask (Sel f x) B.D.length = S x from rfl, hforb x hx] at hS
    simpa using hS
  have hpt :
      ∀ x, 2 ^ D.card * ∑ i, (if Legal (rewire (M i)) x then w i else 0) ≤ W * ext G D x := by
    intro x
    by_cases hx : OutLegal G D x
    · rw [h.card]
      calc _ ≤ 2 ^ B.k * survW (mkMoves mv) (S x) := Nat.mul_le_mul_left _ (hsurv x)
        _ ≤ countC (mkOpts B) (S x) * W := hmid x hx
        _ ≤ ext G D x * W := Nat.mul_le_mul_right _ (countC_le_ext h hx)
        _ = _ := Nat.mul_comm _ _
    · have hn : ∀ i, ¬ Legal (rewire (M i)) x := fun i hL =>
        hx fun a b e => hL a b (Or.inl e)
      simp [hn]
  have hineq : 2 ^ D.card * ∑ i, w i * count (rewire (M i)) ≤ W * count G := by
    rw [sum_count, count_eq_sum_ext G D, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ => hpt x
  have hw : 0 < ∑ i, w i := by rw [hsum]; exact hWpos
  obtain ⟨i, hi⟩ := exists_sharp w M hw hs (by rw [hsum]; exact hineq) hN
  -- every outside choice is tight
  have heq :
      ∀ x, 2 ^ D.card * ∑ i, (if Legal (rewire (M i)) x then w i else 0) = W * ext G D x := by
    have h1 := low w M hs
    rw [hsum] at h1
    have h2 := Nat.mul_le_mul_left W hN
    have h3 : ∑ x, 2 ^ D.card * ∑ i, (if Legal (rewire (M i)) x then w i else 0) =
        ∑ x, W * ext G D x := by
      apply le_antisymm (Finset.sum_le_sum fun x _ => hpt x)
      rw [← Finset.mul_sum, ← Finset.mul_sum, ← count_eq_sum_ext, ← sum_count]
      exact le_trans h2 h1
    intro x
    exact (Finset.sum_eq_sum_iff_of_le fun x _ => hpt x).mp h3 x (Finset.mem_univ _)
  have hheavy : ∀ x, OutLegal G D x → tot β < 4 * wt β (S x) := by
    intro x hx
    have ht := hβ' _ (selMask_lt (Sel f x) B.D.length)
    rw [show selMask (Sel f x) B.D.length = S x from rfl] at ht
    simp only [tightAt, hforb x hx, Bool.false_or, Bool.or_eq_true, Nat.blt_eq] at ht
    rcases ht with ht | ht
    · exact ht
    · exfalso
      have e := heq x
      have h1 : 2 ^ D.card * ∑ i, (if Legal (rewire (M i)) x then w i else 0) ≤
          2 ^ B.k * survW (mkMoves mv) (S x) := by
        rw [h.card]; exact Nat.mul_le_mul_left _ (hsurv x)
      have h2 := Nat.mul_le_mul_right W (countC_le_ext h hx)
      rw [Nat.mul_comm (ext G D x)] at h2
      change countC (mkOpts B) (S x) * W ≤ _ at h2
      omega
  -- average over the transversals of the rewired graph
  have hwt :
      ∀ x, wt β (S x) = ∑ j ∈ Finset.range B.D.length, if Sel f x j then β.getD j 0 else 0 := by
    intro x
    rw [wt, sumTo_eq, hlen]
    apply Finset.sum_congr rfl
    intro j hj
    have := testBit_selMask (Sel f x) B.D.length j
    by_cases hS : Sel f x j
    · rw [ite_eq_left hS, ite_eq_left (this.mpr ⟨Finset.mem_range.mp hj, hS⟩)]
    · rw [ite_eq_right hS, ite_eq_right fun e => hS (this.mp e).2]
  let L := Finset.univ.filter fun x => Legal (rewire (M i)) x
  have hL : L.card = count (rewire (M i)) := (count_eq_card _).symm
  have h1 : ∑ x ∈ L, (tot β + 1) ≤ ∑ x ∈ L, 4 * wt β (S x) := by
    apply Finset.sum_le_sum
    intro x hx
    exact hheavy x fun a b e => (Finset.mem_filter.mp hx).2 a b (Or.inl e)
  have h2 : ∑ x ∈ L, 4 * wt β (S x) ≤ tot β * L.card := by
    simp only [hwt]
    rw [← Finset.mul_sum, Finset.sum_comm, Finset.mul_sum, tot, sumTo_eq, hlen, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j _
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, ← mul_assoc, mul_comm]
    apply Nat.mul_le_mul_left
    cases hf : f j with
    | none =>
      have : (L.filter fun x => Sel f x j) = ∅ := by
        apply Finset.filter_eq_empty_iff.mpr
        rintro x - ⟨u, hu', -⟩
        rw [hf] at hu'
        cases hu'
      rw [this]
      simp
    | some u =>
      have : (L.filter fun x => Sel f x j) = through (rewire (M i)) u := by
        ext x
        simp only [L, through, Finset.mem_filter, Finset.mem_univ, true_and]
        apply and_congr_right
        intro _
        constructor
        · rintro ⟨v, hv, hx⟩
          rw [hf] at hv
          cases hv
          exact hx
        · intro hx
          exact ⟨u, hf, hx⟩
      rw [this, hu _ hi u, hL]
  rw [Finset.sum_const, smul_eq_mul, mul_comm] at h1
  have hpos : 0 < L.card := by
    rw [hL, hi]
    positivity
  have := le_trans h1 h2
  have h3 := Nat.le_of_mul_le_mul_right this hpos
  omega

end DegreeTwo.Equality
