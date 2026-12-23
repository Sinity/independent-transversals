module

public import DegreeTwo.Equality.Insert
public import DegreeTwo.Equality.Strict
public import DegreeTwo.OneRow

@[expose] public section

/-!
# Critical graphs

`Crit G` holds for a smallest counterexample to the bound, for a smallest graph which attains the
bound without being a ring, and, from thirteen rows on, for a smallest graph which exceeds the bound
by a factor below `1 + 2 ^ (-13)` without being a ring. It gives the three facts used by the
structural reductions: the one-row restriction (`Crit.one_row`), the exclusion of tested
certificates (`Crit.cert`), and, from eleven rows on, the exclusion of every deletion of two rows
(`Crit.pair`). The counting arguments use that `G` is `Stable`: deleting one or two rows loses at most a factor `2` for each.
-/

noncomputable section
open Classical
namespace DegreeTwo
open DegreeTwo.Delete DegreeTwo.Cert
namespace Equality

/-- Graphs with `m` rows attaining the bound have uniform marginals, and are rings if `m ≥ 3`. -/
def EqAt (m : ℕ) : Prop :=
  ∀ (R : Type) [Fintype R] (G : Graph R), Fintype.card R = m → Sharp G →
    Uniform G ∧ (3 ≤ m → Ring G)

/-- Graphs with `m` rows close to the bound are rings. -/
def GapAt (m : ℕ) : Prop :=
  ∀ (R : Type) [Fintype R] (G : Graph R), Fintype.card R = m → Near G → Ring G

variable {R : Type} [Fintype R]

/-- Two pairs of labels joined by all four conflicts violate the one-row restriction. -/
theorem no_square {G : Graph R} {r s : R} (h : AllowedDonors G r) {a a' b b' : Label}
    (ha : a ≠ a') (hb : b ≠ b') (h1 : G.adj (r, a) (s, b)) (h2 : G.adj (r, a) (s, b'))
    (h3 : G.adj (r, a') (s, b)) (h4 : G.adj (r, a') (s, b')) : False := by
  have key : ∀ e, G.adj (r, a) (s, e) → G.adj (r, a') (s, e) → hits G r (s, e) = {a, a'} := by
    intro e e1 e2
    ext c
    simp only [hits, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro e3
      rcases nbr_cases G (G.symm e1) (G.symm e2) (fun h => ha (congrArg Prod.snd h)) e3 with h | h
      · exact .inl (congrArg Prod.snd h)
      · exact .inr (congrArg Prod.snd h)
    · rintro (rfl | rfl)
      · exact G.symm e1
      · exact G.symm e2
  have hd : ∀ e, G.adj (r, a) (s, e) → G.adj (r, a') (s, e) → (s, e) ∈ donors G r := by
    intro e e1 e2
    simp only [donors, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [key e e1 e2, Finset.card_pair ha]
  rcases h with h | ⟨-, h, -⟩
  · have := hd b h1 h3
    rw [h] at this
    exact absurd this (Finset.notMem_empty _)
  · have := h (Finset.mem_coe.mpr (hd b h1 h3)) (Finset.mem_coe.mpr (hd b' h2 h4))
      ((key b h1 h3).trans (key b' h2 h4).symm)
    exact hb (congrArg Prod.snd this)

/-- If the rewired graph is a ring, every link of the ring has a new conflict. -/
theorem new_link {G : Graph R} (hall : ∀ r, AllowedDonors G r) {D : Finset R} (M : Move G D)
    {σ : Equiv.Perm ↥(Dᶜ)} {p : ↥(Dᶜ) → (Label ≃ Bool × Fin 2)} (ha : RingAdj (rewire M) σ p)
    (i : ↥(Dᶜ)) :
    ∃ a b, (p i a).1 = true ∧ (p (σ i) b).1 = false ∧ M.add (i, a) (σ i, b) := by
  by_contra hno
  push Not at hno
  have hold : ∀ a b, (p i a).1 = true → (p (σ i) b).1 = false →
      G.adj (i.val, a) ((σ i).val, b) := by
    intro a b h1 h2
    have h := (ha i (σ i) a b).mpr (.inl ⟨rfl, h1, h2⟩)
    rcases h with h | h
    · exact h
    · exact (hno a b h1 h2 h).elim
  have hne : ∀ (j : ↥(Dᶜ)) (d : Bool), (p j).symm (d, 0) ≠ (p j).symm (d, 1) := by
    intro j d h
    have := (p j).symm.injective h
    simp at this
  exact no_square (hall i.val) (hne i true) (hne (σ i) false)
    (hold _ _ (by simp) (by simp)) (hold _ _ (by simp) (by simp))
    (hold _ _ (by simp) (by simp)) (hold _ _ (by simp) (by simp))

/-- So a list of pairs of indices that rewires `G` to a ring has a pair for every remaining row. -/
theorem card_le_of_ring {G : Graph R} (hall : ∀ r, AllowedDonors G r) {D : Finset R}
    {M : Move G D} {f : ℕ → Option (Vertex ↥(Dᶜ))} {es : List (ℕ × ℕ)}
    (hM : M.add = addRel f es) (hr : Ring (rewire M)) : Fintype.card ↥(Dᶜ) ≤ es.length := by
  obtain ⟨σ, p, -, ha⟩ := hr
  choose a b h1 h2 h3 using new_link hall M ha
  rw [hM] at h3
  choose _ e he hf using h3
  -- the first end of a new conflict is never the second end of another
  have key : ∀ i j, (i, a i) ≠ (σ j, b j) := by
    intro i j h
    obtain ⟨e1, e2⟩ := Prod.mk.inj h
    have := h2 j
    rw [← e1, ← e2, h1 i] at this
    cases this
  have hinj : Function.Injective e := by
    intro i j hij
    have hi := hf i
    have hj := hf j
    rw [← hij] at hj
    rcases hi with ⟨u, v⟩ | ⟨u, v⟩ <;> rcases hj with ⟨u', v'⟩ | ⟨u', v'⟩
    · exact congrArg Prod.fst (Option.some.inj (u.symm.trans u'))
    · exact (key i j (Option.some.inj (u.symm.trans u'))).elim
    · exact (key i j (Option.some.inj (v.symm.trans v'))).elim
    · exact congrArg Prod.fst (Option.some.inj (v.symm.trans v'))
  calc Fintype.card ↥(Dᶜ) ≤ es.toFinset.card :=
        Finset.card_le_card_of_injOn e (fun i _ => by simpa using he i) hinj.injOn
    _ ≤ es.length := List.toFinset_card_le es

/-- **Two deleted rows.** From eleven rows on, the graph left after deleting two rows and rewiring
is not a ring: each of its nine or more links needs a new conflict, with two new incidences. -/
theorem no_ring_pair {G : Graph R} (hall : ∀ r, AllowedDonors G r) {D : Finset R}
    (hD : D.card = 2) (hn : 11 ≤ Fintype.card R) (M : Move G D) (hr : Ring (rewire M)) : False := by
  obtain ⟨σ, p, hσ, ha⟩ := hr
  have hlink := new_link hall M ha
  have hpos : ∀ x y, M.add x y → 1 ≤ deg M.add x := by
    intro x y h
    have := Finset.single_le_sum (f := fun y => if M.add x y then 1 else 0)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ y)
    simp only [h, ite_true] at this
    exact this
  have hrow : ∀ i, 2 ≤ ∑ a : Label, deg M.add (i, a) := by
    intro i
    obtain ⟨a, _, h1, _, h2⟩ := hlink i
    obtain ⟨j, rfl⟩ := σ.surjective i
    obtain ⟨_, b, _, h3, h4⟩ := hlink j
    have hab : a ≠ b := by
      rintro rfl
      rw [h1] at h3
      cases h3
    have h5 := hpos _ _ h2
    have h6 := hpos _ _ (M.symm h4)
    calc 2 ≤ ∑ c ∈ {a, b}, deg M.add (σ j, c) := by rw [Finset.sum_pair hab]; omega
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have h1 := move_budget M
  rw [Fintype.sum_prod_type, hD] at h1
  have h2 := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset ↥(Dᶜ))) => hrow i
  rw [Finset.sum_const, Finset.card_univ, card_compl', hD, smul_eq_mul] at h2
  omega

end Equality
open Equality

variable {R : Type} [Fintype R]

/-- A smallest counterexample, or a smallest graph attaining the bound, or close to it, which is not
a ring. -/
structure Crit (G : Graph R) : Prop where
  bound : ∀ m, 1 ≤ m → m < Fintype.card R → BoundAt m
  kind : ¬ Bound G ∨ (count G ≤ 2 ^ (Fintype.card R + 1) ∧ ¬ Ring G ∧ 4 ≤ Fintype.card R ∧
    ∀ m, 1 ≤ m → m < Fintype.card R → EqAt m) ∨
    (Near G ∧ ¬ Ring G ∧ 13 ≤ Fintype.card R ∧ ∀ m, 3 ≤ m → m < Fintype.card R → GapAt m)

variable {G : Graph R}

theorem Crit.compl_bound (h : Crit G) (D : Finset R) (h1 : 1 ≤ D.card)
    (h2 : D.card < Fintype.card R) : ∀ G' : Graph ↥(Dᶜ), Bound G' := by
  intro G'
  have hc := card_compl' D
  exact h.bound (Fintype.card R - D.card) (by omega) (by omega) _ G' hc

theorem Crit.four (h : Crit G) (r : R) : 4 ≤ Fintype.card R := by
  rcases h.kind with h | h | h
  · have h1 : 1 ≤ Fintype.card R := Fintype.card_pos_iff.mpr ⟨r⟩
    by_contra h4
    exact h (bound_small G h1 (by omega))
  · exact h.2.2.1
  · omega

theorem Crit.near (h : Crit G) : Near G := by
  rcases h.kind with h | h | h
  · unfold Bound at h
    exact near_of_le (by omega)
  · exact near_of_le h.1
  · exact h.1

/-- In the third case, a rewiring close to the bound is a ring. -/
theorem ring_of_near {D : Finset R} (hE : ∀ m, 3 ≤ m → m < Fintype.card R → GapAt m)
    (h1 : 1 ≤ D.card) (h2 : D.card + 3 ≤ Fintype.card R) {G' : Graph ↥(Dᶜ)} (h : Near G') :
    Ring G' :=
  hE (Fintype.card R - D.card) (by omega) (by omega) _ G' (card_compl' D) h

/-- The one-row restriction in abstract form, for every slot order. -/
theorem Crit.one_row (h : Crit G) (κ : Vertex R → ℕ) (r : R) :
    Cert.OneRow.allowedAbs (OneRow.pairing κ G r) = true := by
  have h4 := h.four r
  have hs := h.compl_bound {r} (by rw [Finset.card_singleton])
    (by rw [Finset.card_singleton]; omega)
  by_cases hG : Bound G
  swap
  · exact one_row_abs κ G r hs hG
  by_contra hA
  have hA' : Cert.OneRow.allowedAbs (OneRow.pairing κ G r) = false := by simpa using hA
  have hleaf := OneRow.leaf_pairing (κ := κ) (G := G) (r := r)
  simp only [Cert.OneRow.leaf, hA', Bool.false_or] at hleaf
  split at hleaf
  · obtain ⟨M, -, hM⟩ := sound OneRow.realizes hleaf
    obtain ⟨-, -, hW, hWpos, -, -, -⟩ := check_spec hleaf
    rw [hW, ← sum_get_fst] at hM hWpos
    have hc := card_compl' ({r} : Finset R)
    rw [Finset.card_singleton] at hc
    obtain ⟨o⟩ : Nonempty ↥(({r} : Finset R)ᶜ) := Fintype.card_pos_iff.mp (by omega)
    have hk : (Cert.OneRow.toB (OneRow.pairing κ G r)).k = ({r} : Finset R).card :=
      (Finset.card_singleton r).symm
    rw [hk] at hM
    rcases h.kind with hG' | ⟨hN, hR, -, hE⟩ | ⟨hN, hR, h13, hE⟩
    · exact hG' hG
    · obtain ⟨i, hi⟩ := exists_sharp _ M hWpos hs hM hN
      obtain ⟨σ, p, hσ, ha⟩ :=
        (hE (Fintype.card R - 1) (by omega) (by omega) _ _ hc hi).2 (by omega)
      exact hR (ring_of_delete hσ ha o (fun x y e => Or.inl e) hN)
    · obtain ⟨i, hi⟩ := exists_near _ M hWpos hM hN
      obtain ⟨σ, p, hσ, ha⟩ := ring_of_near hE (by simp) (by rw [Finset.card_singleton]; omega) hi
      exact hR (ring_of_delete_lt hσ ha o (fun x y e => Or.inl e) (hN.lt_add (by omega)))
  · cases hleaf

theorem Crit.allowed (h : Crit G) (r : R) : AllowedDonors G r :=
  OneRow.allowed_of_abs (h.one_row (fun _ => 0) r)

/-- A certificate that passes the checker and the tightness test does not occur. -/
theorem Crit.cert (h : Crit G) {D : Finset R} {B : Boundary} {rows : ℕ → R}
    {f : ℕ → Option (Vertex ↥(Dᶜ))} (hR : Realizes G D B rows f) {mv : List WMove}
    {opts : List ℕ} {mm : List (ℕ × List ℕ)} {W : ℕ} (hc : check B mv opts mm W = true)
    (h1 : 1 ≤ B.k) (h2 : B.k < Fintype.card R) (ht : Tightened ⟨B, mv, opts, mm, W⟩) : False := by
  have hD := hR.card
  have hs := h.compl_bound D (by omega) (by omega)
  rcases h.kind with hG | ⟨hN, -, -, hE⟩ | ⟨hN, -, h13, hE⟩
  · exact hG (bound_of_cert hR hc hs)
  · obtain ⟨β, hβ⟩ := ht
    have hcc := card_compl' D
    exact not_tight hR hc hβ hs
      (fun G' hG' => (hE (Fintype.card R - D.card) (by omega) (by omega) _ G' hcc hG').1) hN
  · obtain ⟨β, hβ⟩ := ht
    simp only [tightOK, Bool.and_eq_true, List.all_eq_true, Nat.ble_eq] at hβ
    obtain ⟨M, hadd, hM⟩ := sound hR hc
    obtain ⟨-, -, hW, hWpos, -, -, -⟩ := check_spec hc
    rw [hW, ← sum_get_fst] at hM hWpos
    rw [← hR.card] at hM
    obtain ⟨i, hi⟩ := exists_near _ M hWpos hM hN
    have hk3 := hβ.1.1.1
    have hshort := hβ.1.1.2 _ (List.get_mem mv i)
    have hk := hR.card
    have h3 := card_le_of_ring h.allowed (hadd i) (ring_of_near hE (by omega) (by omega) hi)
    rw [card_compl'] at h3
    omega

/-- `G` is a counterexample or has at least eleven rows. -/
def Big (G : Graph R) : Prop := ¬ Bound G ∨ 11 ≤ Fintype.card R

/-- No deletion inequality holds for two rows. -/
theorem Crit.pair (h : Crit G) (hb : Big G) {D : Finset R} (hD : D.card = 2) {ι : Type}
    [Fintype ι] (w : ι → ℕ) (M : ι → Move G D) (hw : 0 < ∑ i, w i)
    (hM : 2 ^ D.card * ∑ i, w i * count (rewire (M i)) ≤ (∑ i, w i) * count G) : False := by
  have h4 : 4 ≤ Fintype.card R := by
    obtain ⟨r, -⟩ := Finset.card_pos.mp (by omega : 0 < D.card)
    exact h.four r
  have hs := h.compl_bound D (by omega) (by omega)
  by_cases hG : Bound G
  · have h11 : 11 ≤ Fintype.card R := hb.resolve_left (not_not.mpr hG)
    rcases h.kind with hG' | ⟨hN, -, -, hE⟩ | ⟨hN, -, -, hE⟩
    · exact hG' hG
    swap
    · obtain ⟨i, hi⟩ := exists_near w M hw hM hN
      exact no_ring_pair h.allowed hD h11 (M i) (ring_of_near hE (by omega) (by omega) hi)
    obtain ⟨i, hi⟩ := exists_sharp w M hw hs hM hN
    have hcc := card_compl' D
    exact no_ring_pair h.allowed hD h11 (M i)
      ((hE (Fintype.card R - D.card) (by omega) (by omega) _ _ hcc hi).2 (by omega))
  · exact hG (bound_of_ineq w M hw hs hM)

/-- Deleting one or two rows and rewiring loses at most a factor `2` for each row. -/
def Stable (G : Graph R) : Prop :=
  ∀ D : Finset R, D.Nonempty → D.card ≤ 2 → D.card < Fintype.card R → ∀ M : Move G D,
    count G ≤ 2 ^ D.card * count (rewire M)

theorem stable_of_bound (hb : ∀ m, 1 ≤ m → m < Fintype.card R → BoundAt m)
    (hN : count G ≤ 2 ^ (Fintype.card R + 1)) : Stable G := by
  intro D hD0 _ hD M
  have hpos := hD0.card_pos
  have h1 : Bound (rewire M) := hb _ (by omega) (by omega) _ _ (card_compl' D)
  have h2 := Nat.mul_le_mul_left (2 ^ D.card) h1
  have h3 := pow_split D 1
  rw [one_mul, one_mul] at h3
  omega

theorem Crit.stable (h : Crit G) : Stable G := by
  rcases h.kind with hG | ⟨hN, -⟩ | ⟨hN, hR, h13, hE⟩
  · unfold Bound at hG
    exact stable_of_bound h.bound (by omega)
  · exact stable_of_bound h.bound hN
  intro D hD0 h2 hD M
  have hpos := hD0.card_pos
  by_contra hlt
  obtain ⟨-, hi⟩ := exists_near (ι := Unit) (fun _ => 1) (fun _ => M) (by simp)
    (by simpa using (not_le.mp hlt).le) hN
  have hr : Ring (rewire M) := ring_of_near hE hpos (by omega) hi
  obtain h1 | h1 : D.card = 1 ∨ D.card = 2 := by omega
  · obtain ⟨r, rfl⟩ := Finset.card_eq_one.mp h1
    have hc := card_compl' ({r} : Finset R)
    obtain ⟨o⟩ : Nonempty ↥(({r} : Finset R)ᶜ) := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨σ, p, hσ, ha⟩ := hr
    exact hR (ring_of_delete_lt hσ ha o (fun x y e => Or.inl e) (hN.lt_add (by omega)))
  · exact no_ring_pair h.allowed h1 (by omega) M hr

/-- `Crit.pair` for a certificate accepted by the checker. -/
theorem Crit.cert_pair (h : Crit G) (hb : Big G) {D : Finset R} {B : Boundary} {rows : ℕ → R}
    {f : ℕ → Option (Vertex ↥(Dᶜ))} (hR : Realizes G D B rows f) {mv : List WMove}
    {opts : List ℕ} {mm : List (ℕ × List ℕ)} {W : ℕ} (hc : check B mv opts mm W = true)
    (hk : B.k = 2) : False := by
  obtain ⟨M, -, hM⟩ := sound hR hc
  obtain ⟨-, -, hW, hWpos, -, -, -⟩ := check_spec hc
  rw [hW, ← sum_get_fst] at hM hWpos
  rw [← hR.card] at hM
  exact h.pair hb (hR.card.trans hk) _ M hWpos hM

/-- A critical graph which is a counterexample or has at least eleven rows. -/
structure BigCrit (G : Graph R) : Prop extends Crit G where
  big : Big G

end DegreeTwo
