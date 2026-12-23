module

public import DegreeTwo.Equality.Crit
public import DegreeTwo.Cover.Defs

@[expose] public section

/-!
# Row and label symmetry

`Graph.relabel` renames the labels inside every row. Together with the choice
of which of two rows comes first, this is the group of 1,152 symmetries of a
pair of rows. `canon_induction` reduces a statement about all pairs of rows to
the pairs whose link is one of the listed representatives; the kernel checks
the orbit certificate `allBelow (orbitOK reps H fuel) 16 0`.
-/

noncomputable section
open Classical
namespace DegreeTwo
open DegreeTwo.Cert

variable {R : Type} [Fintype R]

/-- Rename the labels of every row. -/
def Graph.relabel (G : Graph R) (π : R → Equiv.Perm Label) : Graph R where
  adj x y := G.adj (x.1, π x.1 x.2) (y.1, π y.1 y.2)
  symm := by
    intro x y h
    exact G.symm (x := (x.1, π x.1 x.2)) (y := (y.1, π y.1 y.2)) h
  cross := by
    intro x y h
    exact G.cross (x := (x.1, π x.1 x.2)) (y := (y.1, π y.1 y.2)) h
  cap := by
    intro x
    let Φ : Vertex R → Vertex R := fun y => (y.1, π y.1 y.2)
    have hinj : Function.Injective Φ := by
      intro y z h
      rcases y with ⟨y1, y2⟩
      rcases z with ⟨z1, z2⟩
      simp only [Φ, Prod.mk.injEq] at h
      obtain ⟨rfl, h2⟩ := h
      rw [(π y1).injective h2]
    have hsurj : {z | G.adj (Φ x) z} ⊆ Set.range Φ := by
      intro z _
      exact ⟨(z.1, (π z.1).symm z.2), by simp [Φ]⟩
    show (Φ ⁻¹' {z | G.adj (Φ x) z}).ncard ≤ 2
    rw [Set.ncard_preimage_of_injective_subset_range hinj hsurj]
    exact G.cap _

omit [Fintype R] in
@[simp] theorem relabel_adj (G : Graph R) (π : R → Equiv.Perm Label) (x y : Vertex R) :
    (G.relabel π).adj x y ↔ G.adj (x.1, π x.1 x.2) (y.1, π y.1 y.2) := Iff.rfl

theorem count_relabel (G : Graph R) (π : R → Equiv.Perm Label) : count (G.relabel π) = count G := by
  unfold count
  exact Fintype.card_congr (Equiv.subtypeEquiv (Equiv.piCongrRight π) (fun x => Iff.rfl))

theorem bound_relabel (G : Graph R) (π : R → Equiv.Perm Label) : Bound (G.relabel π) ↔ Bound G := by
  unfold Bound
  rw [count_relabel]

/-- A counterexample to the bound with the fewest rows. -/
def MinCex (G : Graph R) : Prop :=
  ¬ Bound G ∧ ∀ m, 1 ≤ m → m < Fintype.card R → BoundAt m

/-- A smallest counterexample is critical. -/
theorem MinCex.crit {G : Graph R} (h : MinCex G) : Crit G := ⟨h.2, Or.inl h.1⟩

theorem MinCex.bigCrit {G : Graph R} (h : MinCex G) : BigCrit G := ⟨h.crit, Or.inl h.1⟩

omit [Fintype R] in
theorem ring_of_relabel {G : Graph R} {π : R → Equiv.Perm Label} (h : Ring (G.relabel π)) :
    Ring G := by
  obtain ⟨σ, p, hσ, ha⟩ := h
  refine ⟨σ, fun i => (π i).symm.trans (p i), hσ, fun i j a b => ?_⟩
  have := ha i j ((π i).symm a) ((π j).symm b)
  simpa using this

theorem Big.relabel {G : Graph R} (h : Big G) (π : R → Equiv.Perm Label) : Big (G.relabel π) :=
  h.imp (fun h hb => h ((bound_relabel G π).mp hb)) id

theorem Crit.relabel {G : Graph R} (h : Crit G) (π : R → Equiv.Perm Label) :
    Crit (G.relabel π) where
  bound := h.bound
  kind := h.kind.imp (fun h hb => h ((bound_relabel G π).mp hb)) <| Or.imp
    (fun ⟨h1, h2, h3⟩ => ⟨by rw [count_relabel]; exact h1, fun hr => h2 (ring_of_relabel hr), h3⟩)
    fun ⟨h1, h2, h3⟩ => ⟨by unfold Equality.Near; rw [count_relabel]; exact h1,
      fun hr => h2 (ring_of_relabel hr), h3⟩

theorem BigCrit.relabel {G : Graph R} (h : BigCrit G) (π : R → Equiv.Perm Label) :
    BigCrit (G.relabel π) := ⟨h.toCrit.relabel π, h.big.relabel π⟩

/-- The conflicts between rows `r` and `s`. -/
def link (G : Graph R) (r s : R) : Finset (Label × Label) :=
  Finset.univ.filter fun p => G.adj (r, p.1) (s, p.2)

omit [Fintype R] in
@[simp] theorem mem_link {G : Graph R} {r s : R} {p : Label × Label} :
    p ∈ link G r s ↔ G.adj (r, p.1) (s, p.2) := by simp [link]

namespace Cover

/-- Coordinate `n` of a link code stands for label `3 - n`. -/
def rev4 (n : ℕ) : Label := ⟨3 - n % 4, by omega⟩

/-- The link between `r` and `s` as a number below `2^16`: bit `4u + v` says that
label `3 - u` of `r` meets label `3 - v` of `s`. -/
def linkCode (G : Graph R) (r s : R) : ℕ :=
  maskUpTo (fun q => decide (G.adj (r, rev4 (q / 4)) (s, rev4 (q % 4)))) 16

theorem maskUpTo_lt (f : ℕ → Bool) (n : ℕ) : maskUpTo f n < 2 ^ n := by
  induction n with
  | zero => simp [maskUpTo]
  | succ n ih =>
    rw [maskUpTo, pow_succ]
    split_ifs <;> omega

theorem testBit_maskUpTo (f : ℕ → Bool) (n q : ℕ) :
    (maskUpTo f n).testBit q = (decide (q < n) && f q) := by
  induction n with
  | zero => simp [maskUpTo]
  | succ n ih =>
    have hlt := maskUpTo_lt f n
    rw [maskUpTo]
    cases hf : f n
    · rw [ite_eq_right (by simp), Nat.add_zero, ih]
      rcases Nat.lt_trichotomy q n with h | h | h
      · simp [h, show q < n + 1 by omega]
      · subst h; simp [hf]
      · simp [show ¬ q < n by omega, show ¬ q < n + 1 by omega]
    · rw [ite_eq_left rfl, Nat.add_comm]
      rcases Nat.lt_trichotomy q n with h | h | h
      · rw [Nat.testBit_two_pow_add_gt h, ih]
        simp [h, show q < n + 1 by omega]
      · subst h
        rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hlt]
        simp [hf]
      · have hlt' : 2 ^ n + maskUpTo f n < 2 ^ q :=
          calc 2 ^ n + maskUpTo f n < 2 ^ (n + 1) := by rw [pow_succ]; omega
            _ ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) h
        rw [Nat.testBit_lt_two_pow hlt']
        simp [show ¬ q < n + 1 by omega]

omit [Fintype R] in
theorem linkCode_lt (G : Graph R) (r s : R) : linkCode G r s < 2 ^ 16 := maskUpTo_lt _ _

omit [Fintype R] in
theorem testBit_linkCode (G : Graph R) (r s : R) {q : ℕ} (hq : q < 16) :
    (linkCode G r s).testBit q = true ↔ G.adj (r, rev4 (q / 4)) (s, rev4 (q % 4)) := by
  rw [linkCode, testBit_maskUpTo]
  simp [hq]

omit [Fintype R] in
/-- A number below `2^16` with the right bits is the link code. -/
theorem linkCode_eq {G : Graph R} {r s : R} {c : ℕ} (hc : c < 2 ^ 16)
    (h : ∀ q < 16, (c.testBit q = true ↔ G.adj (r, rev4 (q / 4)) (s, rev4 (q % 4)))) :
    linkCode G r s = c := by
  apply Nat.eq_of_testBit_eq
  intro q
  by_cases hq : q < 16
  · rw [Bool.eq_iff_iff, testBit_linkCode G r s hq, h q hq]
  · have h16 : 2 ^ 16 ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (linkCode_lt G r s) h16),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hc h16)]

theorem rev4_zero : rev4 0 = 3 := rfl
theorem rev4_one : rev4 1 = 2 := rfl
theorem rev4_two : rev4 2 = 1 := rfl
theorem rev4_three : rev4 3 = 0 := rfl

theorem countP_rev4 (P : Label → Prop) :
    (List.range 4).countP (fun v => decide (P (rev4 v))) = (Finset.univ.filter P).card := by
  rw [Finset.card_filter, Fin.sum_univ_four]
  have e : List.range 4 = [0, 1, 2, 3] := rfl
  rw [e]
  simp only [List.countP_cons, List.countP_nil, rev4_zero, rev4_one, rev4_two, rev4_three]
  by_cases h0 : P 0 <;> by_cases h1 : P 1 <;> by_cases h2 : P 2 <;> by_cases h3 : P 3 <;>
    simp [h0, h1, h2, h3]

theorem card_label_le (G : Graph R) (x : Vertex R) (s : R) :
    (Finset.univ.filter fun b : Label => G.adj x (s, b)).card ≤ 2 := by
  refine le_trans ?_ (OneRow.card_adj_le G x)
  apply Finset.card_le_card_of_injOn (fun b => (s, b))
  · intro b hb
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hb ⊢
    exact hb
  · intro a _ b _ h
    simpa using h

theorem degOK_linkCode (G : Graph R) (r s : R) : degOK (linkCode G r s) = true := by
  unfold degOK
  rw [List.all_eq_true]
  intro u hu
  rw [List.mem_range] at hu
  have hbit : ∀ u v, u < 4 → v < 4 →
      (linkCode G r s).testBit (4 * u + v) = decide (G.adj (r, rev4 u) (s, rev4 v)) := by
    intro u v hu hv
    rw [linkCode, testBit_maskUpTo]
    have h1 : (4 * u + v) / 4 = u := by omega
    have h2 : (4 * u + v) % 4 = v := by omega
    rw [h1, h2, decide_eq_true (show 4 * u + v < 16 by omega), Bool.true_and]
  have e1 : (List.range 4).countP (fun v => (linkCode G r s).testBit (4 * u + v)) =
      (Finset.univ.filter fun b : Label => G.adj (r, rev4 u) (s, b)).card :=
    (List.countP_congr (fun v hv => by rw [hbit u v hu (List.mem_range.mp hv)])).trans
      (countP_rev4 (fun b => G.adj (r, rev4 u) (s, b)))
  have e2 : (List.range 4).countP (fun v => (linkCode G r s).testBit (4 * v + u)) =
      (Finset.univ.filter fun b : Label => G.adj (s, rev4 u) (r, b)).card :=
    (List.countP_congr (fun v hv => by
      rw [hbit v u (List.mem_range.mp hv) hu]
      simp only [decide_eq_true_eq]
      exact ⟨G.symm, G.symm⟩)).trans (countP_rev4 (fun b => G.adj (s, rev4 u) (r, b)))
  rw [e1, e2]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨card_label_le G _ s, card_label_le G _ r⟩

theorem sw_lt {i j x : ℕ} (hi : i < 4) (hj : j < 4) (hx : x < 4) : sw i j x < 4 := by
  unfold sw
  split_ifs <;> assumption

theorem rev4_sw {i j x : ℕ} (hi : i < 4) (hj : j < 4) (hx : x < 4) :
    rev4 (sw i j x) = Equiv.swap (rev4 i) (rev4 j) (rev4 x) := by
  interval_cases i <;> interval_cases j <;> interval_cases x <;> decide

theorem tr_lt (g : ℕ) : (tr.getD g (0, 1)).1 < 4 ∧ (tr.getD g (0, 1)).2 < 4 := by
  rcases Nat.lt_or_ge g 6 with h | h
  · interval_cases g <;> decide
  · have hn : tr[g]? = none :=
      List.getElem?_eq_none_iff.mpr (by simp only [tr, List.length_cons, List.length_nil]; omega)
    rw [List.getD_eq_getElem?_getD, hn]
    decide

omit [Fintype R] in
theorem linkCode_swapRow (G : Graph R) {r s : R} (hrs : r ≠ s) {i j : ℕ} (hi : i < 4) (hj : j < 4) :
    linkCode (G.relabel (Function.update (fun _ => 1) r (Equiv.swap (rev4 i) (rev4 j)))) r s =
      swapRow i j (linkCode G r s) := by
  refine linkCode_eq (c := swapRow i j (linkCode G r s))
    (by unfold swapRow; exact maskUpTo_lt _ _) ?_
  intro q hq
  have hw := sw_lt hi hj (show q / 4 < 4 by omega)
  have e1 : (4 * sw i j (q / 4) + q % 4) / 4 = sw i j (q / 4) := by omega
  have e2 : (4 * sw i j (q / 4) + q % 4) % 4 = q % 4 := by omega
  rw [swapRow, testBit_maskUpTo, decide_eq_true hq, Bool.true_and,
    testBit_linkCode G r s (by omega), e1, e2, rev4_sw hi hj (by omega), relabel_adj]
  simp only [Function.update_self, Function.update_of_ne hrs.symm, Equiv.Perm.one_apply]

omit [Fintype R] in
theorem linkCode_swapCol (G : Graph R) {r s : R} (hrs : r ≠ s) {i j : ℕ} (hi : i < 4) (hj : j < 4) :
    linkCode (G.relabel (Function.update (fun _ => 1) s (Equiv.swap (rev4 i) (rev4 j)))) r s =
      swapCol i j (linkCode G r s) := by
  refine linkCode_eq (c := swapCol i j (linkCode G r s))
    (by unfold swapCol; exact maskUpTo_lt _ _) ?_
  intro q hq
  have hw := sw_lt hi hj (show q % 4 < 4 by omega)
  have e1 : (4 * (q / 4) + sw i j (q % 4)) / 4 = q / 4 := by omega
  have e2 : (4 * (q / 4) + sw i j (q % 4)) % 4 = sw i j (q % 4) := by omega
  rw [swapCol, testBit_maskUpTo, decide_eq_true hq, Bool.true_and,
    testBit_linkCode G r s (by omega), e1, e2, rev4_sw hi hj (by omega), relabel_adj]
  simp only [Function.update_self, Function.update_of_ne hrs, Equiv.Perm.one_apply]

omit [Fintype R] in
theorem linkCode_transp (G : Graph R) (r s : R) : linkCode G s r = transp (linkCode G r s) := by
  refine linkCode_eq (c := transp (linkCode G r s)) (by unfold transp; exact maskUpTo_lt _ _) ?_
  intro q hq
  have e1 : (4 * (q % 4) + q / 4) / 4 = q % 4 := by omega
  have e2 : (4 * (q % 4) + q / 4) % 4 = q / 4 := by omega
  rw [transp, testBit_maskUpTo, decide_eq_true hq, Bool.true_and,
    testBit_linkCode G r s (by omega), e1, e2]
  exact ⟨G.symm, G.symm⟩

omit [Fintype R] in
/-- Each generator is realized by relabeling one of the two rows, or by exchanging them. -/
theorem linkCode_gen (G : Graph R) {r s : R} (hrs : r ≠ s) (g : ℕ) :
    (∃ π : R → Equiv.Perm Label, linkCode (G.relabel π) r s = gen g (linkCode G r s)) ∨
    linkCode G s r = gen g (linkCode G r s) := by
  obtain ⟨hi, hj⟩ := tr_lt g
  obtain ⟨hi', hj'⟩ := tr_lt (g - 6)
  simp only [gen, force_eq]
  split_ifs with h6 h12
  · exact Or.inl ⟨_, linkCode_swapRow G hrs hi hj⟩
  · exact Or.inl ⟨_, linkCode_swapCol G hrs hi' hj'⟩
  · exact Or.inr (linkCode_transp G r s)

/-- **Symmetry reduction.** A property of ordered pairs of distinct rows that is
invariant under relabeling and under exchanging the two rows holds for all pairs
once it holds for the pairs whose link code is a listed representative. -/
theorem canon_induction {reps : List ℕ} {H fuel : ℕ}
    (hall : allBelow (orbitOK reps H fuel) 16 0 = true)
    (Q : Graph R → R → R → Prop)
    (hrel : ∀ G π r s, Q (G.relabel π) r s → Q G r s)
    (hswap : ∀ G r s, Q G s r → Q G r s)
    (hbase : ∀ G r s, r ≠ s → linkCode G r s ∈ reps → Q G r s) :
    ∀ G r s, r ≠ s → Q G r s := by
  have step : ∀ f (G : Graph R) r s, r ≠ s → follow reps H f (linkCode G r s) = true → Q G r s := by
    intro f
    induction f with
    | zero =>
      intro G r s hrs h
      simp only [follow] at h
      exact hbase G r s hrs (by simpa using h)
    | succ f ih =>
      intro G r s hrs h
      simp only [follow, force_eq, Bool.or_eq_true] at h
      rcases h with h | h
      · exact hbase G r s hrs (by simpa using h)
      · rcases linkCode_gen G hrs (hintOf H (linkCode G r s)) with ⟨π, hπ⟩ | hsw
        · rw [← hπ] at h
          exact hrel G π r s (ih (G.relabel π) r s hrs h)
        · rw [← hsw] at h
          exact hswap G r s (ih G s r (Ne.symm hrs) h)
  intro G r s hrs
  have h := allBelow_spec hall (linkCode G r s) (linkCode_lt G r s)
  simp only [orbitOK, force_eq, Nat.zero_add, degOK_linkCode, Bool.not_true, Bool.false_or] at h
  exact step fuel G r s hrs h

/-- The first row is `r`, every other index is `s`. -/
def rows2 (r s : R) : ℕ → R := fun i => if i = 0 then r else s

omit [Fintype R] in
/-- Bits of the link code in terms of the eight labels of the two rows. -/
theorem codeBit_linkCode (G : Graph R) {r s : R} (_hrs : r ≠ s) {a b : ℕ} (ha : a < 8)
    (hb : b < 8) :
    codeBit (linkCode G r s) a b = true ↔ G.adj (lab (rows2 r s) a) (lab (rows2 r s) b) := by
  have hr : ∀ a, a < 4 → (lab (rows2 r s) a).1 = r := by
    intro a ha
    show rows2 r s (a / 4) = r
    simp [rows2, show a / 4 = 0 by omega]
  have hs : ∀ a, 4 ≤ a → a < 8 → (lab (rows2 r s) a).1 = s := by
    intro a ha ha8
    show rows2 r s (a / 4) = s
    simp [rows2, show a / 4 = 1 by omega]
  have key : ∀ a b, a < 4 → 4 ≤ b → b < 8 →
      ((linkCode G r s).testBit (4 * (3 - a) + (7 - b)) = true ↔
        G.adj (lab (rows2 r s) a) (lab (rows2 r s) b)) := by
    intro a b ha hb hb8
    rw [testBit_linkCode G r s (by omega)]
    have e1 : (4 * (3 - a) + (7 - b)) / 4 = 3 - a := by omega
    have e2 : (4 * (3 - a) + (7 - b)) % 4 = 7 - b := by omega
    have la : lab (rows2 r s) a = (r, rev4 (3 - a)) := by
      refine Prod.ext (hr a ha) (Fin.ext ?_)
      show a % 4 = 3 - (3 - a) % 4
      omega
    have lb : lab (rows2 r s) b = (s, rev4 (7 - b)) := by
      refine Prod.ext (hs b hb hb8) (Fin.ext ?_)
      show b % 4 = 3 - (7 - b) % 4
      omega
    rw [e1, e2, la, lb]
  by_cases ha4 : a < 4 <;> by_cases hb4 : b < 4
  · have hf : codeBit (linkCode G r s) a b = false := by
      simp [codeBit, show ¬ 4 ≤ b by omega, show ¬ 4 ≤ a by omega]
    rw [hf]
    simp only [Bool.false_eq_true, false_iff]
    intro h
    exact G.cross h ((hr a ha4).trans (hr b hb4).symm)
  · have ht : codeBit (linkCode G r s) a b =
        (linkCode G r s).testBit (4 * (3 - a) + (7 - b)) := by
      simp [codeBit, ha4, hb4, show 4 ≤ b by omega, hb]
    rw [ht]
    exact key a b ha4 (by omega) hb
  · have ht : codeBit (linkCode G r s) a b =
        (linkCode G r s).testBit (4 * (3 - b) + (7 - a)) := by
      simp [codeBit, ha4, hb4, show 4 ≤ a by omega, ha]
    rw [ht, key b a hb4 (by omega) ha]
    exact ⟨G.symm, G.symm⟩
  · have hf : codeBit (linkCode G r s) a b = false := by
      simp [codeBit, ha4, hb4]
    rw [hf]
    simp only [Bool.false_eq_true, false_iff]
    intro h
    exact G.cross h ((hs a (by omega) ha).trans (hs b (by omega) hb).symm)

omit [Fintype R] in
/-- A representative's edge list describes every graph with its link code. -/
theorem inE_of_rep {G : Graph R} {r s : R} (hrs : r ≠ s) {c : ℕ} {E : List (ℕ × ℕ)}
    (hrep : repOK c E = true) (hc : linkCode G r s = c) {a b : ℕ} (ha : a < 8) (hb : b < 8) :
    inE E a b = true ↔ G.adj (lab (rows2 r s) a) (lab (rows2 r s) b) := by
  have h := hrep
  simp only [repOK, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  rw [h a ha b hb, ← hc]
  exact codeBit_linkCode G hrs ha hb

end Cover
end DegreeTwo
