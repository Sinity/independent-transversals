module

public import SevenRows.Soundness
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounds for deletion weights from certificates with colored rows

The part on tables is adapted from `FewRows.PatternBound`.

* `ConflictGraph.deletion`: the probability that independent draws from all rows but one have no
  conflict.
* `ConflictGraph.sum_deletion`: a combination of the free patterns with one row left out, with
  coefficients that depend only on the color of this row, gives the same combination of the deletion
  probabilities.
* `PatternTables.nonneg_sum`: what the kernel computations prove for one conflict graph.
-/

@[expose] public section

open Finset

namespace SevenRows

variable {V : Type*} [Fintype V] {n : ℕ} [NeZero n] (G : ConflictGraph V (Fin n))

/-! ### Multiples of single keys -/

/-- The sum of the multiples for the table number `s`. -/
noncomputable def extraPart (K s : ℕ) (l : List Extra) : ℝ :=
  (l.map fun e ↦ if e.sel = s then ((e.p : ℝ) - e.q) * G.keyMean K e.key else 0).sum

/-- A bound for the sum of the coefficients. -/
def extraLoad (l : List Extra) : ℕ := (l.map fun e ↦ e.p + e.q).sum

lemma addKeys_represents {F : Format} {R : Table ℕ} {K s : ℕ} {l : List Extra} {A A' : Table ℕ}
    {b : ℕ} {x : ℝ} (h : Represents F.bits F.window (G.keyMean K) R A b x)
    (hA : F.addKeys R s l A = some A') :
    Represents F.bits F.window (G.keyMean K) R A' (b + extraLoad l) (x + extraPart G K s l) := by
  induction l generalizing A b x with
  | nil =>
    obtain rfl := Option.some_inj.mp hA
    simpa [extraLoad, extraPart] using h
  | cons e l ih =>
    obtain ⟨A₁, h1, h2⟩ := andThen_eq_some hA
    have next : Represents F.bits F.window (G.keyMean K) R A₁ (b + (e.p + e.q))
        (x + if e.sel = s then ((e.p : ℝ) - e.q) * G.keyMean K e.key else 0) := by
      cases hs : Nat.beq e.sel s
      · rw [hs] at h1
        obtain rfl := Option.some_inj.mp h1
        have ne : ¬ e.sel = s := fun h ↦ by rw [h, Nat.beq_refl] at hs; cases hs
        rw [ite_eq_right ne, add_zero]
        exact h.mono (Nat.le_add_right _ _)
      · rw [hs, Bool.cond_true] at h1
        rw [ite_eq_left (Nat.eq_of_beq_eq_true hs)]
        exact h.put h1
    have := ih next h2
    simpa only [extraLoad, extraPart, List.map_cons, List.sum_cons, add_assoc] using this

lemma sum_extraPart {K S : ℕ} {l : List Extra} (hl : ∀ e ∈ l, e.sel < S) :
    ∑ s ∈ range S, extraPart G K s l =
      (l.map fun e ↦ ((e.p : ℝ) - e.q) * G.keyMean K e.key).sum := by
  induction l with
  | nil => simp [extraPart]
  | cons e l ih =>
    have h (s : ℕ) : extraPart G K s (e :: l) = (if e.sel = s then
      ((e.p : ℝ) - e.q) * G.keyMean K e.key else 0) + extraPart G K s l := rfl
    simp only [h, sum_add_distrib]
    rw [sum_ite_eq, ite_eq_left (mem_range.mpr (hl e List.mem_cons_self)),
      ih fun e he ↦ hl e (.tail _ he), List.map_cons, List.sum_cons]

/-! ### Special keys -/

omit [NeZero n] in
lemma ConflictGraph.mean_const {K : ℕ} (ρ : Fin K → Fin n) (a : ℝ) :
    G.mean ρ (fun _ ↦ a) = #G.perms * a := by
  have (π : Equiv.Perm (Fin n)) : ∑ y, G.drawProb ρ π y = 1 := by
    have := prod_univ_sum (fun _ : Fin K ↦ (univ : Finset V)) fun p v ↦ G.prob (π (ρ p)) v
    simp only [G.sum_prob, prod_const_one, Fintype.piFinset_univ] at this
    exact this.symm
  simp only [mean, ← sum_mul, this, one_mul, sum_const, nsmul_eq_mul]

/-- All labels in one row are free of conflicts. -/
lemma ConflictGraph.keyMean_zero (K : ℕ) (loop : ∀ u v, G.row u = G.row v → G.c u v = 0) :
    G.keyMean K 0 = #G.perms := by
  have : G.keyMean K 0 = G.mean (rowsFn n K 0) fun _ ↦ 1 := by
    unfold keyMean patternMean
    rw [Nat.zero_shiftRight, Nat.zero_shiftRight]
    refine G.mean_congr _ fun π y hy ↦ ?_
    have h (i j : Fin K) : G.c (y i) (y j) = 0 := loop _ _ <| by
      rw [hy, hy]; simp [rowsFn, octal]
    simp [indicator, factor, h]
  rw [this, mean_const, mul_one]

/-- The probability that independent draws from all rows but `r` have no conflict. -/
noncomputable def ConflictGraph.deletion {n : ℕ} (G : ConflictGraph V (Fin (n + 1)))
    (r : Fin (n + 1)) : ℝ :=
  ∑ y : Fin n → V, (∏ p, G.prob (r.succAbove p) (y p)) * G.indicator (fun _ _ ↦ False) y

/-- All labels lie in the rows other than `r`, in their order, without conflicts and factor. -/
def IsFreeKey (n r key : ℕ) : Bool :=
  (Nat.beq (Nat.mod key (2 ^ 48)) 0 && Nat.beq (Nat.shiftRight key 72) 0) &&
    allBelow n fun p ↦ Nat.beq (octal (Nat.shiftRight key 48) p) (cond (Nat.blt p r) p (p + 1))

/-- The free pattern without row `r` has the sum of the deletion probabilities of the images. -/
lemma ConflictGraph.keyMean_free {n : ℕ} (G : ConflictGraph V (Fin (n + 1))) (hn : n ≤ 7)
    (r : Fin (n + 1)) {key : ℕ} (h : IsFreeKey n r key = true) :
    G.keyMean n key = ∑ π ∈ G.perms, G.deletion (π r) := by
  simp only [IsFreeKey, Bool.and_eq_true, allBelow_iff, Nat.beq_eq] at h
  obtain ⟨⟨low, high⟩, rows⟩ := h
  have hrows : rowsFn (n + 1) n (key >>> 48) = r.succAbove := by
    ext p
    have := rows p p.2
    change octal (key >>> 48) p % (n + 1) = _
    change octal (key >>> 48) p = _ at this
    rw [this]
    by_cases hp : p.castSucc < r
    · have hb : Nat.blt p r = true := Nat.ble_eq_true_of_le hp
      rw [Fin.succAbove_of_castSucc_lt _ _ hp, hb, Bool.cond_true, Fin.val_castSucc]
      exact Nat.mod_eq_of_lt (by omega)
    · have hb : Nat.blt p r = false :=
        Bool.eq_false_iff.mpr fun h ↦ hp (Nat.le_of_ble_eq_true h)
      rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp hp), hb, Bool.cond_false, Fin.val_succ]
      exact Nat.mod_eq_of_lt (by omega)
  have bit (i j : Fin n) (hij : i < j) : ¬ key.testBit (8 * i + j) = true := by
    have := Nat.testBit_mod_two_pow key 48 (8 * i + j)
    change key % 2 ^ 48 = 0 at low
    rw [low, Nat.zero_testBit] at this
    have hb : 8 * i.val + j < 48 := by have := i.2; have := j.2; omega
    simpa [hb] using this.symm
  change key >>> 72 = 0 at high
  unfold keyMean patternMean mean
  rw [hrows, high]
  refine sum_congr rfl fun π _ ↦ ?_
  -- the two orders of the rows other than `π r`
  let e : Equiv.Perm (Fin n) := (finSuccAboveEquiv r).trans <|
    (π.subtypeEquiv fun a ↦ (π.injective.ne_iff (x := a) (y := r)).symm).trans
      (finSuccAboveEquiv (π r)).symm
  have he p : (π r).succAbove (e p) = π (r.succAbove p) := by
    have := (finSuccAboveEquiv (π r)).apply_symm_apply
      ((π.subtypeEquiv fun a ↦ (π.injective.ne_iff (x := a) (y := r)).symm) (finSuccAboveEquiv r p))
    exact congrArg Subtype.val this
  unfold deletion
  rw [← (e.arrowCongr (Equiv.refl V)).sum_comp fun y ↦
    (∏ p, G.prob ((π r).succAbove p) (y p)) * G.indicator (fun _ _ ↦ False) y]
  refine sum_congr rfl fun y _ ↦ ?_
  have comp p : (e.arrowCongr (Equiv.refl V)) y (e p) = y p := by simp
  have fac : G.factor 0 y = 1 := by simp [factor]
  dsimp only
  rw [fac, mul_one, ← Equiv.prod_comp e]
  simp only [he, comp]
  unfold drawProb
  congr 1
  have all (z : Fin n → V) (S : ℕ → ℕ → Prop) (hS : ∀ i j : Fin n, i < j → ¬ S i j) :
      (∀ i j : Fin n, i < j → (G.c (z i) (z j) = 1 ↔ S i j)) ↔
        ∀ i j : Fin n, i ≠ j → G.c (z i) (z j) ≠ 1 := by
    constructor
    · intro h i j hij
      rcases lt_or_gt_of_ne hij with h' | h'
      · exact fun hc ↦ hS i j h' ((h i j h').mp hc)
      · rw [G.c_symm]
        exact fun hc ↦ hS j i h' ((h j i h').mp hc)
    · exact fun h i j hij ↦ iff_of_false (h i j hij.ne) (hS i j hij)
  refine G.indicator_congr ?_
  rw [all y (fun a b ↦ key.testBit (8 * a + b) = true) bit,
    all _ (fun _ _ ↦ False) fun _ _ _ h ↦ h]
  constructor
  · intro h i j hij
    obtain ⟨i, rfl⟩ := e.surjective i
    obtain ⟨j, rfl⟩ := e.surjective j
    rw [comp, comp]
    exact h i j fun h' ↦ hij (congrArg e h')
  · intro h i j hij
    have := h (e i) (e j) (e.injective.ne hij)
    rwa [comp, comp] at this

/-- Coefficients that depend only on the color can be taken out of the average. -/
lemma ConflictGraph.sum_deletion {n : ℕ} (G : ConflictGraph V (Fin (n + 1))) (w : Fin (n + 1) → ℝ)
    (hw : ∀ r s, G.color r = G.color s → w r = w s) :
    ∑ r, w r * ∑ π ∈ G.perms, G.deletion (π r) = #G.perms * ∑ r, w r * G.deletion r := by
  simp only [mul_sum]
  rw [sum_comm, ← mul_sum, ← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl fun π hπ ↦ ?_
  rw [← Equiv.sum_comp π fun r ↦ w r * G.deletion r]
  exact sum_congr rfl fun r _ ↦ by rw [hw _ _ (G.mem_perms.mp hπ r)]

/-- The average of the deletion probabilities is the same for all rows of a color. -/
lemma ConflictGraph.sum_deletion_congr {n : ℕ} (G : ConflictGraph V (Fin (n + 1)))
    {r s : Fin (n + 1)} (h : G.color r = G.color s) :
    ∑ π ∈ G.perms, G.deletion (π r) = ∑ π ∈ G.perms, G.deletion (π s) := by
  have swap : Equiv.swap r s ∈ G.perms := G.mem_perms.mpr fun a ↦ by
    by_cases hr : a = r
    · rw [hr, Equiv.swap_apply_left, h]
    · by_cases hs : a = s
      · rw [hs, Equiv.swap_apply_right, h]
      · rw [Equiv.swap_apply_of_ne_of_ne hr hs]
  refine sum_nbij' (· * Equiv.swap r s) (· * Equiv.swap r s) (fun π hπ ↦ ?_) (fun π hπ ↦ ?_)
    (fun π _ ↦ ?_) (fun π _ ↦ ?_) fun π _ ↦ ?_
  · exact G.mem_perms.mpr fun a ↦ (G.mem_perms.mp hπ _).trans (G.mem_perms.mp swap a)
  · exact G.mem_perms.mpr fun a ↦ (G.mem_perms.mp hπ _).trans (G.mem_perms.mp swap a)
  · rw [mul_assoc, Equiv.swap_mul_self, mul_one]
  · rw [mul_assoc, Equiv.swap_mul_self, mul_one]
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right]

omit [NeZero n] in
lemma ConflictGraph.card_perms_pos : 0 < #G.perms :=
  card_pos.mpr ⟨1, G.mem_perms.mpr fun _ ↦ rfl⟩

/-! ### From the tables to the bound -/

lemma Table.eq_of_eqb {A T : Table ℕ} (h : A.eqb T = true) : A = T := by
  induction A generalizing T with
  | leaf a =>
    cases T with
    | leaf b => exact congrArg _ (Nat.eq_of_beq_eq_true h)
    | node => cases h
  | node l r hl hr =>
    cases T with
    | leaf => cases h
    | node l' r' =>
      have h : l.eqb l' = true ∧ r.eqb r' = true := Bool.and_eq_true_iff.mp h
      rw [hl h.1, hr h.2]

section

variable {K : ℕ}

lemma image_identityMap (hK : K ≤ 7) {E : List ℕ} (hE : EdgesValid K E) {src : ℕ}
    (hsrc : src < 2 ^ 24) (mark : ℕ) :
    G.keyMean K (image identityMap E (src <<< 48 + mark <<< 72)) =
      G.patternMean (ConflictGraph.rowsFn n K src) (edgeSet E) mark := by
  have map : ∀ j < 7, ∀ i < j, identityMap >>> (6 * (8 * i + j)) % 64 = edgeCode i j := by decide
  have high : (src <<< 48 + mark <<< 72) >>> 72 = mark := by
    simp only [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt (by omega), zero_add]
  refine G.keyMean_image hK hE 1 (τ := 1) (G.mem_perms.mpr fun _ ↦ rfl) (fun i j hij ↦ map j (j.2.trans_le hK) i hij) ?_ (fun i ↦ ?_)
    fun y ↦ ?_
  · simp only [Nat.shiftLeft_eq]; omega
  · change Fin.ofNat n (octal ((src <<< 48 + mark <<< 72) >>> 48) i) = Fin.ofNat n (octal src i)
    rw [octal_add_shift (i.2.trans_le (hK.trans (by norm_num))), Nat.shiftLeft_shiftRight]
  · rw [high]; rfl

/-- The marked keys give the values of the groups. -/
lemma sum_markedAll {S : ℕ} {l : List Group} (hl : l.all (Group.valid n K S) = true)
    (mark : l.all (fun g ↦ Nat.beq g.mark 0) = true) (hn : n ≤ 8) (hK : K ≤ 7) (t : ℕ) :
    ((markedAll l t).map fun e ↦ ((e.p : ℝ) - e.q) * G.keyMean K e.key).sum =
      (l.map fun g ↦ g.value G K).sum := by
  induction l generalizing t with
  | nil => rfl
  | cons g l ih =>
    have hl : g.valid n K S = true ∧ l.all (Group.valid n K S) = true := Bool.and_eq_true_iff.mp hl
    have mark : Nat.beq g.mark 0 = true ∧ l.all (fun g ↦ Nat.beq g.mark 0) = true :=
      Bool.and_eq_true_iff.mp mark
    have v := Group.valid_iff hl.1
    have hrow : ∀ l ∈ g.labels, l.row < 8 := fun l hl ↦ (v.row l hl).trans_le hn
    have hsrc : Format.rowsOf g.labels < 2 ^ 24 :=
      (rowsOf_lt hrow).trans_le <| by
        rw [v.length]
        exact (Nat.pow_le_pow_right (by norm_num) hK).trans (by norm_num)
    have one (L : List Label) (x : ℕ) :
        ((marked (Format.rowsOf g.labels) g.edges t L x).map fun e ↦
          ((e.p : ℝ) - e.q) * G.keyMean K e.key).sum =
        ∑ i ∈ range L.length, (L.getD i ⟨0, false, 0⟩).value *
          G.patternMean (ConflictGraph.rowsFn n K (Format.rowsOf g.labels)) (edgeSet g.edges)
            (x + i + 1) := by
      induction L generalizing x with
      | nil => rfl
      | cons a L ihL =>
        have head : ((cond a.neg 0 a.weight : ℕ) : ℝ) - (cond a.neg a.weight 0 : ℕ) = a.value := by
          unfold Label.value; cases a.neg <;> simp
        have hkey := image_identityMap G hK v.edges hsrc (x + 1)
        rw [List.length_cons, sum_range_succ']
        have tail := ihL (x + 1)
        have shift (i : ℕ) : x + (i + 1) + 1 = x + 1 + i + 1 := by ring
        simp only [List.getD_cons_succ, List.getD_cons_zero, add_zero, shift]
        rw [← tail, ← head, ← hkey]
        have start : Nat.add (Nat.shiftLeft (Format.rowsOf g.labels) 48)
            (Nat.shiftLeft (Nat.succ x) 72) =
            Format.rowsOf g.labels <<< 48 + (x + 1) <<< 72 := by
          generalize 48 = a
          generalize 72 = b
          rfl
        simp only [marked, start]
        cases ha : Nat.beq a.weight 0
        · rw [Bool.cond_false, List.map_cons, List.sum_cons, add_comm]
        · rw [Bool.cond_true, Nat.eq_of_beq_eq_true ha]
          cases a.neg <;> simp
    unfold markedAll
    rw [List.map_append, List.sum_append, ih hl.2 mark.2, List.map_cons, List.sum_cons, one,
      v.length, ← Fin.sum_univ_eq_sum_range fun i ↦ (g.labels.getD i ⟨0, false, 0⟩).value *
        G.patternMean (ConflictGraph.rowsFn n K (Format.rowsOf g.labels)) (edgeSet g.edges)
          (0 + i + 1)]
    congr 1
    unfold Group.value
    refine sum_congr rfl fun x _ ↦ ?_
    congr 1
    unfold ConflictGraph.patternMean Group.mean
    refine congrArg _ (funext fun y ↦ ?_)
    rw [Nat.eq_of_beq_eq_true mark.1, zero_add]
    have h0 : G.factor 0 y = 1 := by simp [ConflictGraph.factor]
    have h1 : G.factor (x.val + 1) y = 1 / 2 - G.mass (y x) := by
      unfold ConflictGraph.factor
      rw [dite_eq_left ⟨Nat.succ_pos _, x.2⟩]
      rfl
    rw [h0, h1, mul_one]

lemma groupPart_append (s : ℕ) (l l' : List Group) :
    groupPart G K s (l ++ l') = groupPart G K s l + groupPart G K s l' := by
  unfold groupPart
  rw [List.map_append, List.sum_append]

variable {F : Format} {relabel : Table Relabel} {R : Table ℕ}

/-- One step of the computation for one table. -/
lemma Represents.step (good : F.Good n K relabel) (hcol : G.HasColors F.colors)
    (loop : ∀ u v, G.row u = G.row v → G.c u v = 0)
    {S s : ℕ} {l : List Group} (hl : l.all (Group.valid n K S) = true) {A T : Table ℕ} {b : ℕ}
    {x : ℝ} (h : Represents F.bits F.window (G.keyMean (K + 1)) R A b x)
    (hT : T.isResult (F.run relabel R s l A) = true) :
    Represents F.bits F.window (G.keyMean (K + 1)) R T (b + loads l)
      (x + groupPart G K s l) := by
  cases hA : F.run relabel R s l A with
  | none => rw [hA] at hT; cases hT
  | some t =>
    rw [hA] at hT
    rw [← Table.eq_of_eqb hT]
    exact run_represents G good hcol loop hl h hA

/-- The multiples of single keys at the start of the computation for one table. -/
lemma Represents.start {s : ℕ} {l : List Extra} {T : Table ℕ}
    (hT : T.isResult (F.addKeys R s l R.zero) = true) :
    Represents F.bits F.window (G.keyMean K) R T (extraLoad l) (extraPart G K s l) := by
  cases hA : F.addKeys R s l R.zero with
  | none => rw [hA] at hT; cases hT
  | some t =>
    rw [hA] at hT
    rw [← Table.eq_of_eqb hT]
    simpa using addKeys_represents G (Represents.zero R) hA

/-- The value of the special groups is nonnegative, if the combination of their marked keys with
the groups `l'` has no negative coefficient. -/
lemma sum_value_nonneg {S : ℕ} {l l' : List Group} (hl : l.all (Group.valid n (K + 1) S) = true)
    (mark : l.all (fun g ↦ Nat.beq g.mark 0) = true) (hn : n ≤ 8) (hK : K + 1 ≤ 7)
    (loop : ∀ u v, G.row u = G.row v → G.c u v = 0)
    (hl' : l'.all (Group.valid n K 1) = true) (nonneg : l'.all Group.nonneg = true)
    (h : 0 ≤ extraPart G (K + 1) 0 (markedAll l 0) + groupPart G K 0 l') :
    0 ≤ (l.map fun g ↦ g.value G (K + 1)).sum := by
  have sel : ∀ e ∈ markedAll l 0, e.sel < 1 := by
    have one (src E t L x) : ∀ e ∈ marked src E t L x, e.sel < 1 := by
      induction L generalizing x with
      | nil => exact fun e he ↦ by cases he
      | cons a L ih =>
        intro e he
        unfold marked at he
        cases ha : Nat.beq a.weight 0 <;> rw [ha] at he
        · rcases List.mem_cons.mp he with rfl | he
          exacts [Nat.one_pos, ih _ e he]
        · exact ih _ e he
    generalize 0 = t
    clear h mark hl
    induction l generalizing t with
    | nil => exact fun e he ↦ by cases he
    | cons g l ih =>
      intro e he
      exact (List.mem_append.mp he).elim (one _ _ _ _ _ e) (ih _ e)
  have e1 := sum_extraPart G (K := K + 1) sel
  have e2 := sum_groupPart G hl' hn loop
  rw [sum_range_one] at e1 e2
  rw [e1, e2, sum_markedAll G hl mark hn hK] at h
  have : 0 ≤ (l'.map fun g ↦ g.value G K).sum := List.sum_nonneg fun a ha ↦ by
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp ha
    exact Group.value_nonneg G (List.all_eq_true.mp nonneg g hg)
  linarith

/-- The tables for groups with `K` labels: the combination of the groups with the multiples `extra`
of single keys is split into `S` parts, and every part is nonnegative. The groups in `l` have a
nonnegative sum, those in `l'` have no negative weight. -/
structure PatternTables (K S : ℕ) (extra : List Extra) (l l' : List Group) : Prop where
  rows_le : n ≤ 8
  loop : ∀ u v, G.row u = G.row v → G.c u v = 0
  sel : ∀ e ∈ extra, e.sel < S
  valid : l.all (Group.valid n K S) = true
  valid' : l'.all (Group.valid n K S) = true
  nonneg : l'.all Group.nonneg = true
  special : 0 ≤ (l.map fun g ↦ g.value G K).sum
  parts : ∀ s < S, 0 ≤ extraPart G (K + 1) s extra + groupPart G K s (l ++ l')

/-- **The inequality between the probabilities of the single patterns.** -/
theorem PatternTables.nonneg_sum {S : ℕ} {extra : List Extra} {l l' : List Group}
    (h : PatternTables G K S extra l l') :
    0 ≤ (extra.map fun e ↦ ((e.p : ℝ) - e.q) * G.keyMean (K + 1) e.key).sum := by
  have hall : (l ++ l').all (Group.valid n K S) = true := by
    rw [List.all_append, h.valid, h.valid']; rfl
  have parts := sum_nonneg fun s hs ↦ h.parts s (mem_range.mp hs)
  rw [sum_add_distrib, sum_groupPart G hall h.rows_le h.loop, sum_extraPart G h.sel,
    List.map_append, List.sum_append] at parts
  have h1 := h.special
  have h2 : 0 ≤ (l'.map fun g ↦ g.value G K).sum := List.sum_nonneg fun a ha ↦ by
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp ha
    exact Group.value_nonneg G (List.all_eq_true.mp h.nonneg g hg)
  linarith

end

end SevenRows
