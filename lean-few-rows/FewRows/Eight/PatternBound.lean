module

public import FewRows.Eight.PatternSoundness
public import FewRows.Bound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The bound from a certificate with exact patterns

* `ConflictGraph.keyMean_free`: the pattern with all labels in different rows and without conflicts
  gives the probability of an independent transversal.
* `PatternTables`: what the Lean data proves for one conflict graph.
* `PatternTables.le_keyMean`: the bound for one conflict graph; `PatternTables.keyMean_eq_zero` and
  `PatternTables.value_eq_zero`: what follows if it is attained.
* `sum_value_le`: a nonnegative intermediate residual compares successive signed totals.
* `ThreeLayers.weighted` and `ThreeLayers.count`: from graph-independent arithmetic checks
  to both eight-row bounds via `two_div_le_of_tables`.
-/

@[expose] public section

open Finset

namespace FewRows

variable {V : Type*} [Fintype V] {n : ℕ} [NeZero n] (G : ConflictGraph V (Fin n))

/-! ### Multiples of single keys -/

/-- The sum of the multiples for the table number `s`. -/
noncomputable def extraPart (K s : ℕ) (l : List Extra) : ℝ :=
  (l.map fun e ↦ if e.sel = s then ((e.p : ℝ) - e.q) * G.keyMean K e.key else 0).sum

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

/-! ### The two special keys -/

omit [NeZero n] in
lemma ConflictGraph.mean_const {K : ℕ} (ρ : Fin K → Fin n) (a : ℝ) :
    G.mean ρ (fun _ ↦ a) = n.factorial * a := by
  have (π : Equiv.Perm (Fin n)) : ∑ y, G.drawProb ρ π y = 1 := by
    have := prod_univ_sum (fun _ : Fin K ↦ (univ : Finset V)) fun p v ↦ G.prob (π (ρ p)) v
    simp only [G.sum_prob, prod_const_one, Fintype.piFinset_univ] at this
    exact this.symm
  simp only [mean, ← sum_mul, this, one_mul, sum_const, card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul]

/-- All labels in one row are free of conflicts. -/
lemma ConflictGraph.keyMean_zero (K : ℕ) (loop : ∀ u v, G.row u = G.row v → G.c u v = 0) :
    G.keyMean K 0 = n.factorial := by
  have : G.keyMean K 0 = G.mean (rowsFn n K 0) fun _ ↦ 1 := by
    unfold keyMean patternMean
    rw [Nat.zero_shiftRight, Nat.zero_shiftRight]
    refine G.mean_congr _ fun π y hy ↦ ?_
    have h (i j : Fin K) : G.c (y i) (y j) = 0 := loop _ _ <| by
      rw [hy, hy]; simp [rowsFn, octal]
    simp [indicator, factor, h]
  rw [this, mean_const, mul_one]

omit [NeZero n] in
/-- The mean of a function that does not depend on the order of the rows. -/
lemma ConflictGraph.mean_id (f : (Fin n → V) → ℝ)
    (hf : ∀ z (π : Equiv.Perm (Fin n)), f (z ∘ π) = f z) :
    G.mean id f = n.factorial * ∑ z, (∏ r, G.prob r (z r)) * f z := by
  have (π : Equiv.Perm (Fin n)) : ∑ z, G.drawProb id π z * f z =
      ∑ z, (∏ r, G.prob r (z r)) * f z := by
    rw [← (π.symm.arrowCongr (Equiv.refl V)).sum_comp]
    refine sum_congr rfl fun z _ ↦ ?_
    have e : (π.symm.arrowCongr (Equiv.refl V)) z = z ∘ π := by ext; simp
    rw [e, hf, ← Equiv.prod_comp π fun r ↦ G.prob r (z r)]
    rfl
  simp only [mean, this, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

open scoped Classical in
/-- All labels in different rows and free of conflicts. -/
lemma ConflictGraph.keyMean_free {key : ℕ} (rows : ∀ i < n, octal (key >>> 56) i = i)
    (low : key % 2 ^ 56 = 0) (high : key >>> 80 = 0) (hn : n ≤ 8) :
    G.keyMean n key = n.factorial * ∑ z : Fin n → V, (∏ r, G.prob r (z r)) *
      if ∀ i j, i ≠ j → G.c (z i) (z j) = 0 then 1 else 0 := by
  rw [← G.mean_id]
  · unfold keyMean patternMean
    have : rowsFn n n (key >>> 56) = id := by
      ext i
      rw [rowsFn, rows i i.2]
      exact Nat.mod_eq_of_lt i.2
    rw [this, high]
    refine congrArg _ (funext fun y ↦ ?_)
    have bit (i j : Fin n) (hij : i < j) : key.testBit (8 * i + j) = false := by
      have := Nat.testBit_mod_two_pow key 56 (8 * i + j)
      rw [low, Nat.zero_testBit] at this
      have hb : 8 * i.val + j < 56 := by have := i.2; have := j.2; omega
      simpa [hb] using this.symm
    have fac : G.factor 0 y = 1 := by simp [factor]
    rw [fac, mul_one]
    have iff : (∀ i j : Fin n, i < j → (G.c (y i) (y j) = 1 ↔ key.testBit (8 * i + j) = true)) ↔
        ∀ i j, i ≠ j → G.c (y i) (y j) = 0 := by
      constructor
      · intro h i j hij
        have key' {i j : Fin n} (hij : i < j) : G.c (y i) (y j) = 0 :=
          (G.c_eq _ _).resolve_right fun hc ↦ by
            have := (h i j hij).mp hc
            rw [bit i j hij] at this
            cases this
        rcases lt_or_gt_of_ne hij with h' | h'
        · exact key' h'
        · rw [G.c_symm]; exact key' h'
      · intro h i j hij
        rw [bit i j hij, h i j hij.ne]
        simp
    unfold indicator
    by_cases hp : ∀ i j, i ≠ j → G.c (y i) (y j) = 0
    · rw [ite_eq_left hp]
      exact ite_eq_left (iff.mpr hp)
    · rw [ite_eq_right hp]
      exact ite_eq_right (mt iff.mp hp)
  · intro z π
    refine if_congr ⟨fun h i j hij ↦ ?_, fun h i j hij ↦ h _ _ (π.injective.ne hij)⟩ rfl rfl
    simpa using h (π.symm i) (π.symm j) (π.symm.injective.ne hij)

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

lemma image_identityMap (hK : K ≤ 8) {E : List ℕ} (hE : EdgesValid K E) {src : ℕ}
    (hsrc : src < 2 ^ 24) (mark : ℕ) :
    G.keyMean K (image identityMap E (src <<< 56 + mark <<< 80)) =
      G.patternMean (ConflictGraph.rowsFn n K src) (edgeSet E) mark := by
  have map : ∀ j < 8, ∀ i < j, identityMap >>> (6 * (8 * i + j)) % 64 = edgeCode i j := by decide
  have high : (src <<< 56 + mark <<< 80) >>> 80 = mark := by
    simp only [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt (by omega), zero_add]
  refine G.keyMean_image hK hE 1 1 (fun i j hij ↦ map j (j.2.trans_le hK) i hij) ?_ (fun i ↦ ?_)
    fun y ↦ ?_
  · simp only [Nat.shiftLeft_eq]; omega
  · change Fin.ofNat n (octal ((src <<< 56 + mark <<< 80) >>> 56) i) = Fin.ofNat n (octal src i)
    rw [octal_add_shift (i.2.trans_le (hK.trans (by norm_num))), Nat.shiftLeft_shiftRight]
  · rw [high]; rfl

/-- The marked keys give the values of the groups. -/
lemma sum_markedAll_of_lt {S : ℕ} {l : List Group} (hl : l.all (Group.valid n K S) = true)
    (mark : ∀ g ∈ l, g.mark < 8) (hn : n ≤ 8) (hK : K ≤ 7) (t : ℕ) :
    ((markedAll l t).map fun e ↦ ((e.p : ℝ) - e.q) * G.keyMean K e.key).sum =
      (l.map fun g ↦ g.value G K).sum := by
  induction l generalizing t with
  | nil => rfl
  | cons g l ih =>
    have hl : g.valid n K S = true ∧ l.all (Group.valid n K S) = true := Bool.and_eq_true_iff.mp hl
    have hm := mark g List.mem_cons_self
    have v := Group.valid_iff hl.1
    have hrow : ∀ l ∈ g.labels, l.row < 8 := fun l hl ↦ (v.row l hl).trans (v.used.trans_le hn)
    have hsrc : Format.rowsOf g.labels < 2 ^ 24 :=
      (rowsOf_lt hrow).trans_le <| by
        rw [v.length]
        exact (Nat.pow_le_pow_right (by norm_num) hK).trans (by norm_num)
    have one (L : List Label) (x : ℕ) :
        ((marked (Format.rowsOf g.labels) g.edges t g.mark L x).map fun e ↦
          ((e.p : ℝ) - e.q) * G.keyMean K e.key).sum =
        ∑ i ∈ range L.length, (L.getD i ⟨0, false, 0⟩).value *
          G.patternMean (ConflictGraph.rowsFn n K (Format.rowsOf g.labels)) (edgeSet g.edges)
            (packMarks (x + i + 1) g.mark) := by
      induction L generalizing x with
      | nil => rfl
      | cons a L ihL =>
        have head : ((cond a.neg 0 a.weight : ℕ) : ℝ) - (cond a.neg a.weight 0 : ℕ) = a.value := by
          unfold Label.value; cases a.neg <;> simp
        have hkey := image_identityMap G (hK.trans (by decide)) v.edges hsrc (packMarks (x + 1) g.mark)
        rw [List.length_cons, sum_range_succ']
        have tail := ihL (x + 1)
        have shift (i : ℕ) : x + (i + 1) + 1 = x + 1 + i + 1 := by ring
        simp only [List.getD_cons_succ, List.getD_cons_zero, add_zero, shift]
        rw [← tail, ← head, ← hkey]
        have start : Nat.add (Nat.shiftLeft (Format.rowsOf g.labels) 56)
            (Nat.shiftLeft (packMarks (Nat.succ x) g.mark) 80) =
            Format.rowsOf g.labels <<< 56 + (packMarks (x + 1) g.mark) <<< 80 := by
          generalize 56 = a
          generalize 80 = b
          rfl
        simp only [marked, start]
        cases ha : Nat.beq a.weight 0
        · rw [Bool.cond_false, List.map_cons, List.sum_cons, add_comm]
        · rw [Bool.cond_true, Nat.eq_of_beq_eq_true ha]
          cases a.neg <;> simp
    unfold markedAll
    rw [List.map_append, List.sum_append, ih hl.2 (fun a ha ↦ mark a (.tail _ ha)),
      List.map_cons, List.sum_cons, one,
      v.length, ← Fin.sum_univ_eq_sum_range fun i ↦ (g.labels.getD i ⟨0, false, 0⟩).value *
        G.patternMean (ConflictGraph.rowsFn n K (Format.rowsOf g.labels)) (edgeSet g.edges)
          (packMarks (0 + i + 1) g.mark)]
    congr 1
    unfold Group.value
    refine sum_congr rfl fun x _ ↦ ?_
    congr 1
    unfold ConflictGraph.patternMean Group.mean
    refine congrArg _ (funext fun y ↦ ?_)
    have h1 : G.singleFactor (x.val + 1) y = 1 / 2 - G.mass (y x) := by
      unfold ConflictGraph.singleFactor
      rw [dite_eq_left ⟨Nat.succ_pos _, x.2⟩]
      rfl
    rw [zero_add, G.factor_packMarks (by have := x.2; omega) hm, G.factor_single hm, h1]
    ring

/-- Compatibility for the case without retained marks. -/
lemma sum_markedAll {S : ℕ} {l : List Group} (hl : l.all (Group.valid n K S) = true)
    (mark : l.all (fun g ↦ Nat.beq g.mark 0) = true) (hn : n ≤ 8) (hK : K ≤ 7) (t : ℕ) :
    ((markedAll l t).map fun e ↦ ((e.p : ℝ) - e.q) * G.keyMean K e.key).sum =
      (l.map fun g ↦ g.value G K).sum :=
  sum_markedAll_of_lt G hl (fun g hg ↦ by
    rw [Nat.eq_of_beq_eq_true (List.all_eq_true.mp mark g hg)]
    decide) hn hK t

lemma groupPart_append (s : ℕ) (l l' : List Group) :
    groupPart G K s (l ++ l') = groupPart G K s l + groupPart G K s l' := by
  unfold groupPart
  rw [List.map_append, List.sum_append]

variable {F : Format} {relabel : Table Relabel} {R : Table ℕ}

/-- One step of the computation for one table. -/
lemma Represents.step (good : F.Good n K relabel) (loop : ∀ u v, G.row u = G.row v → G.c u v = 0)
    {S s : ℕ} {l : List Group} (hl : l.all (Group.valid n K S) = true) {A T : Table ℕ} {b : ℕ}
    {x : ℝ} (h : Represents F.bits F.window (G.keyMean (K + 1)) R A b x)
    (hT : T.isResult (F.run relabel R s l A) = true) :
    Represents F.bits F.window (G.keyMean (K + 1)) R T (b + loads n l)
      (x + groupPart G K s l) := by
  cases hA : F.run relabel R s l A with
  | none => rw [hA] at hT; cases hT
  | some t =>
    rw [hA] at hT
    rw [← Table.eq_of_eqb hT]
    exact run_represents G good loop hl h hA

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

lemma markedAll_sel (l : List Group) (t : ℕ) : ∀ e ∈ markedAll l t, e.sel < 1 := by
  have one (src E t m L x) : ∀ e ∈ marked src E t m L x, e.sel < 1 := by
    induction L generalizing x with
    | nil => exact fun e he ↦ by cases he
    | cons a L ih =>
      intro e he
      unfold marked at he
      cases ha : Nat.beq a.weight 0 <;> rw [ha] at he
      · rcases List.mem_cons.mp he with rfl | he
        exacts [Nat.one_pos, ih _ e he]
      · exact ih _ e he
  induction l generalizing t with
  | nil => exact fun e he ↦ by cases he
  | cons g l ih =>
    intro e he
    exact (List.mem_append.mp he).elim (one _ _ _ _ _ _ e) (ih _ e)

/-- If the previous layer expands into the current marked keys with a nonnegative
residual, the sum of the current values dominates the previous sum. The two
lists may both have signed weights. -/
lemma sum_value_le {S T : ℕ} {l l' : List Group} (hl : l.all (Group.valid n (K + 1) S) = true)
    (mark : ∀ g ∈ l, g.mark < 8) (hn : n ≤ 8) (hK : K + 1 ≤ 7)
    (loop : ∀ u v, G.row u = G.row v → G.c u v = 0)
    (hl' : l'.all (Group.valid n K T) = true) (ht : 0 < T)
    (h : ∀ s < T, 0 ≤ extraPart G (K + 1) s (markedAll l 0) + groupPart G K s l') :
    (l'.map fun g ↦ g.value G K).sum ≤ (l.map fun g ↦ g.value G (K + 1)).sum := by
  have H := sum_nonneg (s := range T) fun s hs ↦ h s (mem_range.mp hs)
  rw [sum_add_distrib, sum_extraPart G (fun e he ↦ (markedAll_sel l 0 e he).trans_le ht),
    sum_groupPart G hl' hn loop, sum_markedAll_of_lt G hl mark hn hK, ← sub_eq_add_neg] at H
  exact sub_nonneg.mp H

omit [NeZero n] in
/-- For six or seven slots there is at most one retained mark before adding the consumed one. -/
lemma Group.Valid.mark_lt {S : ℕ} {g : Group} (v : g.Valid n K S) (hk : 6 ≤ K) :
    g.mark < 8 := by
  have h := v.mark
  simp only [validMark, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at h
  rcases h with h | ⟨_, h | h⟩
  · omega
  · omega
  · change g.mark / 8 = 0 at h
    omega

/-- Uncharged groups can be appended before the next expansion. -/
lemma sum_value_nonneg_append {l l' : List Group}
    (prev : 0 ≤ (l.map fun g ↦ g.value G K).sum) (nonneg : l'.all Group.nonneg = true) :
    0 ≤ ((l ++ l').map fun g ↦ g.value G K).sum := by
  rw [List.map_append, List.sum_append]
  refine add_nonneg prev (List.sum_nonneg fun x hx ↦ ?_)
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
  exact Group.value_nonneg G (List.all_eq_true.mp nonneg g hg)

/-- Charge a signed layer by a preceding layer of known nonnegative total. -/
lemma sum_value_nonneg_of_sum {S : ℕ} {l l' : List Group}
    (hl : l.all (Group.valid n (K + 1) S) = true) (hk : 6 ≤ K + 1) (hn : n ≤ 8)
    (hK : K + 1 ≤ 7) (loop : ∀ u v, G.row u = G.row v → G.c u v = 0)
    (hl' : l'.all (Group.valid n K 1) = true) (prev : 0 ≤ (l'.map fun g ↦ g.value G K).sum)
    (h : 0 ≤ extraPart G (K + 1) 0 (markedAll l 0) + groupPart G K 0 l') :
    0 ≤ (l.map fun g ↦ g.value G (K + 1)).sum :=
  prev.trans (sum_value_le G hl
    (fun g hg ↦ (Group.valid_iff (List.all_eq_true.mp hl g hg)).mark_lt hk) hn hK loop hl'
    Nat.one_pos fun s hs ↦ by rwa [Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hs)])

/-- The value of the special groups is nonnegative, if the combination of their marked keys with
the groups `l'` has no negative coefficient. -/
lemma sum_value_nonneg {S : ℕ} {l l' : List Group} (hl : l.all (Group.valid n (K + 1) S) = true)
    (mark : l.all (fun g ↦ Nat.beq g.mark 0) = true) (hn : n ≤ 8) (hK : K + 1 ≤ 7)
    (loop : ∀ u v, G.row u = G.row v → G.c u v = 0)
    (hl' : l'.all (Group.valid n K 1) = true) (nonneg : l'.all Group.nonneg = true)
    (h : 0 ≤ extraPart G (K + 1) 0 (markedAll l 0) + groupPart G K 0 l') :
    0 ≤ (l.map fun g ↦ g.value G (K + 1)).sum := by
  have le := sum_value_le G hl (fun g hg ↦ by
    rw [Nat.eq_of_beq_eq_true (List.all_eq_true.mp mark g hg)]
    decide) hn hK loop hl' Nat.one_pos fun s hs ↦ by
      rwa [Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hs)]
  exact le_trans (List.sum_nonneg fun a ha ↦ by
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp ha
    exact Group.value_nonneg G (List.all_eq_true.mp nonneg g hg)) le

/-- The tables for `n` rows and groups with `K` labels: the combination of the groups with `D`
times the key `free` and `-g` times the key `0` is split into `S` parts, and every part is
nonnegative. The groups in `l` have a nonnegative sum, those in `l'` have no negative weight. -/
structure PatternTables (K D g free sFree iFree sOne iOne S : ℕ) (l l' : List Group) : Prop where
  rows_le : n ≤ 8
  loop : ∀ u v, G.row u = G.row v → G.c u v = 0
  free_lt : sFree < S
  one_lt : sOne < S
  valid : l.all (Group.valid n K S) = true
  valid' : l'.all (Group.valid n K S) = true
  nonneg : l'.all Group.nonneg = true
  special : 0 ≤ (l.map fun g ↦ g.value G K).sum
  parts : ∀ s < S, 0 ≤ extraPart G n s [⟨sFree, iFree, free, D, 0⟩, ⟨sOne, iOne, 0, 0, g⟩] +
    groupPart G K s (l ++ l')

namespace PatternTables

variable {G} {D g free sFree iFree sOne iOne S : ℕ} {l l' : List Group}
  (h : PatternTables G K D g free sFree iFree sOne iOne S l l')
include h

lemma sum_eq : ∑ s ∈ range S,
      (extraPart G n s [⟨sFree, iFree, free, D, 0⟩, ⟨sOne, iOne, 0, 0, g⟩] +
        groupPart G K s (l ++ l')) + (l.map fun g ↦ g.value G K).sum +
      (l'.map fun g ↦ g.value G K).sum = D * G.keyMean n free - g * n.factorial := by
  have hall : (l ++ l').all (Group.valid n K S) = true := by
    rw [List.all_append, h.valid, h.valid']; rfl
  rw [sum_add_distrib, sum_groupPart G hall h.rows_le h.loop, sum_extraPart G fun e he ↦ ?_]
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.map_append,
      List.sum_append, G.keyMean_zero n h.loop, Nat.cast_zero]
    ring
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    exacts [h.free_lt, h.one_lt]

lemma value_nonneg {a : ℝ} (ha : a ∈ l'.map fun g ↦ g.value G K) : 0 ≤ a := by
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp ha
  exact Group.value_nonneg G (List.all_eq_true.mp h.nonneg g hg)

/-- **The bound.** -/
theorem le_keyMean : g * (n.factorial : ℝ) ≤ D * G.keyMean n free := by
  have := h.sum_eq
  have := sum_nonneg fun s hs ↦ h.parts s (mem_range.mp hs)
  have := h.special
  have := List.sum_nonneg fun a ha ↦ h.value_nonneg ha
  linarith

variable (eq : g * (n.factorial : ℝ) = D * G.keyMean n free)
include eq

/-- In the case of equality every pattern with a positive coefficient has probability zero. -/
theorem keyMean_eq_zero {s key : ℕ} (hs : s < S) (hkey : G.keyMean n key ≤
      extraPart G n s [⟨sFree, iFree, free, D, 0⟩, ⟨sOne, iOne, 0, 0, g⟩] +
      groupPart G K s (l ++ l')) : G.keyMean n key = 0 := by
  have := h.sum_eq
  have := single_le_sum (fun s hs ↦ h.parts s (mem_range.mp hs)) (mem_range.mpr hs)
  have := h.special
  have := List.sum_nonneg fun a ha ↦ h.value_nonneg ha
  exact le_antisymm (by linarith) (G.keyMean_nonneg _ _)

/-- In the case of equality every group without negative weights has value zero. -/
theorem value_eq_zero {g : Group} (hg : g ∈ l') : g.value G K = 0 := by
  have := h.sum_eq
  have := sum_nonneg fun s hs ↦ h.parts s (mem_range.mp hs)
  have := h.special
  have := List.single_le_sum (fun a ha ↦ h.value_nonneg ha) _
    (List.mem_map_of_mem (f := fun g ↦ g.value G K) hg)
  exact le_antisymm (by linarith) (h.value_nonneg (List.mem_map_of_mem hg))

end PatternTables

end

section

variable {L : Fin n → Type*} [∀ i, Fintype (L i)] {w : (Σ i, L i) → ℝ}

open scoped Classical in
omit [NeZero n] in
lemma loop_ofSimpleGraph (nonneg : ∀ v, 0 ≤ w v) (total : ∀ i, ∑ x, w ⟨i, x⟩ = 1)
    (H : SimpleGraph (Σ i, L i)) (conflicts : ∀ u, ∑ v with v.1 ≠ u.1 ∧ H.Adj u v, w v ≤ 1 / 2)
    (u v : Σ i, L i) (h : (ofSimpleGraph nonneg total H conflicts).row u =
      (ofSimpleGraph nonneg total H conflicts).row v) :
    (ofSimpleGraph nonneg total H conflicts).c u v = 0 :=
  ite_eq_right fun h' ↦ h'.1 h.symm

open scoped Classical in
/-- The bound for the key `free` is the bound `2 / 2 ^ n` for the probability of an independent
transversal, and equality in one gives equality in the other. -/
lemma keyMean_ofSimpleGraph {D g free : ℕ} (hn : n ≤ 8) (hfree : IsFreeKey n free) (hD : 0 < D)
    (ratio : g * 2 ^ n = 2 * D) (nonneg : ∀ v, 0 ≤ w v) (total : ∀ i, ∑ x, w ⟨i, x⟩ = 1)
    (H : SimpleGraph (Σ i, L i)) (conflicts : ∀ u, ∑ v with v.1 ≠ u.1 ∧ H.Adj u v, w v ≤ 1 / 2) :
    (g * (n.factorial : ℝ) ≤ D * (ofSimpleGraph nonneg total H conflicts).keyMean n free →
      2 / 2 ^ n ≤ ∑ x : ∀ i, L i with ∀ i j, i ≠ j → ¬ H.Adj ⟨i, x i⟩ ⟨j, x j⟩,
        ∏ i, w ⟨i, x i⟩) ∧
    (∑ x : ∀ i, L i with ∀ i j, i ≠ j → ¬ H.Adj ⟨i, x i⟩ ⟨j, x j⟩, ∏ i, w ⟨i, x i⟩ = 2 / 2 ^ n →
      g * (n.factorial : ℝ) = D * (ofSimpleGraph nonneg total H conflicts).keyMean n free) := by
  rw [ConflictGraph.keyMean_free _ hfree.rows hfree.low hfree.high hn, sum_prob_ofSimpleGraph]
  generalize ∑ x : ∀ i, L i with ∀ i j, i ≠ j → ¬ H.Adj ⟨i, x i⟩ ⟨j, x j⟩, ∏ i, w ⟨i, x i⟩ = x
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have ratio' : (g : ℝ) * 2 ^ n = 2 * D := by exact_mod_cast ratio
  have hf : (0 : ℝ) < n.factorial := by positivity
  have hg : (g : ℝ) = D * (2 / 2 ^ n) := by
    rw [mul_div_assoc', eq_div_iff (by positivity), ratio', mul_comm]
  rw [hg]
  refine ⟨fun h ↦ le_of_mul_le_mul_left (a := D * (n.factorial : ℝ)) ?_ (mul_pos hD' hf), ?_⟩
  · linarith
  · rintro rfl
    ring

open scoped Classical in
/-- **The bound** for weighted rows from a certificate with exact patterns. -/
theorem two_div_le_of_tables {K D g free sFree iFree sOne iOne S : ℕ} {l l' : List Group}
    (hn : n ≤ 8) (hfree : IsFreeKey n free) (hD : 0 < D) (ratio : g * 2 ^ n = 2 * D)
    (nonneg : ∀ v, 0 ≤ w v) (total : ∀ i, ∑ x, w ⟨i, x⟩ = 1) (H : SimpleGraph (Σ i, L i))
    (conflicts : ∀ u, ∑ v with v.1 ≠ u.1 ∧ H.Adj u v, w v ≤ 1 / 2)
    (h : PatternTables (ofSimpleGraph nonneg total H conflicts) K D g free sFree iFree sOne iOne
      S l l') :
    2 / 2 ^ n ≤ ∑ x : ∀ i, L i with ∀ i j, i ≠ j → ¬ H.Adj ⟨i, x i⟩ ⟨j, x j⟩, ∏ i, w ⟨i, x i⟩ :=
  (keyMean_ofSimpleGraph hn hfree hD ratio nonneg total H conflicts).1 h.le_keyMean

end

/-! ### Graph-independent arithmetic checks

A piece may be computed in chunks with different relabelling tables. The start and end
tables at each join must coincide. Only addition is used, so chunks of marked keys and
chunks of groups can also be interleaved. The single bound on the total load certifies
all the digit comparisons in the final table.
-/

section

variable {F : Format} {K s S : ℕ} {R A T : Table ℕ} {e : List Extra} {l : List Group}

lemma PatternSteps.represents (steps : PatternSteps F n K s R A T e l)
    (loop : ∀ u v, G.row u = G.row v → G.c u v = 0)
    (hl : l.all (Group.valid n K S) = true)
    {b : ℕ} {x : ℝ} (h : Represents F.bits F.window (G.keyMean (K + 1)) R A b x) :
    Represents F.bits F.window (G.keyMean (K + 1)) R T
      (b + (extraLoad e + loads n l)) (x + (extraPart G (K + 1) s e + groupPart G K s l)) := by
  induction steps generalizing b x with
  | @keys A T e run =>
    cases hA : F.addKeys R s e A with
    | none => rw [hA] at run; cases run
    | some t =>
      rw [hA] at run
      rw [← Table.eq_of_eqb run]
      simpa [loads, groupPart] using addKeys_represents G h hA
  | groups good run =>
    simpa [extraLoad, extraPart] using h.step G good loop hl run
  | @append A B T e e' l l' _ _ ih ih' =>
    rw [List.all_append, Bool.and_eq_true] at hl
    have result := ih' hl.2 (ih hl.1 h)
    have load : b + (extraLoad (e ++ e') + loads n (l ++ l')) =
        b + (extraLoad e + loads n l) + (extraLoad e' + loads n l') := by
      simp only [extraLoad, loads, List.map_append, List.sum_append]
      omega
    have part : x + (extraPart G (K + 1) s (e ++ e') + groupPart G K s (l ++ l')) =
        x + (extraPart G (K + 1) s e + groupPart G K s l) +
          (extraPart G (K + 1) s e' + groupPart G K s l') := by
      simp only [extraPart, groupPart, List.map_append, List.sum_append]
      ring
    rwa [load, part]

namespace CheckedPiece

variable (p : CheckedPiece n K s e l)

lemma represents (loop : ∀ u v, G.row u = G.row v → G.c u v = 0)
    (hl : l.all (Group.valid n K S) = true) :
    Represents p.format.bits p.format.window (G.keyMean (K + 1)) p.keys p.result
      (extraLoad e + loads n l) (extraPart G (K + 1) s e + groupPart G K s l) := by
  simpa only [zero_add] using p.steps.represents G loop hl (Represents.zero p.keys)

include p in
lemma part_nonneg (loop : ∀ u v, G.row u = G.row v → G.c u v = 0)
    (hl : l.all (Group.valid n K S) = true) :
    0 ≤ extraPart G (K + 1) s e + groupPart G K s l :=
  (p.represents G loop hl).nonneg p.capacity p.nonneg (G.keyMean_nonneg _)

lemma le_of_positiveAt (loop : ∀ u v, G.row u = G.row v → G.c u v = 0)
    (hl : l.all (Group.valid n K S) = true) {i key : ℕ} (hi : p.PositiveAt i key) :
    G.keyMean (K + 1) key ≤ extraPart G (K + 1) s e + groupPart G K s l :=
  (p.represents G loop hl).le_of_positiveAt p.capacity p.nonneg (G.keyMean_nonneg _) hi

end CheckedPiece

end

namespace ThreeLayers

variable (C : ThreeLayers) (H : ConflictGraph V (Fin 8))

/-- The arithmetic checks suffice for all weighted conflict graphs without internal conflicts. -/
theorem tables (loop : ∀ u v, H.row u = H.row v → H.c u v = 0) :
    PatternTables H 7 C.D C.g C.free C.sFree C.iFree C.sOne C.iOne C.S7 C.seven C.ordinary := by
  have base : 0 ≤ (C.five.map fun a ↦ a.value H 5).sum := by
    refine List.sum_nonneg fun x hx ↦ ?_
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    exact Group.value_nonneg H (List.all_eq_true.mp C.nonneg5 a ha)
  have first := sum_value_le H C.valid6
    (fun a ha ↦ (Group.valid_iff (List.all_eq_true.mp C.valid6 a ha)).mark_lt le_rfl)
    le_rfl (by decide) loop C.valid5 C.pos5 fun s hs ↦
      (C.first s hs).part_nonneg H loop C.valid5
  have middle := sum_value_nonneg_append H (base.trans first) C.nonneg6Ord
  have valid : (C.six ++ C.sixOrd).all (Group.valid 8 6 C.S6) = true := by
    rw [List.all_append, C.valid6, C.valid6Ord]; rfl
  have second := sum_value_le H C.valid7
    (fun a ha ↦ (Group.valid_iff (List.all_eq_true.mp C.valid7 a ha)).mark_lt (by decide))
    le_rfl le_rfl loop valid C.pos6 fun s hs ↦
      (C.second s hs).part_nonneg H loop valid
  refine ⟨le_rfl, loop, C.free_lt, C.one_lt, C.valid7, C.validOrd, C.nonnegOrd,
    middle.trans second, fun s hs ↦ ?_⟩
  exact (C.top s hs).part_nonneg H loop (S := C.S7) (by
    rw [List.all_append, C.valid7, C.validOrd]; rfl)

/-- A positive final digit excludes the corresponding pattern at equality. -/
theorem keyMean_eq_zero (loop : ∀ u v, H.row u = H.row v → H.c u v = 0)
    (eq : C.g * (Nat.factorial 8 : ℝ) = C.D * H.keyMean 8 C.free)
    {s i key : ℕ} (hs : s < C.S7) (hi : (C.top s hs).PositiveAt i key) :
    H.keyMean 8 key = 0 :=
  (C.tables H loop).keyMean_eq_zero eq hs ((C.top s hs).le_of_positiveAt H loop
    (S := C.S7) (by rw [List.all_append, C.valid7, C.validOrd]; rfl) hi)

variable {L : Fin 8 → Type*} [∀ i, Fintype (L i)] {w : (Σ i, L i) → ℝ}

include C

open scoped Classical in
/-- **Three layers imply the weighted eight-row bound.** Zero weights are allowed. -/
theorem weighted (nonneg : ∀ v, 0 ≤ w v) (total : ∀ i, ∑ x, w ⟨i, x⟩ = 1)
    (J : SimpleGraph (Σ i, L i)) (conflicts : ∀ u, ∑ v with v.1 ≠ u.1 ∧ J.Adj u v, w v ≤ 1 / 2) :
    2 / 2 ^ 8 ≤ ∑ x : ∀ i, L i with ∀ i j, i ≠ j → ¬ J.Adj ⟨i, x i⟩ ⟨j, x j⟩, ∏ i, w ⟨i, x i⟩ :=
  two_div_le_of_tables le_rfl C.freeKey C.pos C.ratio nonneg total J conflicts
    (C.tables _ (loop_ofSimpleGraph _ _ _ _))

open scoped Classical in
/-- **Three layers imply the uniform count.** The conclusion is also valid at degree zero. -/
theorem count {M : Fin 8 → Type*} (d : ℕ)
    (size : ∀ r, Nat.card (M r) = 2 * d) (J : SimpleGraph (Σ r, M r))
    (degree : ∀ v, {u | u.1 ≠ v.1 ∧ J.Adj v u}.ncard ≤ d) :
    2 * d ^ 8 ≤ {x : ∀ r, M r | ∀ r s, r ≠ s → ¬ J.Adj ⟨r, x r⟩ ⟨s, x s⟩}.ncard :=
  two_mul_pow_le_of_two_div_le d size J degree fun _ nonneg total conflicts ↦
    C.weighted nonneg total J conflicts

end ThreeLayers

end FewRows
