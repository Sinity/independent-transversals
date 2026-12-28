import CacCyc
import CacInduct

/-!
# The enumeration of runs

Runs are compared by explicit renamings, given as hints. `Cov` says that a list of runs contains, up to
renaming, all saturated runs without a removable window. One step adds a link at the end.
-/

namespace Cactus
open Finset

/-! ### Permutations -/

/-- the 24 permutations -/
def PT : ℕ := 0x1b4b278763931e4e36c672d22d8d39c9b1e16c9c78d8b4e4

/-- the images of the 16 sets of labels under the inverse permutations -/
def RT : ℕ := 0xf7b3d591e6a2c480fb73d951ea62c840f7d5b391e6c4a280fbd97351eac86240fd75b931ec64a820fdb97531eca86420f7b3e6a2d591c480fb73ea62d951c840f7d5e6c4b391a280fbd9eac873516240fd75ec64b931a820fdb9eca875316420f7e6b3a2d5c49180fbea7362d9c85140f7e6d5c4b3a29180fbead9c873625140fdec7564b9a83120fdecb9a875643120fe76ba32dc549810feba7632dc985410fe76dc54ba329810febadc9876325410fedc7654ba983210fedcba9876543210

def pv (i a : ℕ) : ℕ := Nat.shiftRight PT (8 * i + 2 * a) % 4
def rm (i x : ℕ) : ℕ := Nat.shiftRight RT (64 * i + 4 * x) % 16

lemma pv_lt (i a : ℕ) : pv i a < 4 := Nat.mod_lt _ (by decide)

/-- the permutation with the number `i` -/
def pf (i : ℕ) (a : L) : L := ⟨pv i a, pv_lt i a⟩

lemma pf_inj : ∀ i : Fin 24, ∀ a b : L, pf i a = pf i b → a = b := by decide +kernel

noncomputable def pm (i : ℕ) : Equiv.Perm L :=
  if h : i < 24 then Equiv.ofBijective (pf i) (Finite.injective_iff_bijective.1 (pf_inj ⟨i, h⟩)) else 1

lemma pm_apply {i : ℕ} (h : i < 24) (a : L) : (pm i a : ℕ) = pv i a := by
  unfold pm; rw [dite_eq_left h]; rfl

lemma rm_aux : ∀ i : Fin 24, ∀ x : Fin 16, ∀ b : L,
    Nat.testBit (rm i x) b = Nat.testBit x (pv i b) := by decide +kernel

/-- the first link is the second one after renaming -/
def linkIso (x y i j : ℕ) : Bool :=
  Nat.ble (i + 1) 24 && Nat.ble (j + 1) 24 &&
  Nat.beq (nib x 0) (rm j (nib y (pv i 0))) && Nat.beq (nib x 1) (rm j (nib y (pv i 1))) &&
  Nat.beq (nib x 2) (rm j (nib y (pv i 2))) && Nat.beq (nib x 3) (rm j (nib y (pv i 3)))

lemma linkIso_spec {x y i j : ℕ} (h : linkIso x y i j = true) (a b : L) :
    lk x a b = lk y (pm i a) (pm j b) := by
  unfold linkIso at h
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at h
  obtain ⟨⟨⟨⟨⟨hi, hj⟩, h0⟩, h1⟩, h2⟩, h3⟩ := h
  have : ∀ a : L, nib x a = rm j (nib y (pv i a)) := forall4.2 ⟨h0, h1, h2, h3⟩
  unfold lk
  rw [this, pm_apply hi, pm_apply hj]
  exact rm_aux ⟨j, hj⟩ ⟨nib y (pv i a), nib_lt _ _⟩ b

/-- the permutations of a hint -/
noncomputable def prm (e t : ℕ) : Equiv.Perm L := pm (e / 32 ^ t % 32)

/-- the run `X` is the run `Y` after renaming -/
def isoB : List ℕ → List ℕ → ℕ → Bool
  | [], [], _ => true
  | x :: X, y :: Y, e => linkIso x y (e % 32) (e / 32 % 32) && isoB X Y (e / 32)
  | _, _, _ => false

lemma isoB_spec {X Y : List ℕ} {e : ℕ} (h : isoB X Y e = true) :
    X.length = Y.length ∧ ∀ t < X.length, dec X t = rn (prm e) (dec Y) t := by
  induction X generalizing Y e with
  | nil => cases Y with
    | nil => exact ⟨rfl, fun t ht => absurd ht (Nat.not_lt_zero t)⟩
    | cons y Y => cases h
  | cons x X ih => cases Y with
    | nil => cases h
    | cons y Y =>
      rw [isoB, Bool.and_eq_true] at h
      obtain ⟨h1, h2⟩ := ih h.2
      refine ⟨by simp [h1], fun t ht => ?_⟩
      cases t with
      | zero =>
        funext a b
        have := linkIso_spec h.1 a b
        simpa [dec, rn, prm] using this
      | succ t =>
        have := h2 t (by simpa using ht)
        have e1 : ∀ s, prm (e / 32) s = prm e (s + 1) := fun s => by
          unfold prm; rw [Nat.div_div_eq_div_mul, pow_succ, mul_comm]
        have e2 : dec (x :: X) (t + 1) = dec X t := by simp [dec]
        rw [e2, this]
        funext a b
        simp only [rn, e1]
        simp [dec]

/-! ### Reversal of codes -/

def tr (c : ℕ) : ℕ := col c 0 + 16 * col c 1 + 256 * col c 2 + 4096 * col c 3
def revL (l : List ℕ) : List ℕ := (l.map tr).reverse

lemma col_lt (c b : ℕ) : col c b < 16 := by unfold col; split_ifs <;> omega

lemma lk_tr (c : ℕ) (a b : L) : lk (tr c) a b = lk c b a := by
  rw [← testBit_col c a b]
  unfold lk
  congr 1
  have h0 := col_lt c 0; have h1 := col_lt c 1; have h2 := col_lt c 2; have h3 := col_lt c 3
  revert a
  refine forall4.2 ⟨?_, ?_, ?_, ?_⟩
  · change (tr c >>> 0) % 16 = col c 0
    rw [Nat.shiftRight_eq_div_pow]; unfold tr; omega
  · change (tr c >>> 4) % 16 = col c 1
    rw [Nat.shiftRight_eq_div_pow]; unfold tr; omega
  · change (tr c >>> 8) % 16 = col c 2
    rw [Nat.shiftRight_eq_div_pow]; unfold tr; omega
  · change (tr c >>> 12) % 16 = col c 3
    rw [Nat.shiftRight_eq_div_pow]; unfold tr; omega

lemma dec_rev {n : ℕ} {l : List ℕ} (h : l.length = n + 1) : ∀ i ≤ n, dec (revL l) i = rv n (dec l) i := by
  intro i hi
  funext a b
  unfold rv dec
  have : (revL l).getD i 0 = tr (l.getD (n - i) 0) := by
    unfold revL
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by omega),
      List.getElem_reverse, List.getElem_map]
    congr 2
    simp [h]
  rw [this, lk_tr]

lemma WRem.rev {l : List ℕ} (h : WRem l) : WRem (revL l) := by
  have hl : (revL l).length = l.length := by simp [revL]
  obtain ⟨h1, M, h2⟩ := h
  refine ⟨by rwa [hl], fun a b => M b a, ?_⟩
  rw [hl]
  exact h2.rv.congr (dec_rev (by omega))

lemma CRC.rev {l : List ℕ} (h : CRC l) : CRC (revL l) := by
  have hl : (revL l).length = l.length := by simp [revL]
  obtain ⟨h1, h2⟩ := h
  refine ⟨by rwa [hl], ?_⟩
  rw [hl]
  exact h2.rv.congr (dec_rev (by omega))

/-- windows of a data file and their reversals -/
lemma wins_ok {ws : List WDat} {t : List (List ℕ)} (h : ws.all winOk = true)
    (e : (ws.flatMap fun w => [w.1, revL w.1]) = t) : ∀ l ∈ t, WRem l := by
  subst e
  intro l hl
  rw [List.mem_flatMap] at hl
  obtain ⟨w, hw, hl⟩ := hl
  have := winOk_spec (List.all_eq_true.1 h w hw)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl
  exacts [this, this.rev]

lemma cycs_ok {ws : List CDat} {t : List (List ℕ)} (h : ws.all cycOk = true)
    (e : (ws.flatMap fun w => [w.1, revL w.1]) = t) : ∀ l ∈ t, CRC l := by
  subst e
  intro l hl
  rw [List.mem_flatMap] at hl
  obtain ⟨w, hw, hl⟩ := hl
  have := cycOk_spec (List.all_eq_true.1 h w hw)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl
  exacts [this, this.rev]

/-! ### Tables -/

def gt {α : Type*} : List α → ℕ → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: l, i + 1 => gt l i

lemma gt_mem {α : Type*} {l : List α} {i : ℕ} {x : α} (h : gt l i = some x) : x ∈ l := by
  induction l generalizing i with
  | nil => cases h
  | cons y l ih => cases i with
    | zero => cases h; simp
    | succ i => exact List.mem_cons_of_mem _ (ih h)

/-- a table in two levels -/
abbrev Tb := List (List (List ℕ))

/-- entry `i` with `64` entries in each part -/
def gt2 (t : Tb) (i : ℕ) : List ℕ :=
  match gt t (i / 64) with
  | none => []
  | some c => match gt c (i % 64) with
    | none => []
    | some x => x

def TbAll (t : Tb) (P : List ℕ → Prop) : Prop := ∀ c ∈ t, ∀ l ∈ c, P l

lemma gt2_spec {t : Tb} {P : List ℕ → Prop} (h : TbAll t P) {i : ℕ} (hi : gt2 t i ≠ []) :
    P (gt2 t i) := by
  unfold gt2 at hi ⊢
  split
  · rename_i e; rw [e] at hi; exact absurd rfl hi
  · rename_i c hc
    rw [hc] at hi
    split
    · rename_i e; simp only [e] at hi; exact absurd rfl hi
    · rename_i x hx
      exact h c (gt_mem hc) x (gt_mem hx)

/-! ### Links without K₂₂ -/

/-- numbers with at most two bits -/
def m2 : List ℕ := [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12]

def bt (m a : ℕ) : ℕ := if Nat.testBit m a then 1 else 0

/-- spread the bits to the positions 0, 4, 8, 12 -/
def sp (m : ℕ) : ℕ := bt m 0 + 16 * bt m 1 + 256 * bt m 2 + 4096 * bt m 3

/-- two columns have two common labels -/
def two (m m' : ℕ) : Bool := Nat.ble 2 (pc (Nat.land m m'))

/-- groups of links with the numbers of conflicts of the first row -/
abbrev Fr := List (Q4 × List ℕ)

/-- the link with the columns `x, y, z, w` is in the list -/
def inF (F : Fr) (x y z w : ℕ) : Bool :=
  Nat.beq (col (sp x + 2 * sp y + 4 * sp z + 8 * sp w) 0) x &&
  Nat.beq (col (sp x + 2 * sp y + 4 * sp z + 8 * sp w) 1) y &&
  Nat.beq (col (sp x + 2 * sp y + 4 * sp z + 8 * sp w) 2) z &&
  Nat.beq (col (sp x + 2 * sp y + 4 * sp z + 8 * sp w) 3) w &&
  F.any fun g => g.2.any (Nat.beq (sp x + 2 * sp y + 4 * sp z + 8 * sp w))

/-- the list has all links with sorted columns, without K₂₂ if `kk` is false -/
def frOk (kk : Bool) (F : Fr) : Bool :=
  (F.all fun g => g.2.all fun f => Nat.beq (pc (nib f 0)) g.1.1 && Nat.beq (pc (nib f 1)) g.1.2.1 &&
    Nat.beq (pc (nib f 2)) g.1.2.2.1 && Nat.beq (pc (nib f 3)) g.1.2.2.2) &&
  m2.all fun x => m2.all fun y => Nat.ble (y + 1) x || (!kk && two x y) ||
  m2.all fun z => Nat.ble (z + 1) y || (!kk && two x z) || (!kk && two y z) ||
  m2.all fun w => Nat.ble (w + 1) z || (!kk && two x w) || (!kk && two y w) || (!kk && two z w) || Nat.beq w 0 ||
    Nat.ble 3 (bt x 0 + bt y 0 + bt z 0 + bt w 0) || Nat.ble 3 (bt x 1 + bt y 1 + bt z 1 + bt w 1) ||
    Nat.ble 3 (bt x 2 + bt y 2 + bt z 2 + bt w 2) || Nat.ble 3 (bt x 3 + bt y 3 + bt z 3 + bt w 3) ||
    inF F x y z w

lemma mem_m2 : ∀ m : Fin 16, pc m ≤ 2 → (m : ℕ) ∈ m2 := by decide

lemma two_spec : ∀ m m' : Fin 16, two m m' = true → ∃ a a' : L, a ≠ a' ∧ Nat.testBit m a = true ∧
    Nat.testBit m a' = true ∧ Nat.testBit m' a = true ∧ Nat.testBit m' a' = true := by decide +kernel

/-- the labels in conflict with `b`, as a number -/
def mk4 (K : Lk) (b : L) : Fin 16 :=
  ⟨(if K 0 b then 1 else 0) + (if K 1 b then 2 else 0) + (if K 2 b then 4 else 0)
    + (if K 3 b then 8 else 0), by split_ifs <;> omega⟩

lemma testBit_mk4 (K : Lk) (a b : L) : Nat.testBit (mk4 K b) a = K a b := by
  unfold mk4
  rw [col_aux]
  fin_cases a <;> rfl

theorem free_cover {kk : Bool} {F : Fr} (hF : frOk kk F = true) {K : Lk} (h1 : ∀ a, dout K a ≤ 2)
    (h2 : ∀ b, din K b ≤ 2) (h3 : ∃ a b, K a b = true)
    (h4 : kk = false → ∀ a a' b b', a ≠ a' → b ≠ b' →
      ¬ (K a b = true ∧ K a b' = true ∧ K a' b = true ∧ K a' b' = true)) :
    ∃ g ∈ F, ∃ f ∈ g.2, (∀ a, dout K a = ev g.1 a) ∧
      ∃ γ : Equiv.Perm L, ∀ a b, K a b = lk f a (γ b) := by
  set s : Equiv.Perm L := Tuple.sort (mk4 K) with hs
  have mono : Monotone fun i => mk4 K (s i) := Tuple.monotone_sort (mk4 K)
  set m : L → Fin 16 := fun i => mk4 K (s i) with hm
  have tb : ∀ a i : L, Nat.testBit (m i) a = K a (s i) := fun a i => testBit_mk4 K a (s i)
  have pcm : ∀ i, pc (m i) ≤ 2 := fun i => by
    have : pc (m i) = din K (s i) := by
      unfold din
      rw [card_filter, Fin.sum_univ_four, ← tb, ← tb, ← tb, ← tb]; rfl
    rw [this]; exact h2 _
  have le : ∀ i j : L, i ≤ j → ¬ Nat.ble ((m j : ℕ) + 1) (m i) = true := fun i j hij h => by
    have := Nat.le_of_ble_eq_true h
    have : (m i : ℕ) ≤ m j := mono hij
    omega
  have nt : ∀ i j : L, i ≠ j → ¬ (!kk && two (m i) (m j)) = true := fun i j hij h => by
    rw [Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨hk, h⟩ := h
    obtain ⟨a, a', ha, t1, t2, t3, t4⟩ := two_spec _ _ h
    rw [tb] at t1 t2 t3 t4
    exact h4 hk a a' (s i) (s j) ha (fun h => hij (s.injective h)) ⟨t1, t3, t2, t4⟩
  have rs : ∀ a : L, ¬ Nat.ble 3 (bt (m 0) a + bt (m 1) a + bt (m 2) a + bt (m 3) a) = true := by
    intro a h
    have h := Nat.le_of_ble_eq_true h
    have : dout K a = bt (m 0) a + bt (m 1) a + bt (m 2) a + bt (m 3) a := by
      have e := dout_rn (fun i => if i = 0 then 1 else s) (fun _ => K) 0 a
      change dout (fun a b => K a (s b)) a = dout K a at e
      rw [← e]
      unfold dout bt
      rw [card_filter, Fin.sum_univ_four, tb, tb, tb, tb]
    have := h1 a
    omega
  have n0 : ¬ Nat.beq (m 3) 0 = true := fun h => by
    rw [Nat.beq_eq] at h
    obtain ⟨a, b, hab⟩ := h3
    have : (m (s.symm b) : ℕ) ≤ m 3 := mono (Fin.le_last _)
    have e : (m (s.symm b) : ℕ) = 0 := by omega
    have := tb a (s.symm b)
    rw [e, Equiv.apply_symm_apply, hab, Nat.zero_testBit] at this
    cases this
  unfold frOk at hF
  rw [Bool.and_eq_true] at hF
  obtain ⟨f1, f2⟩ := hF
  have f2 := List.all_eq_true.1 f2 _ (mem_m2 (m 0) (pcm 0))
  have f2 := List.all_eq_true.1 f2 _ (mem_m2 (m 1) (pcm 1))
  simp only [Bool.or_eq_true] at f2
  have f2 := f2.resolve_left (not_or.2 ⟨le 0 1 (by decide), nt 0 1 (by decide)⟩)
  have f2 := List.all_eq_true.1 f2 _ (mem_m2 (m 2) (pcm 2))
  simp only [Bool.or_eq_true] at f2
  have f2 := f2.resolve_left (not_or.2 ⟨not_or.2 ⟨le 1 2 (by decide), nt 0 2 (by decide)⟩,
    nt 1 2 (by decide)⟩)
  have f2 := List.all_eq_true.1 f2 _ (mem_m2 (m 3) (pcm 3))
  simp only [Bool.or_eq_true] at f2
  have f2 := f2.resolve_left (not_or.2 ⟨not_or.2 ⟨not_or.2 ⟨not_or.2 ⟨not_or.2 ⟨not_or.2 ⟨not_or.2
    ⟨not_or.2 ⟨le 2 3 (by decide), nt 0 3 (by decide)⟩, nt 1 3 (by decide)⟩, nt 2 3 (by decide)⟩,
    n0⟩, rs 0⟩, rs 1⟩, rs 2⟩, rs 3⟩)
  unfold inF at f2
  simp only [Bool.and_eq_true, Nat.beq_eq] at f2
  obtain ⟨⟨⟨⟨c0, c1⟩, c2⟩, c3⟩, f2⟩ := f2
  obtain ⟨g, hg, f2⟩ := List.any_eq_true.1 f2
  obtain ⟨f, hf, f2⟩ := List.any_eq_true.1 f2
  rw [Nat.beq_eq] at f2
  rw [f2] at c0 c1 c2 c3
  have hc : ∀ i : L, col f i = m i := forall4.2 ⟨c0, c1, c2, c3⟩
  have key : ∀ a b, K a b = lk f a (s⁻¹ b) := fun a b => by
    rw [← testBit_col, hc, tb]; simp
  refine ⟨g, hg, f, hf, fun a => ?_, s⁻¹, key⟩
  have e := dout_rn (fun i => if i = 0 then 1 else s⁻¹) (fun _ => lk f) 0 a
  change dout (fun a b => lk f a (s⁻¹ b)) a = dout (lk f) a at e
  have e' : (fun a b => lk f a (s⁻¹ b)) = K := by funext a b; exact (key a b).symm
  rw [e'] at e
  rw [e, dout_lk]
  have := List.all_eq_true.1 (List.all_eq_true.1 f1 g hg) f hf
  simp only [Bool.and_eq_true, Nat.beq_eq] at this
  obtain ⟨⟨⟨a0, a1⟩, a2⟩, a3⟩ := this
  have : ∀ a : L, pc (nib f a) = ev g.1 a := forall4.2 ⟨a0, a1, a2, a3⟩
  exact this a

end Cactus
