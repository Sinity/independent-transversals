import CacLaw

/-!
# Codes of links and laws, and the check of one law

A link is a number below 2^16: bit `4a+b` is the conflict between the label `a` of the first and `b`
of the second row. A run is a list of links.
-/

namespace Cactus
open Finset

/-- conflicts of the label `a` -/
def nib (c a : ℕ) : ℕ := (Nat.shiftRight c (Nat.mul 4 a)) % 16

def lk (c : ℕ) : Lk := fun a b => Nat.testBit (nib c a) b

/-- the links of a run -/
def dec (l : List ℕ) (i : ℕ) : Lk := lk (l.getD i 0)

lemma nib_lt (c a : ℕ) : nib c a < 16 := Nat.mod_lt _ (by decide)

/-- conflicts of the label `b` of the second row -/
def col (c : ℕ) (b : ℕ) : ℕ :=
  (if Nat.testBit (nib c 0) b then 1 else 0) + (if Nat.testBit (nib c 1) b then 2 else 0)
    + (if Nat.testBit (nib c 2) b then 4 else 0) + (if Nat.testBit (nib c 3) b then 8 else 0)

lemma col_aux : ∀ x y z w : Bool, ∀ a : L, Nat.testBit ((if x then 1 else 0) + (if y then 2 else 0)
    + (if z then 4 else 0) + (if w then 8 else 0)) a = (![x, y, z, w] a : Bool) := by decide

lemma testBit_col (c : ℕ) (b a : L) : Nat.testBit (col c b) a = lk c a b := by
  unfold col
  rw [col_aux]
  fin_cases a <;> rfl

/-- number of bits -/
def pc (m : ℕ) : ℕ :=
  (if Nat.testBit m 0 then 1 else 0) + (if Nat.testBit m 1 then 1 else 0)
    + (if Nat.testBit m 2 then 1 else 0) + (if Nat.testBit m 3 then 1 else 0)

lemma dout_lk (c : ℕ) (a : L) : dout (lk c) a = pc (nib c a) := by
  unfold dout
  rw [card_filter, Fin.sum_univ_four]
  rfl

lemma din_lk (c : ℕ) (b : L) : din (lk c) b = pc (col c b) := by
  unfold din
  rw [card_filter, Fin.sum_univ_four]
  simp only [← testBit_col]
  rfl

/-- hosts of a row between two links -/
def hb (c c' a : ℕ) : Bool := Nat.beq (pc (col c a)) 0 && Nat.beq (pc (nib c' a)) 0

lemma hb_spec {l : List ℕ} {i : ℕ} (a : L) :
    hb (l.getD i 0) (l.getD (i + 1) 0) a = decide (a ∈ hst (dec l) (i + 1)) := by
  rw [Bool.eq_iff_iff, decide_eq_true_eq, mem_hst_iff, Nat.add_sub_cancel]
  unfold hb dec
  rw [din_lk, dout_lk, Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq]

/-- the weights of the rows of a run -/
def Es : List ℕ → List (List Q4)
  | c :: c' :: l => exq (hb c c' 0) (hb c c' 1) (hb c c' 2) (hb c c' 3) :: Es (c' :: l)
  | _ => []

lemma Es_eq (k : ℕ) (l : List ℕ) (h : l.length = k + 1) :
    Es l = List.ofFn fun t : Fin k => exq (decide (0 ∈ hst (dec l) (ps k t)))
      (decide (1 ∈ hst (dec l) (ps k t))) (decide (2 ∈ hst (dec l) (ps k t)))
      (decide (3 ∈ hst (dec l) (ps k t))) := by
  induction k generalizing l with
  | zero =>
    match l, h with
    | [c], _ => rfl
  | succ k ih =>
    match l, h with
    | c :: c' :: l, h =>
      have := ih (c' :: l) (by simpa using h)
      rw [Es, List.ofFn_succ, this]
      refine congrArg₂ List.cons ?_ rfl
      · have := fun a : L => hb_spec (l := c :: c' :: l) (i := 0) a
        simp only [List.getD_cons_zero, zero_add, List.getD_cons_succ] at this
        have h' : ps (k + 1) (0 : Fin (k + 1)) = 1 := rfl
        rw [h', ← this 0, ← this 1, ← this 2, ← this 3]
        rfl

/-! ### Laws as numbers -/

/-- the block of the label `a` -/
def blk (m N : ℕ) : L → ℕ := ![N % m, N / m % m, N / m / m % m, N / m / m / m]

/-- the law with the code `N` -/
def dcd (β : ℕ) : ℕ → ℕ → List L → ℕ
  | 0, N, [] => N
  | k + 1, N, a :: z => dcd β k (blk (β ^ 4 ^ k) N a) z
  | _, _, _ => 0

lemma hd_dcd (β k N : ℕ) (a : L) : hd (dcd β (k + 1) N) a = dcd β k (blk (β ^ 4 ^ k) N a) := rfl

lemma enc_dcd {β : ℕ} (k : ℕ) {N : ℕ} (h : N < β ^ 4 ^ k) : enc β k (dcd β k N) = N := by
  induction k generalizing N with
  | zero => rfl
  | succ k ih =>
    rw [enc]
    simp only [hd_dcd]
    set m := β ^ 4 ^ k with hm
    have m0 : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · rw [pow_succ, pow_mul, ← hm, h0] at h; simp at h
      · exact h0
    have h3 : N / m / m / m < m := by
      rw [pow_succ, pow_mul, ← hm] at h
      rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
      refine Nat.div_lt_of_lt_mul ?_
      calc N < m ^ 4 := h
        _ = _ := by ring
    rw [ih (N := blk m N 0) (Nat.mod_lt _ m0), ih (N := blk m N 1) (Nat.mod_lt _ m0),
      ih (N := blk m N 2) (Nat.mod_lt _ m0), ih (N := blk m N 3) h3]
    simp only [blk, Matrix.cons_val]
    rw [Nat.mod_add_div, Nat.mod_add_div, Nat.mod_add_div]

/-- block sizes -/
def szs (β : ℕ) : ℕ → List ℕ
  | 0 => []
  | k + 1 => Nat.pow β (Nat.pow 4 k) :: szs β k

/-- total mass -/
def ms : List ℕ → ℕ → ℕ
  | [], N => N
  | m :: r, N => match N with
    | 0 => 0
    | n + 1 => ms r ((n + 1) % m) + ms r ((n + 1) / m % m) + ms r ((n + 1) / m / m % m)
        + ms r ((n + 1) / m / m / m)

lemma ms_zero (r : List ℕ) : ms r 0 = 0 := by cases r <;> rfl

lemma blk_zero (m : ℕ) (a : L) : blk m 0 a = 0 := by fin_cases a <;> simp [blk]

lemma dcd_zero (β k : ℕ) (z : List L) : dcd β k 0 z = 0 := by
  induction k generalizing z with
  | zero => cases z <;> rfl
  | succ k ih => cases z with
    | nil => rfl
    | cons a z => rw [dcd, blk_zero, ih]

lemma ms_spec (β k N : ℕ) : ms (szs β k) N = sw k (dcd β k N) := by
  induction k generalizing N with
  | zero => rfl
  | succ k ih =>
    rw [szs, sw]
    simp only [hd_dcd, ← ih]
    cases N with
    | zero => simp [ms, blk_zero, ms_zero]
    | succ n => rw [ms, Fin.sum_univ_four]; rfl

/-- the word `z` has no conflict: `p`, `q` are the labels of the first and last row that are
blocked from outside, `cs` the links between the rows -/
def LW : List ℕ → ℕ → ℕ → List L → Prop
  | [], q, p, [a] => Nat.testBit p a = false ∧ Nat.testBit q a = false
  | c :: cs, q, p, a :: z => Nat.testBit p a = false ∧ LW cs q (nib c a) z
  | _, _, _, _ => False

/-- all words with positive probability have no conflict -/
def lg : List ℕ → List ℕ → ℕ → ℕ → ℕ → Bool
  | [], m :: _, q, p, N =>
    (Nat.beq (N % m) 0 || !(Nat.testBit p 0 || Nat.testBit q 0)) &&
    (Nat.beq (N / m % m) 0 || !(Nat.testBit p 1 || Nat.testBit q 1)) &&
    (Nat.beq (N / m / m % m) 0 || !(Nat.testBit p 2 || Nat.testBit q 2)) &&
    (Nat.beq (N / m / m / m) 0 || !(Nat.testBit p 3 || Nat.testBit q 3))
  | c :: cs, m :: r, q, p, N =>
    (Nat.beq (N % m) 0 || !Nat.testBit p 0 && lg cs r q (nib c 0) (N % m)) &&
    (Nat.beq (N / m % m) 0 || !Nat.testBit p 1 && lg cs r q (nib c 1) (N / m % m)) &&
    (Nat.beq (N / m / m % m) 0 || !Nat.testBit p 2 && lg cs r q (nib c 2) (N / m / m % m)) &&
    (Nat.beq (N / m / m / m) 0 || !Nat.testBit p 3 && lg cs r q (nib c 3) (N / m / m / m))
  | _, _, _, _, _ => false

lemma lg_spec {β k : ℕ} {cs : List ℕ} (hk : cs.length = k) {q p N : ℕ}
    (h : lg cs (szs β (k + 1)) q p N = true) (z : List L) (hz : z.length = k + 1)
    (h0 : dcd β (k + 1) N z ≠ 0) : LW cs q p z := by
  induction k generalizing cs p N z with
  | zero =>
    match cs, hk, z, hz with
    | [], _, [a], _ =>
      have hb : ¬ blk (β ^ 4 ^ 0) N a = 0 := h0
      simp only [lg, szs, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, Bool.not_eq_true',
        Bool.or_eq_false_iff] at h
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
      fin_cases a
      exacts [h1.resolve_left hb, h2.resolve_left hb, h3.resolve_left hb, h4.resolve_left hb]
  | succ k ih =>
    match cs, hk, z, hz with
    | c :: cs, hk, a :: z, hz =>
      have h0' : dcd β (k + 1) (blk (β ^ 4 ^ (k + 1)) N a) z ≠ 0 := h0
      have hb : ¬ blk (β ^ 4 ^ (k + 1)) N a = 0 := fun h => h0' (by rw [h, dcd_zero])
      have hk : cs.length = k := by simpa using hk
      replace hz : z.length = k + 1 := by simpa using hz
      rw [szs] at h
      simp only [lg, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, Bool.not_eq_true'] at h
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
      fin_cases a
      · have := h1.resolve_left hb; exact ⟨this.1, ih hk this.2 z ‹_› h0'⟩
      · have := h2.resolve_left hb; exact ⟨this.1, ih hk this.2 z ‹_› h0'⟩
      · have := h3.resolve_left hb; exact ⟨this.1, ih hk this.2 z ‹_› h0'⟩
      · have := h4.resolve_left hb; exact ⟨this.1, ih hk this.2 z ‹_› h0'⟩

lemma LW_get {k : ℕ} {cs : List ℕ} (hk : cs.length = k) {q p : ℕ} (z : Fin (k + 1) → L)
    (h : LW cs q p (List.ofFn z)) : Nat.testBit p (z 0) = false ∧
      (∀ i : Fin k, lk (cs.getD i 0) (z i.castSucc) (z i.succ) = false) ∧
      Nat.testBit q (z (Fin.last k)) = false := by
  induction k generalizing cs p with
  | zero =>
    match cs, hk with
    | [], _ => rw [List.ofFn_succ, List.ofFn_zero] at h; exact ⟨h.1, fun i => i.elim0, h.2⟩
  | succ k ih =>
    match cs, hk with
    | c :: cs, hk =>
      rw [List.ofFn_succ] at h
      obtain ⟨h1, h2⟩ := h
      obtain ⟨g1, g2, g3⟩ := ih (by simpa using hk) _ h2
      refine ⟨h1, fun i => ?_, g3⟩
      refine Fin.cases ?_ (fun i => ?_) i
      · exact g1
      · exact g2 i

/-- a run is its first link, the inner links and the last link -/
lemma legal_of_LW {k : ℕ} {l : List ℕ} (hl : l.length = k + 2) {a c : L} (z : Fin (k + 1) → L)
    (h : LW (l.tail.dropLast) (col (l.getD (k + 1) 0) c) (nib (l.getD 0 0) a) (List.ofFn z)) :
    Legal (ps (k + 1)) (k + 1) (dec l) a c z := by
  have hk : l.tail.dropLast.length = k := by simp [hl]
  obtain ⟨g1, g2, g3⟩ := LW_get hk z h
  have e : ∀ i < k, l.tail.dropLast.getD i 0 = l.getD (i + 1) 0 := fun i hi => by
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
    simp
  refine ⟨fun j hj => ?_, fun j j' hj => ?_, fun j hj => ?_⟩
  · have : j = 0 := Fin.ext (by unfold ps at hj; simpa using hj)
    subst this; exact g1
  · unfold ps at hj
    have := g2 ⟨j, by omega⟩
    rw [e _ (by exact (show (j : ℕ) < k by omega))] at this
    have e1 : (⟨j, by omega⟩ : Fin k).castSucc = j := rfl
    have e2 : (⟨j, by omega⟩ : Fin k).succ = j' := Fin.ext (by simp; omega)
    rw [e1, e2] at this
    exact this
  · have : j = Fin.last k := Fin.ext (by unfold ps at hj; simpa using hj)
    subst this
    rw [testBit_col] at g3
    exact g3

/-! ### All costs of a pair of laws -/

/-- base for the costs -/
def bsB (k D : ℕ) : ℕ := Nat.pow 2 (Nat.log2 (Nat.mul (Nat.pow 8 k) (Nat.mul D D)) + 1)

lemma lt_bsB (k D : ℕ) : 8 ^ k * (D * D) < bsB k D := Nat.lt_log2_self

/-- base for the laws -/
def bsb (D : ℕ) : ℕ := Nat.pow 2 (Nat.log2 D + 1)

lemma lt_bsb (D : ℕ) : D < bsb D := Nat.lt_log2_self

/-- the costs for a choice of weights, all at once -/
lemma costs_eq {k D : ℕ} {l : List ℕ} (hl : l.length = k + 1) {f g : List L → ℕ}
    (hf : sw k f ≤ D) (hg : sw k g ≤ D) :
    bil (mk (bsb D) (bsB k D) (Es l)).1 (enc (bsb D) k f) (enc (bsb D) k g)
        = pack (bsB k D) ((ch (Es l)).map fun cs => cv cs f g) ∧
      ∀ c ∈ (ch (Es l)).map (fun cs => cv cs f g), c < bsB k D := by
  have hE : (Es l).length = k := by rw [Es_eq k l hl]; simp
  constructor
  · have := bil_eq (B := bsB k D) (Es l) (β := bsb D) (f := f) (g := g)
      (by rw [hE]; exact hf.trans_lt (lt_bsb D)) (by rw [hE]; exact hg.trans_lt (lt_bsb D))
    rwa [hE] at this
  · intro c hc
    rw [List.mem_map] at hc
    obtain ⟨cs, hcs, rfl⟩ := hc
    have le := cv_le cs (ch_le (fun E hE' => ?_) hcs) f g
    · rw [ch_len hcs, hE] at le
      exact le.trans_lt ((Nat.mul_le_mul_left _ (Nat.mul_le_mul hf hg)).trans_lt (lt_bsB k D))
    · rw [Es_eq k l hl, List.mem_ofFn] at hE'
      obtain ⟨t, rfl⟩ := hE'
      exact exq_le _ _ _ _

/-- the choice of extreme weights that belongs to a real choice -/
lemma exists_choice {k : ℕ} {l : List ℕ} (hl : l.length = k + 1) {κ : Fin k → Option (L → ℝ)}
    (hκ : ∀ j w, κ j = some w → Xt (hst (dec l) (ps k j)) w) (ne : Ne κ) :
    ∃ cs : Fin k → Option Q4, κ = kq cs ∧
      List.ofFn cs ∈ (ch (Es l)).take ((ch (Es l)).length - 1) := by
  have : ∀ j, ∃ o : Option Q4, κ j = o.map (fun e a => (ev e a : ℝ) / 6) ∧
      ∀ e, o = some e → e ∈ exq (decide (0 ∈ hst (dec l) (ps k j)))
        (decide (1 ∈ hst (dec l) (ps k j))) (decide (2 ∈ hst (dec l) (ps k j)))
        (decide (3 ∈ hst (dec l) (ps k j))) := by
    intro j
    cases e : κ j with
    | none => exact ⟨none, rfl, fun _ h => by cases h⟩
    | some w =>
      obtain ⟨e', he, h⟩ := exq_spec (hκ j w e)
      exact ⟨some e', by rw [h]; rfl, fun _ h => by cases h; exact he⟩
  choose cs h1 h2 using this
  refine ⟨cs, funext h1, ?_⟩
  obtain ⟨j, hj⟩ := ne
  obtain ⟨e, he⟩ : ∃ e, cs j = some e := by
    cases h : cs j with
    | none => rw [h1, h] at hj; exact absurd rfl hj
    | some e => exact ⟨e, rfl⟩
  refine mem_take (e := e) ?_ (by rw [← he, List.mem_ofFn]; exact ⟨j, rfl⟩)
  rw [Es_eq k l hl]
  exact mem_ch _ cs h2

end Cactus
