import CacCycle

/-!
# Integer costs

Laws of `k` rows are functions on words (lists of labels) with values in `ℕ`. They are stored as one
number `enc β k f` with the digits `f z` in base `β`; the first row is the most significant one.
`bil` computes all costs of a pair of laws at once, for no weight, the weight 1 and the weights
`W_A` in each row. The result has the costs as digits in base `B`.
-/

namespace Cactus
open Finset

/-- four values -/
abbrev Q4 := ℕ × ℕ × ℕ × ℕ

def ev (e : Q4) : L → ℕ := ![e.1, e.2.1, e.2.2.1, e.2.2.2]

/-- rows of the computation: weights, block size and width of the result of the remaining rows -/
def mk (β B : ℕ) : List (List Q4) → List (List Q4 × ℕ × ℕ) × ℕ
  | [] => ([], 1)
  | E :: R => match mk β B R with
    | (r, c) => ((E, Nat.pow β (Nat.pow 4 r.length), Nat.pow B c) :: r, Nat.mul (E.length + 1) c)

def bil : List (List Q4 × ℕ × ℕ) → ℕ → ℕ → ℕ
  | [], N, M => Nat.mul N M
  | (E, m, w) :: R, N, M =>
    match Nat.mul N M with
    | 0 => 0
    | _ + 1 =>
      let n0 := N % m; let n1 := N / m % m; let n2 := N / m / m % m; let n3 := N / m / m / m
      let m0 := M % m; let m1 := M / m % m; let m2 := M / m / m % m; let m3 := M / m / m / m
      let b0 := bil R n0 m0; let b1 := bil R n1 m1; let b2 := bil R n2 m2; let b3 := bil R n3 m3
      E.foldr (fun e acc => acc * w + (e.1 * b0 + e.2.1 * b1 + e.2.2.1 * b2 + e.2.2.2 * b3))
        (3 * bil R (n0 + n1 + n2 + n3) (m0 + m1 + m2 + m3))

/-! ### Meaning -/

/-- a law with the first label fixed -/
def hd (f : List L → ℕ) (a : L) (z : List L) : ℕ := f (a :: z)

/-- sum over all words of length `k` -/
def sw : ℕ → (List L → ℕ) → ℕ
  | 0, f => f []
  | k + 1, f => ∑ a, sw k (hd f a)

def enc (β : ℕ) : ℕ → (List L → ℕ) → ℕ
  | 0, f => f []
  | k + 1, f => enc β k (hd f 0) + β ^ 4 ^ k * (enc β k (hd f 1) + β ^ 4 ^ k * (enc β k (hd f 2)
      + β ^ 4 ^ k * enc β k (hd f 3)))

/-- the law without the first row -/
def tl (f : List L → ℕ) (z : List L) : ℕ := ∑ a, hd f a z

/-- all choices of nothing or a weight in each row -/
def ch : List (List Q4) → List (List (Option Q4))
  | [] => [[]]
  | E :: R => (E.flatMap fun e => (ch R).map (some e :: ·)) ++ (ch R).map (none :: ·)

/-- the cost for a choice -/
def cv : List (Option Q4) → (List L → ℕ) → (List L → ℕ) → ℕ
  | [], f, g => f [] * g []
  | none :: cs, f, g => 3 * cv cs (tl f) (tl g)
  | some e :: cs, f, g => ∑ a, ev e a * cv cs (hd f a) (hd g a)

def pack (B : ℕ) (l : List ℕ) : ℕ := l.foldr (fun c acc => c + B * acc) 0

lemma pack_cons (B c : ℕ) (l : List ℕ) : pack B (c :: l) = c + B * pack B l := rfl

lemma pack_append (B : ℕ) (l l' : List ℕ) :
    pack B (l ++ l') = pack B l + B ^ l.length * pack B l' := by
  induction l with
  | nil => simp [pack]
  | cons c l ih => rw [List.cons_append, pack_cons, pack_cons, ih, List.length_cons]; ring

lemma pack_four {X : Type*} (B e0 e1 e2 e3 : ℕ) (l : List X) (F0 F1 F2 F3 : X → ℕ) :
    pack B (l.map fun c => e0 * F0 c + e1 * F1 c + e2 * F2 c + e3 * F3 c)
      = e0 * pack B (l.map F0) + e1 * pack B (l.map F1) + e2 * pack B (l.map F2)
        + e3 * pack B (l.map F3) := by
  induction l with
  | nil => simp [pack]
  | cons c l ih => simp only [List.map_cons, pack_cons, ih]; ring

lemma pack_mul {X : Type*} (B e : ℕ) (l : List X) (F : X → ℕ) :
    pack B (l.map fun c => e * F c) = e * pack B (l.map F) := by
  induction l with
  | nil => simp [pack]
  | cons c l ih => simp only [List.map_cons, pack_cons, ih]; ring

lemma pack_zero {X : Type*} (B : ℕ) (l : List X) {F : X → ℕ} (h : ∀ x, F x = 0) :
    pack B (l.map F) = 0 := by
  induction l with
  | nil => simp [pack]
  | cons c l ih => simp only [List.map_cons, pack_cons, ih, h]; ring

lemma mk_snd (β B : ℕ) (R : List (List Q4)) : (mk β B R).2 = (ch R).length := by
  induction R with
  | nil => rfl
  | cons E R ih =>
    change (E.length + 1) * (mk β B R).2 = _
    simp [ch, ih, List.length_flatMap]
    ring

lemma mk_len (β B : ℕ) (R : List (List Q4)) : (mk β B R).1.length = R.length := by
  induction R with
  | nil => rfl
  | cons E R ih => change (mk β B R).1.length + 1 = _; rw [ih]; rfl

lemma mk_cons (β B : ℕ) (E : List Q4) (R : List (List Q4)) :
    (mk β B (E :: R)).1 = (E, β ^ 4 ^ R.length, B ^ (ch R).length) :: (mk β B R).1 := by
  change (E, β ^ 4 ^ (mk β B R).1.length, B ^ (mk β B R).2) :: (mk β B R).1 = _
  rw [mk_len, mk_snd]

lemma hd_le_sw (k : ℕ) (f : List L → ℕ) (a : L) : sw k (hd f a) ≤ sw (k + 1) f :=
  single_le_sum (f := fun a => sw k (hd f a)) (fun _ _ => Nat.zero_le _) (mem_univ a)

lemma sw_add (k : ℕ) (f g : List L → ℕ) : sw k (fun z => f z + g z) = sw k f + sw k g := by
  induction k generalizing f g with
  | zero => rfl
  | succ k ih =>
    simp only [sw, ← sum_add_distrib]
    exact sum_congr rfl fun a _ => ih _ _

lemma sw_tl (k : ℕ) (f : List L → ℕ) : sw k (tl f) = sw (k + 1) f := by
  have : tl f = fun z => (hd f 0 z + hd f 1 z) + (hd f 2 z + hd f 3 z) := by
    funext z; simp only [tl, Fin.sum_univ_four]; ring
  rw [this, sw_add, sw_add, sw_add]
  simp only [sw, Fin.sum_univ_four]; ring

lemma enc_add (β k : ℕ) (f g : List L → ℕ) :
    enc β k (fun z => f z + g z) = enc β k f + enc β k g := by
  induction k generalizing f g with
  | zero => rfl
  | succ k ih =>
    have h : ∀ a, hd (fun z => f z + g z) a = fun z => hd f a z + hd g a z := fun a => rfl
    simp only [enc, h, ih]; ring

lemma enc_tl (β k : ℕ) (f : List L → ℕ) : enc β k (tl f)
    = enc β k (hd f 0) + enc β k (hd f 1) + enc β k (hd f 2) + enc β k (hd f 3) := by
  have : tl f = fun z => (hd f 0 z + hd f 1 z) + (hd f 2 z + hd f 3 z) := by
    funext z; simp only [tl, Fin.sum_univ_four]; ring
  rw [this, enc_add, enc_add, enc_add]; ring

lemma lt4 {m x0 x1 x2 x3 : ℕ} (h0 : x0 < m) (h1 : x1 < m) (h2 : x2 < m) (h3 : x3 < m) :
    x0 + m * (x1 + m * (x2 + m * x3)) < m ^ 4 := by
  have a : x2 + m * x3 < m * m := by nlinarith
  have b : x1 + m * (x2 + m * x3) < m * (m * m) := by nlinarith
  have c : x0 + m * (x1 + m * (x2 + m * x3)) < m * (m * (m * m)) := by nlinarith
  calc _ < _ := c
    _ = _ := by ring

lemma enc_lt {β : ℕ} (k : ℕ) {f : List L → ℕ} (h : sw k f < β) : enc β k f < β ^ 4 ^ k := by
  induction k generalizing f with
  | zero => simpa [enc, sw] using h
  | succ k ih =>
    have := fun a => ih ((hd_le_sw k f a).trans_lt h)
    rw [pow_succ 4 k, pow_mul]
    exact lt4 (this 0) (this 1) (this 2) (this 3)

lemma blocks {m x0 x1 x2 x3 : ℕ} (h0 : x0 < m) (h1 : x1 < m) (h2 : x2 < m) :
    (x0 + m * (x1 + m * (x2 + m * x3))) % m = x0 ∧
    (x0 + m * (x1 + m * (x2 + m * x3))) / m % m = x1 ∧
    (x0 + m * (x1 + m * (x2 + m * x3))) / m / m % m = x2 ∧
    (x0 + m * (x1 + m * (x2 + m * x3))) / m / m / m = x3 := by
  have hm : 0 < m := by omega
  have d : ∀ x y, x < m → (x + m * y) / m = y := fun x y h => by
    rw [Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt h, zero_add]
  have r : ∀ x y, x < m → (x + m * y) % m = x := fun x y h => by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]
  rw [d _ _ h0, d _ _ h1, d _ _ h2, r _ _ h0, r _ _ h1, r _ _ h2]
  exact ⟨rfl, rfl, rfl, rfl⟩

lemma enc_zero (β k : ℕ) {f : List L → ℕ} (h : enc β k f = 0) (hβ : 0 < β) (z : List L)
    (hz : z.length = k) : f z = 0 := by
  induction k generalizing f z with
  | zero => rw [List.length_eq_zero_iff.1 hz]; exact h
  | succ k ih =>
    obtain ⟨a, z, rfl⟩ : ∃ a w, z = a :: w := by
      cases z with
      | nil => simp at hz
      | cons a w => exact ⟨a, w, rfl⟩
    replace hz : z.length = k := by simpa using hz
    have p : 0 < β ^ 4 ^ k := by positivity
    simp only [enc, Nat.add_eq_zero_iff, Nat.mul_eq_zero, p.ne', false_or] at h
    fin_cases a
    exacts [ih h.1 z ‹_›, ih h.2.1 z ‹_›, ih h.2.2.1 z ‹_›, ih h.2.2.2 z ‹_›]

lemma cv_zero (cs : List (Option Q4)) {f g : List L → ℕ}
    (h : (∀ z, z.length = cs.length → f z = 0) ∨ ∀ z, z.length = cs.length → g z = 0) :
    cv cs f g = 0 := by
  induction cs generalizing f g with
  | nil => rcases h with h | h <;> simp [cv, h [] rfl]
  | cons o cs ih =>
    have h' : ∀ a, (∀ z, z.length = cs.length → hd f a z = 0) ∨
        ∀ z, z.length = cs.length → hd g a z = 0 := fun a =>
      h.imp (fun h z hz => h _ (by simp [hz])) (fun h z hz => h _ (by simp [hz]))
    cases o with
    | none =>
      simp only [cv, Nat.mul_eq_zero, OfNat.ofNat_ne_zero, false_or]
      refine ih (h.imp (fun h z hz => ?_) fun h z hz => ?_) <;>
        exact sum_eq_zero fun a _ => h _ (by simp [hz])
    | some e => exact sum_eq_zero fun a _ => by rw [ih (h' a), mul_zero]

lemma ch_len {R : List (List Q4)} {cs : List (Option Q4)} (h : cs ∈ ch R) :
    cs.length = R.length := by
  induction R generalizing cs with
  | nil => simp [ch] at h; simp [h]
  | cons E R ih =>
    simp only [ch, List.mem_append, List.mem_flatMap, List.mem_map] at h
    rcases h with ⟨e, _, x, hx, rfl⟩ | ⟨x, hx, rfl⟩ <;> simp [ih hx]

/-- `bil` computes all costs. -/
theorem bil_eq {β B : ℕ} (R : List (List Q4)) {f g : List L → ℕ} (hf : sw R.length f < β)
    (hg : sw R.length g < β) :
    bil (mk β B R).1 (enc β R.length f) (enc β R.length g)
      = pack B ((ch R).map fun cs => cv cs f g) := by
  induction R generalizing f g with
  | nil => simp [mk, bil, ch, cv, pack, enc]
  | cons E R ih =>
    rw [mk_cons]
    unfold bil
    have hβ : 0 < β := by omega
    split
    · rename_i h
      symm
      have h' : (∀ z, z.length = R.length + 1 → f z = 0) ∨ ∀ z, z.length = R.length + 1 → g z = 0 :=
        (Nat.mul_eq_zero.1 h).imp (enc_zero β _ · hβ) (enc_zero β _ · hβ)
      have : ∀ cs ∈ ch (E :: R), cv cs f g = 0 := fun cs hcs => cv_zero cs (by
        rw [ch_len hcs]; exact h')
      rw [List.map_congr_left this]
      exact pack_zero B _ fun _ => rfl
    · rename_i h1
      clear h1
      have lf := fun a => (hd_le_sw R.length f a).trans_lt hf
      have lg := fun a => (hd_le_sw R.length g a).trans_lt hg
      have bf := blocks (x3 := enc β R.length (hd f 3)) (enc_lt _ (lf 0)) (enc_lt _ (lf 1))
        (enc_lt _ (lf 2))
      have bg := blocks (x3 := enc β R.length (hd g 3)) (enc_lt _ (lg 0)) (enc_lt _ (lg 1))
        (enc_lt _ (lg 2))
      simp only [List.length_cons, enc, bf.1, bf.2.1, bf.2.2.1, bf.2.2.2, bg.1, bg.2.1, bg.2.2.1,
        bg.2.2.2]
      rw [← enc_tl, ← enc_tl, ih (lf 0) (lg 0), ih (lf 1) (lg 1), ih (lf 2) (lg 2),
        ih (lf 3) (lg 3), ih (by rw [sw_tl]; exact hf) (by rw [sw_tl]; exact hg), ← pack_mul]
      clear bf bg lf lg hf hg ih
      induction E with
      | nil => simp [ch, cv, Function.comp_def]
      | cons e E ihE =>
        rw [List.foldr_cons, ihE, ← pack_four]
        simp only [ch, List.flatMap_cons, List.append_assoc, List.map_append (l₁ := (ch R).map _)]
        rw [pack_append]
        simp only [List.map_map, List.length_map, Function.comp_def, cv, Fin.sum_univ_four]
        rw [add_comm, mul_comm]
        rfl

end Cactus
