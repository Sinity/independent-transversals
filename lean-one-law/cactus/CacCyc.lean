import CacWin

/-!
# The check of a law of a cycle

The data are the links, the denominator `D`, the labels of the root with two conflicts and the codes
of the four laws, one for each label of the root. The ten forms `K(a,b)` are computed for all extreme
weights at once and tested with Lemma 6.5 of the paper for `t = 1/5, 1/4, 1`.
-/

namespace Cactus
open Finset

/-- Lemma 6.5 for the function `w/U`; `d` says which labels are in the set -/
def wtB (U : ℕ) (d0 d1 d2 d3 : Bool) (w0 w1 w2 w3 : ℕ) : Bool :=
  let t := fun (d : Bool) w => if d then U else 3 * (U - w)
  let s := min U (min (min (t d0 w0) (t d1 w1)) (min (t d2 w2) (t d3 w3)))
  let c := fun (d : Bool) w => if d then Nat.ble (3 * w) (3 * U + s) else Nat.ble w U
  let r := fun (d : Bool) w => if d then 3 * w + s - 3 * U else 0
  c d0 w0 && c d1 w1 && c d2 w2 && c d3 w3 && Nat.ble (r d0 w0 + r d1 w1 + r d2 w2 + r d3 w3) (4 * s)

lemma wtB_spec {U : ℕ} (U0 : 0 < U) {d : L → Bool} {w : L → ℕ}
    (h : wtB U (d 0) (d 1) (d 2) (d 3) (w 0) (w 1) (w 2) (w 3) = true) :
    Wt {a | d a = true} fun a => (w a : ℝ) / U := by
  have U1 : (0 : ℝ) < U := by exact_mod_cast U0
  unfold wtB at h
  extract_lets t s c r at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨c0, c1⟩, c2⟩, c3⟩, hs⟩ := h
  have hc : ∀ a, c (d a) (w a) = true := forall4.2 ⟨c0, c1, c2, c3⟩
  have hsU : s ≤ U := min_le_left _ _
  have hst : ∀ a, s ≤ t (d a) (w a) := forall4.2
    ⟨(min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  have hr : ∑ a, r (d a) (w a) ≤ 4 * s := by rw [Fin.sum_univ_four]; exact Nat.le_of_ble_eq_true hs
  have hsR : (s : ℝ) ≤ U := by exact_mod_cast hsU
  refine wt_of_sigma (fun a => by positivity) (s / U) (by positivity) ((div_le_one U1).2 hsR)
    (fun a ha => ?_) (fun a ha => ?_) ?_
  · have hd : d a = false := by simpa using ha
    have h1 := hc a; have h2 := hst a
    simp only [c, t, hd] at h1 h2
    have h1 := Nat.le_of_ble_eq_true h1
    have h3 : 3 * w a + s ≤ 3 * U := by simp only [Bool.false_eq_true, ite_false] at h2; omega
    have h3 : (3 : ℝ) * w a + s ≤ 3 * U := by exact_mod_cast h3
    rw [div_div, le_sub_iff_add_le, div_add_div _ _ U1.ne' (by positivity), div_le_one (by positivity)]
    nlinarith
  · have hd : d a = true := by simpa using ha
    have h1 := hc a
    simp only [c, hd, ite_true] at h1
    have h1 := Nat.le_of_ble_eq_true h1
    have h1 : (3 : ℝ) * w a ≤ 3 * U + s := by exact_mod_cast h1
    rw [le_div_iff₀ U1]
    have : 3 * ((w a : ℝ) / U - 1) * U = 3 * w a - 3 * U := by field_simp
    rw [this]; linarith
  · have e : ∀ a ∈ ({a | d a = true} : Finset L), max 0 ((3 * ((w a : ℝ) / U - 1) + s / U) / 2)
        = (r (d a) (w a) : ℝ) / (2 * U) := by
      intro a ha
      have hd : d a = true := by simpa using ha
      simp only [r, hd, ite_true]
      have e1 : (3 * ((w a : ℝ) / U - 1) + s / U) / 2 = (3 * w a + s - 3 * U) / (2 * U) := by
        field_simp; ring
      rw [e1]
      rcases le_total (3 * U) (3 * w a + s) with h | h
      · rw [Nat.cast_sub h]
        push_cast
        have h' : (3 : ℝ) * U ≤ 3 * w a + s := by exact_mod_cast h
        exact max_eq_right (div_nonneg (by linarith) (by positivity))
      · rw [Nat.sub_eq_zero_of_le h]
        have h' : (3 : ℝ) * w a + s ≤ 3 * U := by exact_mod_cast h
        rw [Nat.cast_zero, zero_div]
        exact max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
    rw [sum_congr rfl e, ← sum_div, div_le_iff₀ (by positivity)]
    have h1 : ∑ a ∈ ({a | d a = true} : Finset L), (r (d a) (w a) : ℝ) ≤ ∑ a, (r (d a) (w a) : ℝ) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity
    have h2 : ∑ a, (r (d a) (w a) : ℝ) ≤ 4 * s := by exact_mod_cast hr
    calc _ ≤ _ := h1.trans h2
      _ = 2 * (s / U) * (2 * U) := by field_simp; ring

/-- (R3) for `t = 1/τ` -/
def r3 (U : ℕ) (d0 d1 d2 d3 : Bool) (k00 k01 k02 k03 k11 k12 k13 k22 k23 k33 τ : ℕ) : Bool :=
  let x := fun k => τ * k - (τ - 1) * U
  wtB (2 * U) d0 d1 d2 d3 (x k00 + x k01 + x k02 + x k03) (x k01 + x k11 + x k12 + x k13)
    (x k02 + x k12 + x k22 + x k23) (x k03 + x k13 + x k23 + x k33)

/-- (R1), (R2) and (R3) for one matrix `K/U` -/
def okK (U : ℕ) (d0 d1 d2 d3 : Bool) : List ℕ → Bool
  | [k00, k01, k02, k03, k11, k12, k13, k22, k23, k33] =>
    Nat.ble (k00 + k11 + k22 + k33 + 2 * (k01 + k02 + k03 + k12 + k13 + k23)) (8 * U) &&
    ((Nat.ble k00 U && Nat.ble k11 U && Nat.ble k22 U && Nat.ble k33 U && Nat.ble k01 U &&
        Nat.ble k02 U && Nat.ble k03 U && Nat.ble k12 U && Nat.ble k13 U && Nat.ble k23 U) ||
      (wtB U d0 d1 d2 d3 k00 k11 k22 k33 &&
        (r3 U d0 d1 d2 d3 k00 k01 k02 k03 k11 k12 k13 k22 k23 k33 5 ||
          r3 U d0 d1 d2 d3 k00 k01 k02 k03 k11 k12 k13 k22 k23 k33 4 ||
          r3 U d0 d1 d2 d3 k00 k01 k02 k03 k11 k12 k13 k22 k23 k33 1)))
  | _ => false

def ix : List (L × L) :=
  [(0, 0), (0, 1), (0, 2), (0, 3), (1, 1), (1, 2), (1, 3), (2, 2), (2, 3), (3, 3)]

lemma qf_u1 (M : L → L → ℝ) (a : L) : qf M (u1 a) = M a a := by
  unfold qf bf u1
  simp

lemma r3_spec {U : ℕ} (U0 : 0 < U) {d : L → Bool} {K : L → L → ℕ} (sy : ∀ a b, K a b = K b a)
    {τ : ℕ} (τ0 : 1 ≤ τ) (h : r3 U (d 0) (d 1) (d 2) (d 3) (K 0 0) (K 0 1) (K 0 2) (K 0 3) (K 1 1)
      (K 1 2) (K 1 3) (K 2 2) (K 2 3) (K 3 3) τ = true) :
    R3 {a | d a = true} (qf fun a b => (K a b : ℝ) / U) := by
  have U1 : (0 : ℝ) < U := by exact_mod_cast U0
  have τ1 : (1 : ℝ) ≤ τ := by exact_mod_cast τ0
  set x : ℕ → ℕ := fun k => τ * k - (τ - 1) * U with hx
  set v : L → ℕ := fun a => ∑ b, x (K a b) with hv
  have W : Wt {a | d a = true} fun a => (v a : ℝ) / (2 * U : ℕ) := by
    refine wtB_spec (by omega) ?_
    simp only [hv, Fin.sum_univ_four]
    rw [sy 1 0, sy 2 0, sy 2 1, sy 3 0, sy 3 1, sy 3 2]
    exact h
  refine ⟨1 / τ, _, by positivity, (div_le_one (by linarith)).2 τ1, W, fun p hp => ?_⟩
  rw [qf_some, qf_none]
  have key : ∀ a b, (K a b : ℝ) / U ≤ (1 - 1 / τ) + (x (K a b) : ℝ) / (τ * U) := fun a b => by
    have : (τ : ℝ) * K a b ≤ (τ - 1) * U + x (K a b) := by
      have : τ * K a b ≤ (τ - 1) * U + x (K a b) := by simp only [hx]; omega
      have := (Nat.cast_le (α := ℝ)).2 this
      push_cast [Nat.cast_sub τ0] at this
      exact this
    rw [div_le_iff₀ U1]
    have e : (1 - 1 / (τ : ℝ) + (x (K a b) : ℝ) / (τ * U)) * U
        = ((τ - 1) * U + x (K a b)) / τ := by field_simp
    rw [e, le_div_iff₀ (by linarith)]
    linarith
  have s1 : ∀ a b, p a * p b * ((x (K a b) : ℝ) / (τ * U))
      ≤ (p a ^ 2 + p b ^ 2) / 2 * ((x (K a b) : ℝ) / (τ * U)) := fun a b =>
    mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (p a - p b)]) (by positivity)
  have e1 : ∑ a, ∑ b, (p a ^ 2 + p b ^ 2) / 2 * ((x (K a b) : ℝ) / (τ * U))
      = 1 / τ * (2 * ∑ a, (v a : ℝ) / (2 * U : ℕ) * p a ^ 2) := by
    have e2 : ∑ a, ∑ b, p b ^ 2 / 2 * ((x (K a b) : ℝ) / (τ * U))
        = ∑ a, ∑ b, p a ^ 2 / 2 * ((x (K a b) : ℝ) / (τ * U)) := by
      rw [sum_comm]
      exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [sy]
    simp only [add_div, add_mul, sum_add_distrib, e2]
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    simp only [hv, ← mul_sum, ← sum_div]
    push_cast
    field_simp
    ring
  unfold qf bf
  calc ∑ a, ∑ b, (K a b : ℝ) / U * (p a * p b)
      ≤ ∑ a, ∑ b, ((1 - 1 / τ) * (p a * p b)
          + (p a ^ 2 + p b ^ 2) / 2 * ((x (K a b) : ℝ) / (τ * U))) :=
        sum_le_sum fun a _ => sum_le_sum fun b _ => by
          have := mul_le_mul_of_nonneg_right (key a b) (mul_nonneg (hp a) (hp b))
          have := s1 a b
          linarith
    _ = 1 / τ * (2 * ∑ a, (v a : ℝ) / (2 * U : ℕ) * p a ^ 2) + (1 - 1 / τ) * (∑ a, p a) ^ 2 := by
        simp only [sum_add_distrib]
        rw [e1, add_comm, sq, sum_mul_sum, mul_sum]
        simp only [mul_sum]

lemma okK_spec {U : ℕ} (U0 : 0 < U) {d : L → Bool} {K : L → L → ℕ} (sy : ∀ a b, K a b = K b a)
    (h : okK U (d 0) (d 1) (d 2) (d 3) (ix.map fun i => K i.1 i.2) = true) :
    R13 {a | d a = true} (qf fun a b => (K a b : ℝ) / U) ∧
      qf (fun a b => (K a b : ℝ) / U) one4 ≤ 8 := by
  have U1 : (0 : ℝ) < U := by exact_mod_cast U0
  simp only [ix, List.map_cons, List.map_nil, okK, Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  constructor
  · rcases h2 with h2 | ⟨h2, h3⟩
    · simp only [Nat.ble_eq] at h2
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨a0, a1⟩, a2⟩, a3⟩, b1⟩, b2⟩, b3⟩, b4⟩, b5⟩, b6⟩ := h2
      have le : ∀ a b, K a b ≤ U := by
        refine forall4.2 ⟨forall4.2 ⟨a0, b1, b2, b3⟩, forall4.2 ⟨?_, a1, b4, b5⟩,
          forall4.2 ⟨?_, ?_, a2, b6⟩, forall4.2 ⟨?_, ?_, ?_, a3⟩⟩ <;> rw [sy] <;> assumption
      have le' : ∀ a b, (K a b : ℝ) / U ≤ 1 := fun a b =>
        (div_le_one U1).2 (by exact_mod_cast le a b)
      refine R13.of_le_sq _ (fun a => by rw [qf_u1]; positivity) fun p hp => ?_
      rw [← qf_one]
      exact bf_mono le' hp hp
    · refine ⟨?_, ?_⟩
      · simp only [qf_u1]
        exact wtB_spec (w := fun a => K a a) U0 h2
      · rcases h3 with (h3 | h3) | h3
        · exact r3_spec U0 sy (by norm_num) h3
        · exact r3_spec U0 sy (by norm_num) h3
        · exact r3_spec U0 sy (by norm_num) h3
  · have h1 := Nat.le_of_ble_eq_true h1
    have h1 := (Nat.cast_le (α := ℝ)).2 h1
    push_cast at h1
    have : qf (fun a b => (K a b : ℝ) / U) one4 = (K 0 0 + K 1 1 + K 2 2 + K 3 3
        + 2 * (K 0 1 + K 0 2 + K 0 3 + K 1 2 + K 1 3 + K 2 3)) / U := by
      unfold qf bf one4
      simp only [mul_one, Fin.sum_univ_four]
      rw [sy 1 0, sy 2 0, sy 2 1, sy 3 0, sy 3 1, sy 3 2]
      ring
    rw [this, div_le_iff₀ U1]
    exact h1

/-- a test for the first `n` digits of several numbers -/
def goL (P : List ℕ → Bool) (B : ℕ) : ℕ → List ℕ → Bool
  | 0, _ => true
  | n + 1, Fs => P (Fs.map (· % B)) && goL P B n (Fs.map (· / B))

lemma goL_spec {P : List ℕ → Bool} {B n : ℕ} {I X : Type*} (idx : List I) (G : I → X → ℕ)
    (cl : List X) (hB : ∀ i ∈ idx, ∀ x ∈ cl, G i x < B)
    (h : goL P B n (idx.map fun i => pack B (cl.map (G i))) = true) :
    ∀ x ∈ cl.take n, P (idx.map fun i => G i x) = true := by
  induction cl generalizing n with
  | nil => simp
  | cons c cl ih =>
    cases n with
    | zero => simp
    | succ n =>
      rw [goL, Bool.and_eq_true, List.map_map, List.map_map] at h
      have e1 : List.map ((· % B) ∘ fun i => pack B (List.map (G i) (c :: cl))) idx
          = idx.map fun i => G i c := List.map_congr_left fun i hi => by
        rw [Function.comp_apply, List.map_cons, (pack_digit _ (hB i hi c (by simp))).1]
      have e2 : List.map ((· / B) ∘ fun i => pack B (List.map (G i) (c :: cl))) idx
          = idx.map fun i => pack B (cl.map (G i)) := List.map_congr_left fun i hi => by
        rw [Function.comp_apply, List.map_cons, (pack_digit _ (hB i hi c (by simp))).2]
      rw [e1, e2] at h
      intro x hx
      rw [List.take_succ_cons, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact h.1
      · exact ih (fun i hi x hx => hB i hi x (by simp [hx])) h.2 x hx

abbrev CDat := List ℕ × ℕ × Q4

/-- the root label has two conflicts -/
def rd (l : List ℕ) (a : ℕ) : Bool :=
  Nat.ble 2 (pc (nib (l.getD 0 0) a) + pc (col (l.getD (l.length - 1) 0) a))

def lawOk' (l r : List ℕ) (b D : ℕ) (a N : ℕ) : Bool :=
  Nat.ble (N + 1) b && Nat.beq (ms r N) D &&
    lg l.tail.dropLast r (col (l.getD (l.length - 1) 0) a) (nib (l.getD 0 0) a) N

/-- the whole check of a cycle -/
def cycOk (c : CDat) : Bool :=
  Nat.ble 2 c.1.length && c.1.dropLast.all neL && Nat.ble 1 c.2.1 &&
  lawOk' c.1 (szs (bsb c.2.1) (c.1.length - 1)) (Nat.pow (bsb c.2.1) (Nat.pow 4 (c.1.length - 1)))
    c.2.1 0 c.2.2.1 &&
  lawOk' c.1 (szs (bsb c.2.1) (c.1.length - 1)) (Nat.pow (bsb c.2.1) (Nat.pow 4 (c.1.length - 1)))
    c.2.1 1 c.2.2.2.1 &&
  lawOk' c.1 (szs (bsb c.2.1) (c.1.length - 1)) (Nat.pow (bsb c.2.1) (Nat.pow 4 (c.1.length - 1)))
    c.2.1 2 c.2.2.2.2.1 &&
  lawOk' c.1 (szs (bsb c.2.1) (c.1.length - 1)) (Nat.pow (bsb c.2.1) (Nat.pow 4 (c.1.length - 1)))
    c.2.1 3 c.2.2.2.2.2 &&
  goL (okK (3 ^ (c.1.length - 1) * (c.2.1 * c.2.1)) (rd c.1 0) (rd c.1 1) (rd c.1 2) (rd c.1 3))
    (bsB (c.1.length - 1) c.2.1) ((mk (bsb c.2.1) (bsB (c.1.length - 1) c.2.1) (Es c.1)).2 - 1)
    (ix.map fun i => bil (mk (bsb c.2.1) (bsB (c.1.length - 1) c.2.1) (Es c.1)).1
      (ev c.2.2 i.1) (ev c.2.2 i.2))

/-- the cycle of rows has a rooted law -/
def CRC (l : List ℕ) : Prop := 2 ≤ l.length ∧ RC (l.length - 1) (dec l)

lemma cv_symm (cs : List (Option Q4)) (f g : List L → ℕ) : cv cs f g = cv cs g f := by
  induction cs generalizing f g with
  | nil => simp [cv, mul_comm]
  | cons o cs ih => cases o with
    | none => simp only [cv, ih (tl f)]
    | some e => simp only [cv]; exact sum_congr rfl fun a _ => by rw [ih]

lemma hst_card' {l : List ℕ} (h : l.dropLast.all neL = true) {i : ℕ} (hi : i + 1 < l.length) :
    (hst (dec l) (i + 1)).card ≤ 3 := by
  have hm : l[i] ∈ l.dropLast := by
    rw [List.mem_iff_getElem]; exact ⟨i, by simp; omega, by simp⟩
  obtain ⟨a, b, hab⟩ := neL_spec (List.all_eq_true.1 h _ hm)
  have : b ∉ hst (dec l) (i + 1) := fun hb => by
    have := (mem_hst.1 hb).1 a
    rw [Nat.add_sub_cancel, dec, List.getD_eq_getElem _ _ (by omega), hab] at this
    cases this
  exact Nat.lt_succ_iff.1 ((card_lt_univ_of_notMem this).trans_eq (by simp))

lemma bf_scale {X : Type*} [Fintype X] (K : X → X → ℝ) (F G : X → ℝ) (D : ℝ) :
    bf K (fun z => F z / D) (fun z => G z / D) = bf K F G / (D * D) := by
  unfold bf
  simp only [sum_div]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem cycOk_spec {c : CDat} (h : cycOk c = true) : CRC c.1 := by
  obtain ⟨l, D, Ns⟩ := c
  unfold cycOk at h
  simp only [Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, D0⟩, l0⟩, l1⟩, l2⟩, l3⟩, h4⟩ := h
  refine ⟨h1, ?_⟩
  obtain ⟨k, hl⟩ : ∃ k, l.length = k + 2 := ⟨l.length - 2, by omega⟩
  have hk : l.length - 1 = k + 1 := by omega
  have hl' : ∀ a : L, lawOk' l (szs (bsb D) (k + 1)) (Nat.pow (bsb D) (Nat.pow 4 (k + 1))) D a
      (ev Ns a) = true := by
    rw [hk] at l0 l1 l2 l3
    exact forall4.2 ⟨l0, l1, l2, l3⟩
  change RC (l.length - 1) (dec l)
  rw [hk] at h4 ⊢
  clear l0 l1 l2 l3
  set f : L → List L → ℕ := fun a => dcd (bsb D) (k + 1) (ev Ns a) with hf
  have law : ∀ a, enc (bsb D) (k + 1) (f a) = ev Ns a ∧ sw (k + 1) (f a) = D ∧
      ∀ z, z.length = k + 1 → f a z ≠ 0 →
        LW l.tail.dropLast (col (l.getD (k + 1) 0) a) (nib (l.getD 0 0) a) z := fun a => by
    have := hl' a
    unfold lawOk' at this
    simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, hk] at this
    obtain ⟨⟨t1, t2⟩, t3⟩ := this
    exact ⟨enc_dcd _ t1, by rw [hf, ← ms_spec]; exact t2,
      fun z hz h0 => lg_spec (by simp [hl]) t3 z hz h0⟩
  have D1 : (0 : ℝ) < D := by exact_mod_cast D0
  set κ : L → (Fin (k + 1) → L) → ℝ := fun a z => fw (k + 1) (f a) z / D with hκ
  have ker1 : IsKer κ := ⟨fun a z => by simp only [hκ]; unfold fw; positivity, fun a => by
    simp only [hκ]; rw [← sum_div, sum_fw, (law a).2.1]; exact div_self D1.ne'⟩
  refine ⟨κ, ker1, fun a z hz => ?_, ?_⟩
  · refine legal_of_LW hl z ((law a).2.2 _ (by simp) fun h0 => hz ?_)
    have : fw (k + 1) (f a) z = 0 := by unfold fw; exact_mod_cast h0
    simp only [hκ]
    rw [this, zero_div]
  · -- the set of labels with two conflicts
    have hDr : ({a : L | rd l a = true} : Finset L) = Dr (k + 1) (dec l) := by
      ext a
      rw [mem_Dr, mem_filter]
      unfold rd dec
      rw [dout_lk, din_lk, hk, Nat.ble_eq]
      simp
    have hN : ∀ κ' (_ : Nn κ') p, N κ κ' p = qf (fun a b => bf (Kr κ') (κ a) (κ b)) p :=
      fun κ' hk' p => qf_push (cp_Kr hk') κ p
    have F0 : ∀ κ', Nn κ' → ∀ a, 0 ≤ N κ κ' (u1 a) := fun κ' hk' a => N_nn ker1.nn hk' (u1_nn a)
    refine ext_all (h := fun j => hst (dec l) (ps (k + 1) j))
      (P := fun κ' => Nn κ' → R13 (Dr (k + 1) (dec l)) (N κ κ') ∧ N κ κ' one4 ≤ 8)
      (fun j => hst_card' h2 (by omega)) ?_ ?_ ?_ |> fun h => fun κ' h' ne => h κ' h' ne h'.nn
    · intro κ' j w w' hk' h0 hle hP _
      have h0' : ∀ a, 0 ≤ w' a := fun a => (h0 a).trans (hle a)
      obtain ⟨r1, r2⟩ := hP (hk'.up j h0')
      have le : ∀ p : L → ℝ, (∀ a, 0 ≤ p a) → N κ (up κ' j w) p ≤ N κ (up κ' j w') p :=
        fun p hp => bf_mono (Kr_up_mono hk' j hle) (push_nn ker1.nn hp) (push_nn ker1.nn hp)
      exact ⟨r1.of_le (F0 _ (hk'.up j h0)) le, (le _ one4_nn).trans r2⟩
    · intro κ' j w w' t hk' h0 h0' t0 t1 hP hP' nn
      obtain ⟨r1, r2⟩ := hP (hk'.up j h0)
      obtain ⟨r1', r2'⟩ := hP' (hk'.up j h0')
      have e : ∀ p, N κ (up κ' j fun a => t * w a + (1 - t) * w' a) p
          = t * N κ (up κ' j w) p + (1 - t) * N κ (up κ' j w') p := fun p =>
        qf_mix (Kr_up_mix κ' j w w' t) _
      refine ⟨r1.mix r1' t0 t1 (F0 _ nn) fun p _ => (e p).le, ?_⟩
      rw [e]
      have := mul_le_mul_of_nonneg_left r2 t0
      have := mul_le_mul_of_nonneg_left r2' (by linarith : 0 ≤ 1 - t)
      linarith
    · intro κ' hκ' ne nn
      obtain ⟨cs, rfl, hcs⟩ := exists_choice hl hκ' ne
      have ce := fun a b => costs_eq (D := D) (k := k + 1) hl (f := f a) (g := f b)
        (law a).2.1.le (law b).2.1.le
      have e1 : (ix.map fun i => bil (mk (bsb D) (bsB (k + 1) D) (Es l)).1 (ev Ns i.1) (ev Ns i.2))
          = ix.map fun i => pack (bsB (k + 1) D) ((ch (Es l)).map fun cs => cv cs (f i.1) (f i.2)) :=
        List.map_congr_left fun i _ => by rw [← (ce i.1 i.2).1, (law i.1).1, (law i.2).1]
      rw [mk_snd, e1] at h4
      have ok := goL_spec ix (fun i cs => cv cs (f i.1) (f i.2)) (ch (Es l)) (fun i _ cs hcs =>
        (ce i.1 i.2).2 _ (List.mem_map.2 ⟨cs, hcs, rfl⟩)) h4 _ hcs
      have res := okK_spec (d := fun a => rd l a) (K := fun a b => cv (List.ofFn cs) (f a) (f b))
        (by positivity) (fun a b => cv_symm _ _ _) ok
      rw [hDr] at res
      have e2 : N κ (kq cs) = qf fun a b =>
          (cv (List.ofFn cs) (f a) (f b) : ℝ) / (3 ^ (k + 1) * (D * D) : ℕ) := by
        funext p
        rw [hN _ nn]
        congr 1
        funext a b
        rw [cv_real, hκ, bf_scale]
        push_cast
        rw [mul_div_mul_left _ _ (by positivity)]
      rw [e2]; exact res

end Cactus
