import CacCode

/-!
# The check of a removable window

The data are the links, the new conflicts `M`, the labels blocked by the labels of the two outer
rows, and cases. A case has a denominator `D` and laws `(p, q, m, N)`: the law with the code `N` has no
conflict with outer labels that block `p` in the first and `q` in the last row, and `m` is its
multiplicity in the average of (W3).
-/

namespace Cactus
open Finset

abbrev Law := ℕ × ℕ × ℕ × ℕ
abbrev WCase := ℕ × List Law
abbrev WDat := List ℕ × ℕ × Q4 × Q4 × List WCase

/-- the sum of the four laws of a case -/
def tot (ls : List Law) : ℕ := ls.foldr (fun x acc => x.2.2.1 * x.2.2.2 + acc) 0

def lawOk (cs r : List ℕ) (R : List (List Q4 × ℕ × ℕ)) (n B b D u : ℕ) (x : Law) : Bool :=
  Nat.ble (x.2.2.2 + 1) b && Nat.beq (ms r x.2.2.2) D && lg cs r x.2.1 x.1 x.2.2.2 &&
    digLe B u n (bil R x.2.2.2 x.2.2.2)

def caseOk (l : List ℕ) (k : ℕ) (C : WCase) : Bool :=
  Nat.ble 1 C.1 &&
  C.2.all (lawOk l.tail.dropLast (szs (bsb (4 * C.1)) k)
    (mk (bsb (4 * C.1)) (bsB k (4 * C.1)) (Es l)).1
    ((mk (bsb (4 * C.1)) (bsB k (4 * C.1)) (Es l)).2 - 1) (bsB k (4 * C.1))
    (Nat.pow (bsb (4 * C.1)) (Nat.pow 4 k)) C.1 (3 ^ k * (C.1 * C.1))) &&
  digLe (bsB k (4 * C.1)) (8 * (3 ^ k * (C.1 * C.1)))
    ((mk (bsb (4 * C.1)) (bsB k (4 * C.1)) (Es l)).2 - 1)
    (bil (mk (bsb (4 * C.1)) (bsB k (4 * C.1)) (Es l)).1 (tot C.2) (tot C.2))

/-- the law for given blocked labels -/
def look : List Law → ℕ → ℕ → Option ℕ
  | [], _, _ => none
  | x :: ls, p, q => if Nat.beq x.1 p && Nat.beq x.2.1 q then some x.2.2.2 else look ls p q

/-- the case has the four laws -/
def mt (p0 q0 p1 q1 p2 q2 p3 q3 : ℕ) (C : WCase) : Bool :=
  match look C.2 p0 q0 with
  | none => false
  | some n0 => match look C.2 p1 q1 with
    | none => false
    | some n1 => match look C.2 p2 q2 with
      | none => false
      | some n2 => match look C.2 p3 q3 with
        | none => false
        | some n3 => Nat.beq (n0 + n1 + n2 + n3) (tot C.2)

/-- the link has a conflict -/
def neL (c : ℕ) : Bool :=
  !Nat.beq (pc (nib c 0) + pc (nib c 1) + pc (nib c 2) + pc (nib c 3)) 0

/-- every bijection that avoids `M` has a case -/
def cov (M : ℕ) (p q : Q4) (cs : List WCase) : Bool :=
  [(0, q.1), (1, q.2.1), (2, q.2.2.1), (3, q.2.2.2)].all fun s0 => Nat.testBit (nib M 0) s0.1 ||
  [(0, q.1), (1, q.2.1), (2, q.2.2.1), (3, q.2.2.2)].all fun s1 =>
    Nat.beq s1.1 s0.1 || Nat.testBit (nib M 1) s1.1 ||
  [(0, q.1), (1, q.2.1), (2, q.2.2.1), (3, q.2.2.2)].all fun s2 =>
    Nat.beq s2.1 s0.1 || Nat.beq s2.1 s1.1 || Nat.testBit (nib M 2) s2.1 ||
  [(0, q.1), (1, q.2.1), (2, q.2.2.1), (3, q.2.2.2)].all fun s3 =>
    Nat.beq s3.1 s0.1 || Nat.beq s3.1 s1.1 || Nat.beq s3.1 s2.1 || Nat.testBit (nib M 3) s3.1 ||
      cs.any (mt p.1 s0.2 p.2.1 s1.2 p.2.2.1 s2.2 p.2.2.2 s3.2)

def endsOk (c c' M : ℕ) (p q : Q4) : Bool :=
  Nat.beq p.1 (nib c 0) && Nat.beq p.2.1 (nib c 1) && Nat.beq p.2.2.1 (nib c 2) &&
  Nat.beq p.2.2.2 (nib c 3) && Nat.beq q.1 (col c' 0) && Nat.beq q.2.1 (col c' 1) &&
  Nat.beq q.2.2.1 (col c' 2) && Nat.beq q.2.2.2 (col c' 3) &&
  Nat.ble (pc (nib M 0)) (pc p.1) && Nat.ble (pc (nib M 1)) (pc p.2.1) &&
  Nat.ble (pc (nib M 2)) (pc p.2.2.1) && Nat.ble (pc (nib M 3)) (pc p.2.2.2) &&
  Nat.ble (pc (col M 0)) (pc q.1) && Nat.ble (pc (col M 1)) (pc q.2.1) &&
  Nat.ble (pc (col M 2)) (pc q.2.2.1) && Nat.ble (pc (col M 3)) (pc q.2.2.2)

/-- the whole check of a window -/
def winOk (w : WDat) : Bool :=
  Nat.ble 2 w.1.length && w.1.all neL && neL w.2.1 &&
  endsOk (w.1.getD 0 0) (w.1.getD (w.1.length - 1) 0) w.2.1 w.2.2.1 w.2.2.2.1 &&
  cov w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2 && w.2.2.2.2.all (caseOk w.1 (w.1.length - 1))

/-- the run has a removable window that consists of all its inner rows -/
def WRem (l : List ℕ) : Prop := 2 ≤ l.length ∧ ∃ M, Rem (l.length - 1) (dec l) M

/-! ### Soundness -/

lemma neL_spec {c : ℕ} (h : neL c = true) : ∃ a b, lk c a b = true := by
  by_contra h'
  push Not at h'
  have : ∀ a : L, pc (nib c a) = 0 := fun a => by
    rw [← dout_lk, dout_eq_zero]; exact fun b => Bool.eq_false_iff.2 (h' a b)
  have e0 := this 0; have e1 := this 1; have e2 := this 2; have e3 := this 3
  unfold neL at h
  change (!Nat.beq (pc (nib c (0 : L)) + pc (nib c (1 : L)) + pc (nib c (2 : L))
    + pc (nib c (3 : L))) 0) = true at h
  rw [e0, e1, e2, e3] at h
  cases h

lemma hst_card {l : List ℕ} (h : l.all neL = true) {i : ℕ} (hi : i < l.length) :
    (hst (dec l) (i + 1)).card ≤ 3 := by
  obtain ⟨a, b, hab⟩ := neL_spec (List.all_eq_true.1 h _ (List.getElem_mem hi))
  have : b ∉ hst (dec l) (i + 1) := fun hb => by
    have := (mem_hst.1 hb).1 a
    rw [Nat.add_sub_cancel, dec, List.getD_eq_getElem _ _ hi, hab] at this
    cases this
  exact Nat.lt_succ_iff.1 ((card_lt_univ_of_notMem this).trans_eq (by simp))

lemma look_spec {ls : List Law} {p q n : ℕ} (h : look ls p q = some n) :
    ∃ m, (p, q, m, n) ∈ ls := by
  induction ls with
  | nil => cases h
  | cons x ls ih =>
    rw [look] at h
    split_ifs at h with h'
    · rw [Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq] at h'
      cases h
      obtain ⟨rfl, rfl⟩ := h'
      exact ⟨x.2.2.1, by simp⟩
    · obtain ⟨m, hm⟩ := ih h
      exact ⟨m, List.mem_cons_of_mem _ hm⟩

lemma mt_spec {p0 q0 p1 q1 p2 q2 p3 q3 : ℕ} {C : WCase} (h : mt p0 q0 p1 q1 p2 q2 p3 q3 C = true) :
    ∃ n0 n1 n2 n3, look C.2 p0 q0 = some n0 ∧ look C.2 p1 q1 = some n1 ∧ look C.2 p2 q2 = some n2 ∧
      look C.2 p3 q3 = some n3 ∧ n0 + n1 + n2 + n3 = tot C.2 := by
  unfold mt at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  exact ⟨_, _, _, _, ‹_›, ‹_›, ‹_›, ‹_›, by rwa [Nat.beq_eq] at h⟩

lemma all4_spec {q : Q4} {P : ℕ × ℕ → Bool}
    (h : [(0, q.1), (1, q.2.1), (2, q.2.2.1), (3, q.2.2.2)].all P = true) (s : L) :
    P (s, ev q s) = true := by
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h
  fin_cases s
  exacts [h.1, h.2.1, h.2.2.1, h.2.2.2]

lemma cov_spec {M : ℕ} {p q : Q4} {cs : List WCase} (h : cov M p q cs = true) (σ : Equiv.Perm L)
    (hσ : ∀ a, lk M a (σ a) = false) : ∃ C ∈ cs, ∃ N : L → ℕ,
      (∀ a, ∃ m, (ev p a, ev q (σ a), m, N a) ∈ C.2) ∧ ∑ a, N a = tot C.2 := by
  have ne : ∀ a b : L, a ≠ b → ¬ Nat.beq (σ a) (σ b) = true := fun a b hab h => by
    rw [Nat.beq_eq] at h; exact hab (σ.injective (Fin.ext h))
  have av : ∀ a : L, ¬ Nat.testBit (nib M a) (σ a) = true := fun a h => by
    have := hσ a; unfold lk at this; rw [h] at this; cases this
  unfold cov at h
  have h := all4_spec h (σ 0)
  simp only [Bool.or_eq_true] at h
  have h := all4_spec (h.resolve_left (av 0)) (σ 1)
  simp only [Bool.or_eq_true] at h
  have h := all4_spec (h.resolve_left (not_or.2 ⟨ne 1 0 (by decide), av 1⟩)) (σ 2)
  simp only [Bool.or_eq_true] at h
  have h := all4_spec (h.resolve_left
    (not_or.2 ⟨not_or.2 ⟨ne 2 0 (by decide), ne 2 1 (by decide)⟩, av 2⟩)) (σ 3)
  simp only [Bool.or_eq_true] at h
  have h := h.resolve_left (not_or.2 ⟨not_or.2 ⟨not_or.2 ⟨ne 3 0 (by decide), ne 3 1 (by decide)⟩,
    ne 3 2 (by decide)⟩, av 3⟩)
  obtain ⟨C, hC, h⟩ := List.any_eq_true.1 h
  obtain ⟨n0, n1, n2, n3, l0, l1, l2, l3, e⟩ := mt_spec h
  refine ⟨C, hC, ![n0, n1, n2, n3], fun a => ?_, by rw [Fin.sum_univ_four]; exact e⟩
  fin_cases a
  exacts [look_spec l0, look_spec l1, look_spec l2, look_spec l3]

lemma enc_sum4 (β k : ℕ) (f : L → List L → ℕ) :
    enc β k (fun z => ∑ a, f a z) = ∑ a, enc β k (f a) := by
  have : (fun z => ∑ a, f a z) = fun z => (f 0 z + f 1 z) + (f 2 z + f 3 z) := by
    funext z; rw [Fin.sum_univ_four]; ring
  rw [this, enc_add, enc_add, enc_add, Fin.sum_univ_four]; ring

lemma sw_sum4 (k : ℕ) (f : L → List L → ℕ) :
    sw k (fun z => ∑ a, f a z) = ∑ a, sw k (f a) := by
  have : (fun z => ∑ a, f a z) = fun z => (f 0 z + f 1 z) + (f 2 z + f 3 z) := by
    funext z; rw [Fin.sum_univ_four]; ring
  rw [this, sw_add, sw_add, sw_add, Fin.sum_univ_four]; ring

lemma qf_scale {X : Type*} [Fintype X] (K : X → X → ℝ) (F : X → ℝ) (D : ℝ) :
    qf K (fun z => F z / D) = qf K F / (D * D) := by
  unfold qf bf
  simp only [sum_div]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- A digit check bounds the form for all weights. -/
lemma form_le {k D D' u c : ℕ} {l : List ℕ} (hl : l.length = k + 1) (hne : l.all neL = true)
    (D0 : 0 < D) {f : List L → ℕ} (hf : sw k f ≤ D') (hu : u = c * (3 ^ k * (D * D)))
    (h : digLe (bsB k D') u ((mk (bsb D') (bsB k D') (Es l)).2 - 1)
      (bil (mk (bsb D') (bsB k D') (Es l)).1 (enc (bsb D') k f) (enc (bsb D') k f)) = true)
    (κ : Fin k → Option (L → ℝ)) (hκ : Adm (fun t => hst (dec l) (ps k t)) κ) (ne : Ne κ) :
    qf (Kr κ) (fun z => fw k f z / D) ≤ c := by
  refine qf_all (fun j => hst_card hne (by omega)) (fun z => by unfold fw; positivity)
    (fun κ hκ ne => ?_) κ hκ ne
  obtain ⟨cs, rfl, hcs⟩ := exists_choice hl hκ ne
  obtain ⟨e, lt⟩ := costs_eq hl hf hf
  rw [e, mk_snd] at h
  have := digLe_spec lt h (cv (List.ofFn cs) f f) (by
    rw [← List.map_take, List.mem_map]; exact ⟨_, hcs, rfl⟩)
  have r := cv_real cs f f
  have D1 : (0 : ℝ) < D := by exact_mod_cast D0
  have t : (0 : ℝ) < 3 ^ k := by positivity
  rw [qf_scale, div_le_iff₀ (by positivity)]
  have : (cv (List.ofFn cs) f f : ℝ) ≤ c * (3 ^ k * (D * D)) := by
    rw [hu] at this; exact_mod_cast this
  rw [r] at this
  refine le_of_mul_le_mul_left ?_ t
  calc _ ≤ _ := this
    _ = _ := by ring

lemma lawOk_spec {l : List ℕ} {k D : ℕ} {x : Law} (hl : l.length = k + 2)
    (h : lawOk l.tail.dropLast (szs (bsb (4 * D)) (k + 1))
      (mk (bsb (4 * D)) (bsB (k + 1) (4 * D)) (Es l)).1
      ((mk (bsb (4 * D)) (bsB (k + 1) (4 * D)) (Es l)).2 - 1) (bsB (k + 1) (4 * D))
      (Nat.pow (bsb (4 * D)) (Nat.pow 4 (k + 1))) D (3 ^ (k + 1) * (D * D)) x = true) :
    enc (bsb (4 * D)) (k + 1) (dcd (bsb (4 * D)) (k + 1) x.2.2.2) = x.2.2.2 ∧
    sw (k + 1) (dcd (bsb (4 * D)) (k + 1) x.2.2.2) = D ∧
    (∀ z, z.length = k + 1 → dcd (bsb (4 * D)) (k + 1) x.2.2.2 z ≠ 0 →
      LW l.tail.dropLast x.2.1 x.1 z) ∧
    digLe (bsB (k + 1) (4 * D)) (3 ^ (k + 1) * (D * D))
      ((mk (bsb (4 * D)) (bsB (k + 1) (4 * D)) (Es l)).2 - 1)
      (bil (mk (bsb (4 * D)) (bsB (k + 1) (4 * D)) (Es l)).1 x.2.2.2 x.2.2.2) = true := by
  unfold lawOk at h
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  exact ⟨enc_dcd _ h1, by rw [← ms_spec]; exact h2,
    fun z hz h0 => lg_spec (by simp [hl]) h3 z hz h0, h4⟩

theorem winOk_spec {w : WDat} (h : winOk w = true) : WRem w.1 := by
  obtain ⟨l, M, p, q, cs⟩ := w
  unfold winOk at h
  simp only [Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  refine ⟨h1, lk M, ?_⟩
  change 2 ≤ l.length at h1
  change Rem (l.length - 1) (dec l) (lk M)
  obtain ⟨k, hl⟩ : ∃ k, l.length = k + 2 := ⟨l.length - 2, by omega⟩
  have hk : l.length - 1 = k + 1 := by omega
  rw [hk] at h4 h6 ⊢
  unfold endsOk at h4
  simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at h4
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨p0, p1⟩, p2⟩, p3⟩, q0⟩, q1⟩, q2⟩, q3⟩, a0⟩, a1⟩, a2⟩, a3⟩, b0⟩, b1⟩, b2⟩, b3⟩ := h4
  have hp : ∀ a : L, ev p a = nib (l.getD 0 0) a := forall4.2 ⟨p0, p1, p2, p3⟩
  have hq : ∀ a : L, ev q a = col (l.getD (k + 1) 0) a := forall4.2 ⟨q0, q1, q2, q3⟩
  refine ⟨neL_spec h3, fun a => ?_, fun a => ?_, fun σ hσ => ?_⟩
  · rw [dout_lk, dec, dout_lk, ← hp]
    revert a; exact forall4.2 ⟨a0, a1, a2, a3⟩
  · rw [din_lk, dec, din_lk, ← hq]
    revert a; exact forall4.2 ⟨b0, b1, b2, b3⟩
  · obtain ⟨C, hC, N, hN, hS⟩ := cov_spec h5 σ hσ
    have hC := List.all_eq_true.1 h6 C hC
    unfold caseOk at hC
    simp only [Bool.and_eq_true, Nat.ble_eq] at hC
    obtain ⟨⟨D0, c1⟩, c2⟩ := hC
    set D := C.1 with hD
    choose m hm using hN
    have law := fun a => lawOk_spec hl (List.all_eq_true.1 c1 _ (hm a))
    set f : L → List L → ℕ := fun a => dcd (bsb (4 * D)) (k + 1) (N a) with hf
    have D1 : (0 : ℝ) < D := by exact_mod_cast D0
    have hsw : ∀ a, sw (k + 1) (f a) = D := fun a => (law a).2.1
    refine ⟨fun a z => fw (k + 1) (f a) z / D, ⟨⟨fun a z => by unfold fw; positivity, fun a => ?_⟩,
      fun κ hκ ne => ⟨fun a => ?_, ?_⟩⟩, fun a z hz => ?_⟩
    · rw [← sum_div, sum_fw, hsw]; exact div_self D1.ne'
    · have := form_le (D' := 4 * D) (c := 1) hl h2 D0 (f := f a) (by rw [hsw]; omega)
        (by rw [one_mul]) (by have := (law a).2.2.2; rw [← (law a).1] at this; exact this) κ hκ ne
      rwa [Nat.cast_one] at this
    · have e : (fun z => ∑ a, fw (k + 1) (f a) z / D)
          = fun z => fw (k + 1) (fun z => ∑ a, f a z) z / D := by
        funext z; rw [← sum_div]; simp [fw]
      rw [e]
      have es : enc (bsb (4 * D)) (k + 1) (fun z => ∑ a, f a z) = tot C.2 := by
        rw [enc_sum4, ← hS]; exact sum_congr rfl fun a _ => (law a).1
      have := form_le (D' := 4 * D) (c := 8) hl h2 D0 (f := fun z => ∑ a, f a z)
        (by rw [sw_sum4]; simp [hsw]) rfl (by rw [es]; exact c2) κ hκ ne
      exact_mod_cast this
    · refine legal_of_LW hl z ?_
      rw [← hp, ← hq]
      refine (law a).2.2.1 _ (by simp) fun h0 => hz ?_
      have : fw (k + 1) (f a) z = 0 := by unfold fw; exact_mod_cast h0
      beta_reduce; rw [this, zero_div]

end Cactus
