module

public import ClearRows.NearRing.Choice
import Mathlib.Tactic.Ring

/-!
# The loss from one pair of rows

`pair_bound`: the mean loss from a set of added conflicts between two rows is at most the
probability of this set times `bound ε n`.
-/

@[expose] public section

namespace ClearRows.NearRing

open Finset Polynomial

/-- The bound for the loss from one conflict. -/
noncomputable def bound (ε : ℝ) (n : ℕ) : ℝ[X] :=
  C (1 / 2) ^ (n - 2) * (C (3 / 4 * growth ε n) * (t * o 0 (n - 1)))

variable {n : ℕ} {ε : ℝ}

/-- The kinds of change at two places. -/
def kind (p q : ZMod n) (d : Bool × Bool) (j : ZMod n) : Option Bool :=
  if j = p then some d.1 else if j = q then some d.2 else none

/-- The changes in the expansion of `f g - 1`. -/
def changes : Finset (Bool × Bool) := {(true, true), (true, false), (false, true)}

lemma prod_changes [NeZero n] (f : ZMod n → ℝ[X]) {p q : ZMod n} (h : p ≠ q) :
    ∏ j, f j - ∏ j ∈ {p, q}ᶜ, f j = ∑ d ∈ changes, ∏ j, change (kind p q d j) (f j) := by
  have e (g : ZMod n → ℝ[X]) : ∏ j, g j = g p * g q * ∏ j ∈ {p, q}ᶜ, g j := by
    rw [← prod_pair h, prod_mul_prod_compl]
  have e1 (d : Bool × Bool) : ∏ j ∈ {p, q}ᶜ, change (kind p q d j) (f j) = ∏ j ∈ {p, q}ᶜ, f j :=
    prod_congr rfl fun j hj ↦ by
      simp only [mem_compl, mem_insert, mem_singleton, not_or] at hj
      simp [kind, hj.1, hj.2, change]
  simp only [e fun j ↦ change (kind p q _ j) (f j), e1, e f]
  simp [changes, kind, h.symm, change]
  ring

lemma kind_left (p q : ZMod n) (d : Bool × Bool) : kind p q d p = some d.1 := by simp [kind]

lemma kind_right {p q : ZMod n} (h : p ≠ q) (d : Bool × Bool) : kind p q d q = some d.2 := by
  simp [kind, h.symm]

lemma kind_none {p q j : ZMod n} (hp : j ≠ p) (hq : j ≠ q) (d : Bool × Bool) :
    kind p q d j = none := by
  simp [kind, hp, hq]

/-- The two arcs between two rows, for halves with the given changes. -/
noncomputable def arcs (ε : ℝ) (p q i k : ZMod n) (a b : ℕ) (x y : Bool) (d : Bool × Bool) :
    ℝ[X] :=
  arc (fun _ _ ↦ C (1 / 2)) (fun j x y ↦ change (kind p q d j) (T ε x y)) i a x y *
    arc (fun _ _ ↦ C (1 / 2)) (fun j x y ↦ change (kind p q d j) (T ε x y)) k b y x

/-- The loss for halves. -/
lemma halves_bound (hε : 0 ≤ ε) (i : ZMod n) {a b : ℕ} (hn : a + 1 + (b + 1) = n) (h3 : 3 ≤ n)
    {x y : Bool} (hxy : ¬ (x = false ∧ y = true))
    (hp : place i x ≠ place (i + ((a + 1 : ℕ) : ZMod n)) y) :
    Le (∑ d ∈ changes, arcs ε (place i x) (place (i + ((a + 1 : ℕ) : ZMod n)) y) i
      (i + ((a + 1 : ℕ) : ZMod n)) a b x y d)
      (bound ε n) := by
  have ne {l m : ℕ} (h : l < m) (h' : m < l + n) : i + (l : ZMod n) ≠ i + m := fun e ↦
    cast_ne h h' (add_left_cancel e)
  have ne0 {m : ℕ} (h : 0 < m) (h' : m < n) : i + (m : ZMod n) ≠ i := by
    simpa using (ne h (by omega)).symm
  have ek (m : ℕ) : i + ((a + 1 : ℕ) : ZMod n) + (m : ZMod n) = i + ((a + 1 + m : ℕ) : ZMod n) := by
    rw [Nat.cast_add (a + 1), add_assoc]
  have e1 : i - 1 = i + ((a + 1 : ℕ) : ZMod n) + (b : ZMod n) := by
    rw [sub_eq_iff_eq_add, ek, add_assoc, ← Nat.cast_add_one, show a + 1 + b + 1 = n by omega,
      ZMod.natCast_self, add_zero]
  have e2 : i + ((a + 1 : ℕ) : ZMod n) - 1 = i + (a : ZMod n) := by
    rw [Nat.cast_add_one, ← add_assoc, add_sub_cancel_right]
  have hw : C (1 / 2) ^ a * C (1 / 2) ^ b = (C (1 / 2) ^ (n - 2) : ℝ[X]) := by
    rw [← pow_add, show a + b = n - 2 by omega]
  have same := loss_same (k := a) (m := b) hε (by omega)
  rw [show a + b + 2 = n by omega, show a + b + 1 = n - 1 by omega] at same
  have half : Nonneg (C (1 / 2 : ℝ) ^ (n - 2)) := (Nonneg.C (by norm_num)).pow _
  have nonneg {p q : ℝ[X]} (h : Le (p - q) (C (3 / 4 * growth ε n) * (t * o 0 (n - 1))))
      (h0 : Nonneg (p - q)) {r : ℝ[X]} (e : r = C (1 / 2) ^ (n - 2) * (p - q)) :
      Le r (bound ε n) := by
    rw [e, bound]
    exact Le.mul half h0 (Le.refl _) h
  obtain ⟨c1, o1⟩ := nonneg_power hε a
  obtain ⟨c2, o2⟩ := nonneg_power hε b
  have hs := Nonneg.s hε
  have hs1 : Nonneg (s ε - 1) := (one_le_T hε false true).sub
  have hw1 : Nonneg (w - 1) := one_le_w.sub
  have same0 : Nonneg (c ε (a + 1) * c ε (b + 1) - (c ε a + o ε a) * (c ε b + o ε b)) := by
    rw [c_succ, c_succ, show (w * c ε a + s ε * o ε a) * (w * c ε b + s ε * o ε b) -
      (c ε a + o ε a) * (c ε b + o ε b) =
        ((w - 1) * c ε a + (s ε - 1) * o ε a) * (w * c ε b + s ε * o ε b) +
          (c ε a + o ε a) * ((w - 1) * c ε b + (s ε - 1) * o ε b) by ring]
    have := Nonneg.w
    nn
  rcases x with _ | _ <;> rcases y with _ | _
  · -- Two labels of the half `false`.
    simp only [place, Bool.false_eq_true, ite_false] at hp ⊢
    refine nonneg same same0 ?_
    have h1 (d : Bool × Bool) := arc_first (ε := ε) (i := i) (m := a)
      (M := fun j x y ↦ change (kind i (i + ((a + 1 : ℕ) : ZMod n)) d j) (T ε x y))
      fun m hm hm' ↦ by
        funext x y
        rw [kind_none (ne0 (by omega) (by omega)) (ne (by omega) (by omega)), change]
    have h2 (d : Bool × Bool) := arc_first (ε := ε) (i := i + ((a + 1 : ℕ) : ZMod n)) (m := b)
      (M := fun j x y ↦ change (kind i (i + ((a + 1 : ℕ) : ZMod n)) d j) (T ε x y))
      fun m hm hm' ↦ by
        funext x y
        rw [ek, kind_none (ne0 (by omega) (by omega)) (ne (by omega) (by omega)).symm, change]
    simp only [arcs, h1, h2, kind_left, kind_right hp, Fintype.sum_bool]
    rw [← hw]
    simp [changes, change, pw, T, c_succ]
    ring
  · exact absurd ⟨rfl, rfl⟩ hxy
  · -- The rows `i` and `i + (a + 1)` with the halves `true` and `false`.
    simp only [place, Bool.false_eq_true, ite_false, ite_true, e1] at hp ⊢
    obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := Nat.exists_eq_succ_of_ne_zero fun h ↦ hp (by simp [h])
    have h4 := loss_opposite hε a b
    rw [show a + 1 + b + 2 = n by omega, show a + 1 + b + 1 = n - 1 by omega, mul_sub] at h4
    obtain ⟨c3, o3⟩ := nonneg_power hε b
    obtain ⟨-, o4⟩ := nonneg_power hε (a + 1)
    refine nonneg h4 ?_ ?_
    · rw [← mul_sub, o_succ (k := b + 1), c_succ (k := b), o_succ (k := b),
        show s ε * (w * c ε b + s ε * o ε b +
        w * (c ε b + w * o ε b)) - (c ε b + s ε * o ε b + (o ε b + c ε b)) =
          (s ε * w - 1) * (c ε b + c ε b) + s ε * (s ε - 1) * o ε b + (s ε * w * w - 1) * o ε b by
            ring, show s ε * w - 1 = (s ε - 1) * w + (w - 1) by ring,
          show s ε * w * w - 1 = (s ε - 1) * w * w + (w - 1) * w + (w - 1) by ring]
      have := Nonneg.w
      nn
    have h1 (d : Bool × Bool) := arc_eq (ε := ε) (i := i) (m := a)
      (M := fun j x y ↦ change (kind (i + ((a + 1 : ℕ) : ZMod n) + ((b + 1 : ℕ) : ZMod n))
        (i + ((a + 1 : ℕ) : ZMod n)) d j) (T ε x y)) fun m hm ↦ by
        funext x y
        rw [ek, kind_none (ne (by omega) (by omega)) (ne (by omega) (by omega)), change]
    have h2 (d : Bool × Bool) := arc_both (ε := ε) (i := i + ((a + 1 : ℕ) : ZMod n)) (m := b)
      (M := fun j x y ↦ change (kind (i + ((a + 1 : ℕ) : ZMod n) + ((b + 1 : ℕ) : ZMod n))
        (i + ((a + 1 : ℕ) : ZMod n)) d j) (T ε x y))
      fun m hm hm' ↦ by
        funext x y
        rw [ek, ek, kind_none (ne (by omega) (by omega)) (ne (by omega) (by omega)).symm, change]
    simp only [arcs, h1, h2, kind_left, kind_right hp, Fintype.sum_bool]
    rw [← hw]
    simp [changes, change, pw, T, c_succ, o_succ]
    ring
  · -- Two labels of the half `true`.
    simp only [place, ite_true, e1, e2] at hp ⊢
    refine nonneg same same0 ?_
    have h1 (d : Bool × Bool) := arc_last (ε := ε) (i := i) (m := a)
      (M := fun j x y ↦ change (kind (i + ((a + 1 : ℕ) : ZMod n) + (b : ZMod n))
        (i + (a : ZMod n)) d j) (T ε x y))
      fun m hm ↦ by
        funext x y
        rw [ek, kind_none (ne (by omega) (by omega)) (ne (by omega) (by omega)), change]
    have h2 (d : Bool × Bool) := arc_last (ε := ε) (i := i + ((a + 1 : ℕ) : ZMod n)) (m := b)
      (M := fun j x y ↦ change (kind (i + ((a + 1 : ℕ) : ZMod n) + (b : ZMod n))
        (i + (a : ZMod n)) d j) (T ε x y))
      fun m hm ↦ by
        funext x y
        rw [ek, ek, kind_none (ne (by omega) (by omega)) (ne (by omega) (by omega)).symm, change]
    simp only [arcs, h1, h2, kind_left, kind_right hp, Fintype.sum_bool]
    rw [← hw]
    simp [changes, change, pw, T, c_succ]
    ring

variable [NeZero n] {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {a : ZMod n → V → Bool} {P : ZMod n → V → ℝ}

omit [NeZero n] in
lemma nonneg_bound (hε : 0 ≤ ε) : Nonneg (bound ε n) := by
  have h1 := o0 (n - 1)
  have h2 := growth_pos hε n
  rw [bound]
  nn

omit [NeZero n] in
lemma C_sum_one (h : Rows P a) (i : ZMod n) : ∑ u, C (P i u) = 1 := by
  rw [← map_sum, h.sum_one, C_1]

/-- The loss for labels of two given halves. -/
lemma pair_bound_aux (h : Rows P a) (hN : Near G a P ε) (hε : 0 ≤ ε) (h3 : 3 ≤ n)
    {i k : ZMod n} (hik : i ≠ k) {e : V → V → ℝ} (e0 : ∀ u v, 0 ≤ e u v) {x y : Bool}
    (hxy : ¬ (x = false ∧ y = true)) (hp : place i x ≠ place k y)
    (he : ∀ u v, e u v ≠ 0 → a i u = x ∧ a k v = y) :
    Le (mean (fun i u ↦ C (P i u)) fun z ↦ C (e (z i) (z k)) * pairLoss G a i k z)
      (C (∑ u, ∑ v, P i u * P k v * e u v) * bound ε n) := by
  obtain ⟨m, hm, rfl⟩ : ∃ m : ℕ, m + 1 < n ∧ k = i + (m + 1 : ℕ) := by
    have h1 : (k - i).val ≠ 0 := fun h ↦ hik (sub_eq_zero.mp ((ZMod.val_eq_zero _).mp h)).symm
    refine ⟨(k - i).val - 1, ?_, ?_⟩
    · have := ZMod.val_lt (k - i)
      omega
    · rw [Nat.sub_add_cancel (by omega), ZMod.natCast_val, ZMod.cast_id, add_sub_cancel]
  obtain ⟨b, hb⟩ : ∃ b, m + 1 + (b + 1) = n := ⟨n - m - 2, by omega⟩
  set k := i + ((m + 1 : ℕ) : ZMod n)
  let F (d : Bool × Bool) (j : ZMod n) (u v : V) : ℝ[X] :=
    change (kind (place i x) (place k y) d j) (factor G a j u v)
  have e1 (z : ZMod n → V) : C (e (z i) (z k)) * pairLoss G a i k z =
      ∑ d ∈ changes, C (e (z i) (z k)) * ∏ j, F d j (z j) (z (j + 1)) := by
    by_cases h0 : e (z i) (z k) = 0
    · simp [h0]
    · obtain ⟨h1, h2⟩ := he _ _ h0
      rw [pairLoss, h1, h2, prod_changes _ hp, mul_sum]
  simp only [e1]
  rw [mean_sum, sum_congr rfl fun d _ ↦ mean_ring (F := F d) (C_sum_one h) i hb
    fun u v ↦ C (e u v)]
  have e2 : i + ((m + 1 : ℕ) : ZMod n) + ((b + 1 : ℕ) : ZMod n) = i := by
    rw [add_assoc, ← Nat.cast_add, hb, ZMod.natCast_self, add_zero]
  have hb1 : x = false ∨ y = true ∨ 1 ≤ b := by
    by_contra! hc
    obtain ⟨h1, h2, h4⟩ := hc
    obtain rfl : b = 0 := by omega
    rw [ne_eq, Bool.not_eq_false] at h1
    rw [ne_eq, Bool.not_eq_true] at h2
    refine hp ?_
    simp only [place, h1, h2, Bool.false_eq_true, ite_true, ite_false]
    rw [sub_eq_iff_eq_add]
    rw [zero_add, Nat.cast_one] at e2
    exact e2.symm
  have hD (d : Bool × Bool) (j : ZMod n) :=
    dom h hN hε (kind (place i x) (place k y) d j) j
  refine Le.trans (q := ∑ d ∈ changes, C (∑ u, ∑ v, P i u * P k v * e u v) *
    arcs ε (place i x) (place k y) i k m b x y d) (Le.sum fun d _ ↦ ?_) ?_
  · simp only [map_sum, sum_mul]
    refine Le.sum fun u _ ↦ Le.sum fun v _ ↦ ?_
    by_cases h0 : P i u * P k v * e u v = 0
    · rw [h0, C_0, zero_mul, ← mul_assoc, ← C_mul, ← C_mul, h0, C_0, zero_mul]
      exact Le.refl 0
    obtain ⟨⟨hu, hv⟩, h0'⟩ : (P i u ≠ 0 ∧ P k v ≠ 0) ∧ e u v ≠ 0 := by
      simpa [not_or] using h0
    obtain ⟨hx, hy⟩ := he u v h0'
    have b1 := (arc_le h (hD d) i m u hu).1 v hv (by
      change a i u = true ∨ a k v = false ∨ _
      rw [hx, hy]
      cases x <;> cases y <;> simp at hxy ⊢)
    have b2 := (arc_le h (hD d) k b v hv).1 u (by rwa [e2]) (by
      rw [e2, hx, hy]
      tauto)
    rw [e2, hx, hy] at b2
    change Le _ (arc _ _ i m (a i u) (a k v)) at b1
    rw [hx, hy] at b1
    have hq (i : ZMod n) (u : V) : Nonneg (C (P i u)) := Nonneg.C (h.nonneg i u)
    have hF (j : ZMod n) (u v : V) : Nonneg (F d j u v) := (hD d j).nonneg u v
    rw [← mul_assoc, ← C_mul, ← C_mul]
    exact Le.mul (Nonneg.C (mul_nonneg (mul_nonneg (h.nonneg i u) (h.nonneg k v)) (e0 u v)))
      ((arc_nonneg hq hF i m u v).mul (arc_nonneg hq hF k b v u)) (Le.refl _)
      (Le.mul (arc_nonneg hq hF i m u v) (arc_nonneg hq hF k b v u) b1 b2)
  · rw [← mul_sum]
    have hm : Nonneg (C (∑ u, ∑ v, P i u * P k v * e u v)) := Nonneg.C <|
      sum_nonneg fun u _ ↦ sum_nonneg fun v _ ↦
        mul_nonneg (mul_nonneg (h.nonneg i u) (h.nonneg k v)) (e0 u v)
    refine Le.mul hm (Nonneg.sum fun d _ ↦ ?_) (Le.refl _)
      (halves_bound hε i hb h3 hxy hp)
    have half (i : ZMod n) (u : Bool) : Nonneg (C (1 / 2 : ℝ)) := Nonneg.C (by norm_num)
    exact (arc_nonneg half (fun j ↦ (hD d j).nonneg') _ _ _ _).mul
      (arc_nonneg half (fun j ↦ (hD d j).nonneg') _ _ _ _)

/-- **The loss from the conflicts between two rows.** -/
theorem pair_bound (h : Rows P a) (hN : Near G a P ε) (hε : 0 ≤ ε) (h3 : 3 ≤ n)
    {i k : ZMod n} (hik : i ≠ k) {e : V → V → ℝ} (e0 : ∀ u v, 0 ≤ e u v)
    (he : ∀ u v, e u v ≠ 0 → place i (a i u) ≠ place k (a k v)) :
    Le (mean (fun i u ↦ C (P i u)) fun z ↦ C (e (z i) (z k)) * pairLoss G a i k z)
      (C (∑ u, ∑ v, P i u * P k v * e u v) * bound ε n) := by
  let g (x y : Bool) (u v : V) : ℝ := if a i u = x ∧ a k v = y then e u v else 0
  have hg (u v : V) : e u v = ∑ x, ∑ y, g x y u v := by
    cases hu : a i u <;> cases hv : a k v <;> simp [g, hu, hv]
  have key (x y : Bool) :
      Le (mean (fun i u ↦ C (P i u)) fun z ↦ C (g x y (z i) (z k)) * pairLoss G a i k z)
        (C (∑ u, ∑ v, P i u * P k v * g x y u v) * bound ε n) := by
    have g0 (u v : V) : 0 ≤ g x y u v := by
      simp only [g]
      split_ifs
      exacts [e0 u v, le_rfl]
    have g1 (u v : V) (h : g x y u v ≠ 0) : a i u = x ∧ a k v = y := by
      by_contra hc
      exact h (by simp only [g, hc, ite_false])
    by_cases hp : place i x = place k y
    · have g2 (u v : V) : g x y u v = 0 := by
        by_contra hc
        obtain ⟨h1, h2⟩ := g1 u v hc
        refine he u v (fun h0 ↦ hc (by simp [g, h0])) ?_
        rw [h1, h2, hp]
      simpa [g2, mean] using Le.refl 0
    by_cases hxy : x = false ∧ y = true
    · have h1 := pair_bound_aux h hN hε h3 hik.symm (e := fun v u ↦ g x y u v)
        (fun v u ↦ g0 u v) (x := y) (y := x) (by simp [hxy.1, hxy.2]) (Ne.symm hp)
        fun v u h ↦ (g1 u v h).symm
      have h2 (z : ZMod n → V) : pairLoss G a k i z = pairLoss G a i k z := by
        rw [pairLoss, pairLoss, pair_comm]
      simp only [h2] at h1
      rw [sum_comm] at h1
      simpa only [mul_comm (P k _)] using h1
    · exact pair_bound_aux h hN hε h3 hik g0 hxy hp g1
  have h1 := Le.sum fun x (_ : x ∈ (univ : Finset Bool)) ↦
    Le.sum fun y (_ : y ∈ (univ : Finset Bool)) ↦ key x y
  simp only [← mean_sum, ← sum_mul, ← map_sum, ← hg] at h1
  have h2 : ∑ x, ∑ y, ∑ u, ∑ v, P i u * P k v * g x y u v =
      ∑ u, ∑ v, P i u * P k v * e u v := by
    simp only [hg, Fintype.sum_bool, mul_add, sum_add_distrib]
  rwa [h2] at h1

end ClearRows.NearRing
