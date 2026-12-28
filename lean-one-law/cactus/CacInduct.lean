import CacContract

/-!
# All cycles have rooted laws, given the finite statement

`Fin1` is the case of two rows. `FinBig` says that a saturated cycle without K₂₂ has a rooted law or
contains a removable window with fewer rows than the cycle has besides the root.
-/

namespace Cactus
open Finset
noncomputable section

/-- no link contains a K₂₂ -/
def NoK (n : ℕ) (H : ℕ → Lk) : Prop := ∀ i ≤ n, ∀ a a' b b', a ≠ a' → b ≠ b' →
  ¬ (H i a b = true ∧ H i a b' = true ∧ H i a' b = true ∧ H i a' b' = true)

/-- no conflict can be added between two labels with one conflict in neighbouring rows other than
the root, and none between a label with one conflict and a label of the root without conflicts -/
def Sat (n : ℕ) (H : ℕ → Lk) : Prop :=
  (∀ i, 1 ≤ i → i < n → ∀ a b, H i a b = false → din (H (i - 1)) a + dout (H i) a = 1 →
    din (H i) b + dout (H (i + 1)) b ≠ 1) ∧
  ∀ r, dout (H 0) r + din (H n) r = 0 →
    (∀ b, din (H 0) b + dout (H 1) b ≠ 1) ∧ ∀ b, din (H (n - 1)) b + dout (H n) b ≠ 1

def Fin1 : Prop := ∀ H, V 1 H → RC 1 H

def FinBig : Prop := ∀ n, 2 ≤ n → ∀ H, V n H → NoK n H → Sat n H →
  RC n H ∨ ∃ i k M, 1 ≤ k ∧ k < n ∧ i + k ≤ n ∧ Rem k (fun t => H (i + t)) M

/-- one more conflict in the link `i` -/
def add (H : ℕ → Lk) (i : ℕ) (a b : L) (j : ℕ) : Lk :=
  fun x y => H j x y || decide (j = i ∧ x = a ∧ y = b)

lemma dout_add {H : ℕ → Lk} {i : ℕ} {a b : L} (h : H i a b = false) (j : ℕ) (x : L) :
    dout (add H i a b j) x = dout (H j) x + if j = i ∧ x = a then 1 else 0 := by
  unfold dout add
  split_ifs with h'
  · obtain ⟨rfl, rfl⟩ := h'
    rw [← card_insert_of_notMem (a := b) (s := {y | H j x y = true}) (by simp [h])]
    congr 1
    ext y
    simp [or_comm]
  · rw [add_zero]
    congr 1
    ext y
    simp only [Bool.or_eq_true, decide_eq_true_eq, mem_filter, mem_univ, true_and]
    exact ⟨fun h => h.resolve_right fun h => h' ⟨h.1, h.2.1⟩, Or.inl⟩

lemma din_add {H : ℕ → Lk} {i : ℕ} {a b : L} (h : H i a b = false) (j : ℕ) (y : L) :
    din (add H i a b j) y = din (H j) y + if j = i ∧ y = b then 1 else 0 := by
  unfold din add
  split_ifs with h'
  · obtain ⟨rfl, rfl⟩ := h'
    rw [← card_insert_of_notMem (a := a) (s := {x | H j x y = true}) (by simp [h])]
    congr 1
    ext x
    simp [or_comm]
  · rw [add_zero]
    congr 1
    ext x
    simp only [Bool.or_eq_true, decide_eq_true_eq, mem_filter, mem_univ, true_and]
    exact ⟨fun h => h.resolve_right fun h => h' ⟨h.1, h.2.2⟩, Or.inl⟩

lemma add_ok {n i : ℕ} {H : ℕ → Lk} {a b : L} (hV : V n H) (hn : 2 ≤ n)
    (h0 : H i a b = false)
    (ha0 : i = 0 → dout (H 0) a + din (H n) a = 0)
    (ha1 : i ≠ 0 → din (H (i - 1)) a + dout (H i) a = 1)
    (hb0 : i = n → dout (H 0) b + din (H n) b = 0)
    (hb1 : i ≠ n → din (H i) b + dout (H (i + 1)) b = 1) :
    V n (add H i a b) ∧ (RC n (add H i a b) → RC n H) := by
  have le : ∀ j x y, H j x y = true → add H i a b j x y = true := fun j x y h => by simp [add, h]
  refine ⟨⟨fun j hj => ?_, fun j hj x => ?_, fun r => ?_⟩, fun h => h.mono (fun j _ => le j) ?_ ?_⟩
  · obtain ⟨x, y, h⟩ := hV.ne j hj
    exact ⟨x, y, le _ _ _ h⟩
  · rw [din_add h0, dout_add h0]
    have := hV.deg j hj x
    by_cases h1 : j = i ∧ x = b
    · obtain ⟨rfl, rfl⟩ := h1
      rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_right (by omega)]
      have := hb1 (by omega); omega
    · rw [ite_eq_right h1]
      by_cases h2 : j + 1 = i ∧ x = a
      · obtain ⟨rfl, rfl⟩ := h2
        rw [ite_eq_left ⟨rfl, rfl⟩]
        have := ha1 (by omega); rw [Nat.add_sub_cancel] at this; omega
      · rw [ite_eq_right h2]; omega
  · rw [din_add h0, dout_add h0]
    have := hV.root r
    by_cases h1 : 0 = i ∧ r = a
    · obtain ⟨rfl, rfl⟩ := h1
      rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_right (by omega)]
      have := ha0 rfl; omega
    · rw [ite_eq_right h1]
      by_cases h2 : n = i ∧ r = b
      · obtain ⟨rfl, rfl⟩ := h2
        rw [ite_eq_left ⟨rfl, rfl⟩]
        have := hb0 rfl; omega
      · rw [ite_eq_right h2]; omega
  · intro j j1 jn x hx
    rw [mem_hst_iff] at hx ⊢
    rw [din_add h0, dout_add h0, hx.1, hx.2]
    constructor
    · rw [ite_eq_right]
      rintro ⟨h1, rfl⟩
      have := hb1 (by omega)
      rw [← h1, Nat.sub_add_cancel j1] at this
      omega
    · rw [ite_eq_right]
      rintro ⟨rfl, rfl⟩
      have := ha1 (by omega)
      omega
  · intro r hr
    rw [mem_Dr] at hr ⊢
    rw [din_add h0, dout_add h0] at hr
    by_cases h1 : 0 = i ∧ r = a
    · obtain ⟨rfl, rfl⟩ := h1
      rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_right (by omega)] at hr
      have := ha0 rfl; omega
    · rw [ite_eq_right h1] at hr
      by_cases h2 : n = i ∧ r = b
      · obtain ⟨rfl, rfl⟩ := h2
        rw [ite_eq_left ⟨rfl, rfl⟩] at hr
        have := hb0 rfl; omega
      · rw [ite_eq_right h2] at hr; omega

/-- number of conflicts -/
def mu (n : ℕ) (H : ℕ → Lk) : ℕ := ∑ j ∈ range (n + 1), ∑ x, dout (H j) x

lemma mu_le (n : ℕ) (H : ℕ → Lk) : mu n H ≤ (n + 1) * 16 := by
  unfold mu
  refine (sum_le_card_nsmul _ _ 16 fun j _ => ?_).trans (by simp)
  refine (sum_le_card_nsmul _ _ 4 fun x _ => ?_).trans (by simp)
  exact (card_le_univ _).trans (by simp)

lemma mu_add {n i : ℕ} {H : ℕ → Lk} {a b : L} (h : H i a b = false) (hi : i ≤ n) :
    mu n (add H i a b) = mu n H + 1 := by
  unfold mu
  simp only [dout_add h, sum_add_distrib]
  congr 1
  rw [sum_eq_single i (fun j _ hj => by simp [hj]) (fun h => absurd (mem_range.2 (by omega)) h)]
  simp

lemma V.del {n i : ℕ} {H : ℕ → Lk} (hV : V (n + 1) H) (hi : i ≤ n) (k : K22 (H i)) :
    V n (del H i) := by
  have dl : ∀ x : L, x < 2 ∨ 2 ≤ x := fun x => lt_or_ge x 2
  refine ⟨fun j hj => ?_, fun j hj x => ?_, fun a => ?_⟩
  · by_cases h : j < i
    · rw [del_lt h]; exact hV.ne j (by omega)
    · rw [del_ge (by omega)]; exact hV.ne _ (by omega)
  · rcases lt_trichotomy (j + 1) i with h | h | h
    · rw [del_lt h, del_lt (by omega)]; exact hV.deg j (by omega) x
    · subst h
      rw [del_lt (by omega), del_ge le_rfl]
      have F : Full (H j) (H (j + 1)) (H (j + 1 + 1)) :=
        Full.of k (hV.deg j (by omega)) (hV.deg (j + 1) (by omega))
      rcases dl x with h | h
      · rw [F.a x h]; have := hV.deg (j + 1) (by omega) x; omega
      · rw [F.b x h]; have := hV.deg j (by omega) x; omega
    · rw [del_ge (by omega), del_ge (by omega)]; exact hV.deg _ (by omega) x
  · rw [del_ge hi]
    rcases Nat.eq_zero_or_pos i with rfl | h
    · rw [del_ge le_rfl, zero_add]
      have F : Full (H (n + 1)) (H 0) (H 1) :=
        Full.of k (fun x => by rw [add_comm]; exact hV.root x) fun y => hV.deg 0 (by omega) y
      rcases dl a with h | h
      · rw [F.a a h]; have := hV.deg 0 (by omega) a; rw [zero_add] at this; omega
      · rw [F.b a h]; have := hV.root a; omega
    · rw [del_lt h]; exact hV.root a

lemma perm01 : ∀ a a' : L, a ≠ a' → ∃ α : Equiv.Perm L, α 0 = a ∧ α 1 = a' := by decide
lemma perm23 : ∀ a a' : L, a ≠ a' → ∃ α : Equiv.Perm L, α 2 = a ∧ α 3 = a' := by decide

/-- a cycle with a K₂₂ in a link that does not lead back to the root -/
lemma RC.of_K22 {m i : ℕ} {H : ℕ → Lk} (hm : 1 ≤ m) (IH : ∀ H, V m H → RC m H)
    (hV : V (m + 1) H) (hi : i ≤ m) {a a' b b' : L} (ha : a ≠ a') (hb : b ≠ b')
    (h : H i a b = true ∧ H i a b' = true ∧ H i a' b = true ∧ H i a' b' = true) :
    RC (m + 1) H := by
  obtain ⟨α, a0, a1⟩ := perm01 a a' ha
  obtain ⟨γ, g2, g3⟩ := perm23 b b' hb
  set π : ℕ → Equiv.Perm L := fun j => if j = i then α else if j = i + 1 then γ else
    if i = 0 ∧ j = m + 1 + 1 then α else 1 with hπ
  have e : π (m + 1 + 1) = π 0 := by
    simp only [hπ]
    by_cases h0 : i = 0
    · subst h0
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by simp),
        ite_eq_left rfl]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  have p1 : π i = α := ite_eq_left rfl
  have p2 : π (i + 1) = γ := by simp [hπ]
  refine RC.of_rn π e ?_
  have hV' := hV.rn π e
  have k : K22 (Cactus.rn π H i) := by
    unfold K22 Cactus.rn
    rw [p1, p2, a0, a1, g2, g3]; exact h
  have R := IH _ (hV'.del hi k)
  rcases Nat.eq_zero_or_pos i with h0 | h0
  · subst h0; exact RC.contract_root hm hV' k R
  · exact RC.contract h0 hi hV' k R

theorem V.replace {n i k : ℕ} {H : ℕ → Lk} {M : Lk} (hV : V n H) (hk : 1 ≤ k) (hkn : k < n)
    (hik : i + k ≤ n) (R : Rem k (fun t => H (i + t)) M) : V (n - k) (rep H i k M) := by
  obtain ⟨M0, M1, M2, _⟩ := R
  simp only [add_zero] at M1
  refine ⟨fun j hj => ?_, fun j hj x => ?_, fun a => ?_⟩
  · rcases lt_trichotomy j i with h | h | h
    · rw [rep_lt h]; exact hV.ne j (by omega)
    · rw [h, rep_self]; exact M0
    · rw [rep_gt h]; exact hV.ne _ (by omega)
  · rcases lt_trichotomy (j + 1) i with h | h | h
    · rw [rep_lt h, rep_lt (by omega)]; exact hV.deg j (by omega) x
    · subst h
      rw [rep_lt (by omega), rep_self]
      exact (Nat.add_le_add_left (M1 x) _).trans (hV.deg j (by omega) x)
    · rw [rep_gt h]
      by_cases h' : j = i
      · subst h'
        rw [rep_self, show j + 1 + k = j + k + 1 by omega]
        exact (Nat.add_le_add_right (M2 x) _).trans (hV.deg (j + k) (by omega) x)
      · rw [rep_gt (by omega), show j + 1 + k = j + k + 1 by omega]
        exact hV.deg (j + k) (by omega) x
  · refine le_trans (Nat.add_le_add ?_ ?_) (hV.root a)
    · rcases Nat.eq_zero_or_pos i with h | h
      · subst h; rw [rep_self]; exact M1 a
      · rw [rep_lt h]
    · by_cases h : i = n - k
      · have := M2 a; beta_reduce at this
        rw [show i + k = n by omega] at this
        rw [← h, rep_self]; exact this
      · rw [rep_gt (by omega), Nat.sub_add_cancel (by omega)]

/-- **Every cycle is in the class 𝓡**, given the finite statement. -/
theorem cycles (F1 : Fin1) (F2 : FinBig) : ∀ n, 1 ≤ n → ∀ H, V n H → RC n H := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
  intro hn
  rcases hn.eq_or_lt with rfl | hn2
  · exact F1
  replace hn2 : 2 ≤ n := hn2
  suffices ∀ m H, (n + 1) * 16 - mu n H = m → V n H → RC n H from fun H => this _ H rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m IHm =>
  intro H hm hV
  -- links with a K₂₂
  by_cases hK : NoK n H
  swap
  · unfold NoK at hK
    push Not at hK
    obtain ⟨i, hi, a, a', b, b', ha, hb, h⟩ := hK
    obtain ⟨p, rfl⟩ : ∃ p, n = p + 1 := ⟨n - 1, by omega⟩
    have IH' := IH p (by omega) (by omega)
    rcases hi.eq_or_lt with rfl | hi'
    · refine RC.of_rv ?_
      refine RC.of_K22 (i := 0) (by omega) IH' hV.rv (by omega) hb ha ?_
      simp only [Cactus.rv, Nat.sub_zero]
      exact ⟨h.1, h.2.2.1, h.2.1, h.2.2.2⟩
    · exact RC.of_K22 (by omega) IH' hV (by omega) ha hb h
  -- more conflicts
  have more : ∀ i ≤ n, ∀ a b, H i a b = false → V n (add H i a b) ∧
      (RC n (add H i a b) → RC n H) → RC n H := by
    intro i hi a b h0 h
    refine h.2 (IHm _ ?_ _ rfl h.1)
    have h1 := mu_add h0 hi
    have h2 := mu_le n (add H i a b)
    omega
  by_cases hS : Sat n H
  · rcases F2 n hn2 H hV hK hS with h | ⟨i, k, M, k1, k2, k3, R⟩
    · exact h
    · have := RC.window (by omega) (by omega) k1 R
        (IH (n - k) (by omega) (by omega) _ (hV.replace k1 k2 k3 R))
      rwa [Nat.sub_add_cancel (by omega)] at this
  · unfold Sat at hS
    rw [not_and_or] at hS
    rcases hS with hS | hS
    · push Not at hS
      obtain ⟨i, i1, i2, a, b, h0, ha, hb⟩ := hS
      exact more i (by omega) a b h0 (add_ok hV hn2 h0 (fun h => by omega) (fun _ => ha)
        (fun h => by omega) fun _ => hb)
    · push Not at hS
      obtain ⟨r, hr, h⟩ := hS
      by_cases hb : ∃ b, din (H 0) b + dout (H 1) b = 1
      · obtain ⟨b, hb⟩ := hb
        have h0 : H 0 r b = false := dout_eq_zero.1 (by omega) b
        exact more 0 (by omega) r b h0 (add_ok hV hn2 h0 (fun _ => hr) (fun h => absurd rfl h)
          (fun h => by omega) fun _ => hb)
      · obtain ⟨b, hb⟩ := h fun b hb' => hb ⟨b, hb'⟩
        have h0 : H n b r = false := din_eq_zero.1 (by omega) b
        exact more n le_rfl b r h0 (add_ok hV hn2 h0 (fun h => by omega) (fun _ => hb)
          (fun _ => hr) fun h => absurd rfl h)

end
end Cactus

#print axioms Cactus.cycles
