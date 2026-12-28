import CacBil
import CacRename

/-!
# From integer costs to the real forms, and from extreme weights to all weights
-/

namespace Cactus
open Finset
noncomputable section

/-! ### Digits -/

/-- the first `n` digits in base `B` are at most `b` -/
def digLe (B b : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | n + 1, F => Nat.ble (F % B) b && digLe B b n (F / B)

lemma pack_digit {B c : ℕ} (l : List ℕ) (h : c < B) :
    pack B (c :: l) % B = c ∧ pack B (c :: l) / B = pack B l := by
  rw [pack_cons, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h,
    Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt h, zero_add]
  exact ⟨rfl, rfl⟩

lemma digLe_spec {B b n : ℕ} {l : List ℕ} (hl : ∀ c ∈ l, c < B)
    (h : digLe B b n (pack B l) = true) : ∀ c ∈ l.take n, c ≤ b := by
  induction l generalizing n with
  | nil => simp
  | cons c l ih =>
    cases n with
    | zero => simp
    | succ n =>
      have d := pack_digit l (hl c (by simp))
      rw [digLe, d.1, d.2, Bool.and_eq_true, Nat.ble_eq] at h
      intro x hx
      rw [List.take_succ_cons, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact h.1
      · exact ih (fun c hc => hl c (by simp [hc])) h.2 x hx

/-! ### Bounds -/

lemma sum_mul_le (x y : L → ℕ) : ∑ a, x a * y a ≤ (∑ a, x a) * ∑ a, y a := by
  rw [sum_mul]
  exact sum_le_sum fun a _ => Nat.mul_le_mul_left _ (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ a))

lemma cv_le (cs : List (Option Q4)) (h : ∀ e, some e ∈ cs → ∀ a, ev e a ≤ 8) (f g : List L → ℕ) :
    cv cs f g ≤ 8 ^ cs.length * (sw cs.length f * sw cs.length g) := by
  induction cs generalizing f g with
  | nil => simp [cv, sw]
  | cons o cs ih =>
    have ih' := ih fun e he => h e (by simp [he])
    cases o with
    | none =>
      have := ih' (tl f) (tl g)
      rw [sw_tl, sw_tl] at this
      simp only [cv, List.length_cons, pow_succ]
      nlinarith
    | some e =>
      have he := h e (by simp)
      simp only [cv, List.length_cons, pow_succ, sw]
      calc ∑ a, ev e a * cv cs (hd f a) (hd g a)
          ≤ ∑ a, 8 * (8 ^ cs.length * (sw cs.length (hd f a) * sw cs.length (hd g a))) :=
            sum_le_sum fun a _ => Nat.mul_le_mul (he a) (ih' _ _)
        _ = 8 ^ cs.length * 8 * ∑ a, sw cs.length (hd f a) * sw cs.length (hd g a) := by
            rw [mul_sum]; exact sum_congr rfl fun a _ => by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (sum_mul_le _ _)

/-! ### Real forms -/

lemma bf_sumr {X ι : Type*} [Fintype X] [Fintype ι] (K : X → X → ℝ) (f : X → ℝ) (g : ι → X → ℝ) :
    bf K f (fun x => ∑ i, g i x) = ∑ i, bf K f (g i) := by
  unfold bf
  simp only [mul_sum]
  calc ∑ x, ∑ y, ∑ i, K x y * (f x * g i y) = ∑ x, ∑ i, ∑ y, K x y * (f x * g i y) :=
        sum_congr rfl fun x _ => sum_comm
    _ = _ := sum_comm

/-- the weights of a choice -/
def kq {k : ℕ} (cs : Fin k → Option Q4) (j : Fin k) : Option (L → ℝ) :=
  (cs j).map fun e a => (ev e a : ℝ) / 6

/-- a law on words as functions -/
def fw (k : ℕ) (f : List L → ℕ) (z : Fin k → L) : ℝ := f (List.ofFn z)

lemma sum_cons {k : ℕ} {β : Type*} [AddCommMonoid β] (F : (Fin (k + 1) → L) → β) :
    ∑ z, F z = ∑ a : L, ∑ z : Fin k → L, F (Fin.cons a z) := by
  rw [← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (k + 1) => L), Fintype.sum_prod_type]
  rfl

lemma fw_cons {k : ℕ} (f : List L → ℕ) (a : L) (z : Fin k → L) :
    fw (k + 1) f (Fin.cons a z) = fw k (hd f a) z := by
  simp [fw, hd, List.ofFn_succ]

lemma sum_fw (k : ℕ) (f : List L → ℕ) : ∑ z, fw k f z = sw k f := by
  induction k generalizing f with
  | zero => simp [fw, sw]
  | succ k ih =>
    rw [sum_cons]
    simp only [fw_cons, ih, sw, Nat.cast_sum]

lemma fw_tl (k : ℕ) (f : List L → ℕ) (z : Fin k → L) : fw k (tl f) z = ∑ a, fw k (hd f a) z := by
  simp [fw, tl]

lemma cv_real {k : ℕ} (cs : Fin k → Option Q4) (f g : List L → ℕ) :
    (cv (List.ofFn cs) f g : ℝ) = 3 ^ k * bf (Kr (kq cs)) (fw k f) (fw k g) := by
  induction k generalizing f g with
  | zero => simp [cv, bf, Kr, fw]
  | succ k ih =>
    have e : bf (Kr (kq cs)) (fw (k + 1) f) (fw (k + 1) g) = ∑ a, ∑ b, ker (kq cs 0) a b
        * bf (Kr (kq fun j => cs j.succ)) (fw k (hd f a)) (fw k (hd g b)) := by
      unfold bf
      rw [sum_cons]
      refine sum_congr rfl fun a _ => ?_
      simp only [sum_cons, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun b _ => sum_congr rfl fun z _ => sum_congr rfl fun z' _ => ?_
      rw [fw_cons, fw_cons]
      have : Kr (kq cs) (Fin.cons a z) (Fin.cons b z')
          = ker (kq cs 0) a b * Kr (kq fun j => cs j.succ) z z' := by
        unfold Kr; rw [Fin.prod_univ_succ]; rfl
      rw [this]; ring
    rw [e, List.ofFn_succ]
    cases h : cs 0 with
    | none =>
      have h' : kq cs 0 = none := by simp [kq, h]
      simp only [cv, Nat.cast_mul, ih, h', ker, one_mul, Nat.cast_ofNat]
      have : bf (Kr (kq fun j => cs j.succ)) (fw k (tl f)) (fw k (tl g))
          = ∑ a, ∑ b, bf (Kr (kq fun j => cs j.succ)) (fw k (hd f a)) (fw k (hd g b)) := by
        have e1 : fw k (tl f) = fun z => ∑ a, 1 * fw k (hd f a) z := by
          funext z; simp only [fw_tl, one_mul]
        have e2 : fw k (tl g) = fun z => ∑ a, fw k (hd g a) z := by
          funext z; simp only [fw_tl]
        rw [e1, bf_sum_left]
        exact sum_congr rfl fun a _ => by rw [one_mul, e2, bf_sumr]
      rw [this]; ring
    | some w =>
      have h' : kq cs 0 = some fun a => (ev w a : ℝ) / 6 := by simp [kq, h]
      simp only [cv, Nat.cast_sum, Nat.cast_mul, ih, h', ker, ite_mul, zero_mul, sum_ite_eq, mem_univ,
        ite_true, mul_sum]
      exact sum_congr rfl fun a _ => by ring

/-! ### All weights from the extreme ones -/

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- the constant 1 or one of the largest `W_A` -/
def Xt (H : Finset L) (w : L → ℝ) : Prop :=
  w = (fun _ => 1) ∨ ∃ A ⊆ H, H.Nonempty ∧ A.card = min 2 H.card ∧ w = WA A

lemma Xt.nonneg {H : Finset L} {w : L → ℝ} (h : Xt H w) (a : L) : 0 ≤ w a := by
  rcases h with rfl | ⟨A, _, _, _, rfl⟩
  · exact zero_le_one
  · unfold WA; split_ifs <;> norm_num

/-- replacing the weight of one row -/
def up (k : J → Option (L → ℝ)) (j : J) (w : L → ℝ) : J → Option (L → ℝ) :=
  Function.update k j (some w)

/-- nonnegative weights -/
def Nn (k : J → Option (L → ℝ)) : Prop := ∀ j w, k j = some w → ∀ a, 0 ≤ w a

omit [Fintype J] in
lemma Nn.up {k : J → Option (L → ℝ)} (h : Nn k) (j : J) {w : L → ℝ} (hw : ∀ a, 0 ≤ w a) :
    Nn (up k j w) := by
  intro i v e
  unfold Cactus.up at e
  by_cases hi : i = j
  · subst hi; rw [Function.update_self] at e; cases e; exact hw
  · rw [Function.update_of_ne hi] at e; exact h i v e

/-- It is enough to test the extreme weights. -/
theorem ext_all {h : J → Finset L} (hc : ∀ j, (h j).card ≤ 3) {P : (J → Option (L → ℝ)) → Prop}
    (lower : ∀ k j w w', Nn k → (∀ a, 0 ≤ w a) → (∀ a, w a ≤ w' a) → P (up k j w') → P (up k j w))
    (mix : ∀ k j w w' t, Nn k → (∀ a, 0 ≤ w a) → (∀ a, 0 ≤ w' a) → 0 ≤ t → t ≤ 1 → P (up k j w) →
      P (up k j w') → P (up k j fun a => t * w a + (1 - t) * w' a))
    (base : ∀ k, (∀ j w, k j = some w → Xt (h j) w) → Ne k → P k) :
    ∀ k, Adm h k → Ne k → P k := by
  have key : ∀ s : Finset J, ∀ k, (∀ j w, k j = some w → if j ∈ s then Wt (h j) w else Xt (h j) w) →
      Ne k → P k := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact fun k hk ne => base k (fun j w e => by simpa using hk j w e) ne
    | insert j s hj IH =>
      intro k hk ne
      have nn : Nn k := fun i w e => by
        have := hk i w e
        split_ifs at this
        exacts [this.nonneg, this.nonneg]
      cases e : k j with
      | none =>
        refine IH k (fun i w ei => ?_) ne
        have := hk i w ei
        by_cases hi : i = j
        · subst hi; rw [e] at ei; cases ei
        · simpa [mem_insert, hi] using this
      | some w =>
        have hw : Wt (h j) w := by simpa using hk j w e
        have IH' : ∀ u, Xt (h j) u → P (up k j u) := fun u hu => by
          refine IH _ (fun i v ei => ?_) ⟨j, by simp [up]⟩
          unfold up at ei
          by_cases hi : i = j
          · subst hi; rw [Function.update_self] at ei; cases ei; rwa [ite_eq_right hj]
          · rw [Function.update_of_ne hi] at ei
            simpa [mem_insert, hi] using hk i v ei
        have := Wt.extreme (hc j) (P := fun u => (∀ a, 0 ≤ u a) ∧ P (up k j u))
          (fun u u' h0 hle hu => ⟨h0, lower k j u u' nn h0 hle hu.2⟩)
          (fun u u' t t0 t1 hu hu' => ⟨fun a => add_nonneg (mul_nonneg t0 (hu.1 a))
            (mul_nonneg (by linarith) (hu'.1 a)), mix k j u u' t nn hu.1 hu'.1 t0 t1 hu.2 hu'.2⟩)
          ⟨fun _ => zero_le_one, IH' _ (Or.inl rfl)⟩
          (fun A hA hH hc' => ⟨(Xt.nonneg (Or.inr ⟨A, hA, hH, hc', rfl⟩)),
            IH' _ (Or.inr ⟨A, hA, hH, hc', rfl⟩)⟩) hw
        have e' : up k j w = k := by unfold up; rw [← e]; exact Function.update_eq_self j k
        rw [← e']; exact this.2
  exact fun k hk ne => key univ k (fun j w e => by simpa using hk j w e) ne

lemma Kr_up (k : J → Option (L → ℝ)) (j : J) (w : L → ℝ) (z z' : J → L) :
    Kr (up k j w) z z' = ker (some w) (z j) (z' j) * ∏ i ∈ univ.erase j, ker (k i) (z i) (z' i) := by
  unfold Kr up
  rw [← mul_prod_erase univ _ (mem_univ j), Function.update_self]
  congr 1
  exact prod_congr rfl fun i hi => by rw [Function.update_of_ne (ne_of_mem_erase hi)]

lemma Kr_up_mono {k : J → Option (L → ℝ)} (hk : Nn k) (j : J) {w w' : L → ℝ}
    (h : ∀ a, w a ≤ w' a) (z z' : J → L) : Kr (up k j w) z z' ≤ Kr (up k j w') z z' := by
  rw [Kr_up, Kr_up]
  refine mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun i _ => (cp_ker _ (hk i)).nonneg _ _)
  simp only [ker]
  split_ifs
  · linarith [h (z j)]
  · exact le_rfl

lemma Kr_up_mix (k : J → Option (L → ℝ)) (j : J) (w w' : L → ℝ) (t : ℝ) (z z' : J → L) :
    Kr (up k j fun a => t * w a + (1 - t) * w' a) z z'
      = t * Kr (up k j w) z z' + (1 - t) * Kr (up k j w') z z' := by
  rw [Kr_up, Kr_up, Kr_up]
  simp only [ker]
  split_ifs <;> ring

lemma qf_mix {X : Type*} [Fintype X] {K K₁ K₂ : X → X → ℝ} {t : ℝ}
    (h : ∀ x y, K x y = t * K₁ x y + (1 - t) * K₂ x y) (f : X → ℝ) :
    qf K f = t * qf K₁ f + (1 - t) * qf K₂ f := by
  unfold qf bf
  simp only [h, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- a bound for all extreme weights holds for all weights -/
theorem qf_all {h : J → Finset L} (hc : ∀ j, (h j).card ≤ 3) {F : (J → L) → ℝ} (hF : ∀ z, 0 ≤ F z)
    {c : ℝ} (base : ∀ k, (∀ j w, k j = some w → Xt (h j) w) → Ne k → qf (Kr k) F ≤ c) :
    ∀ k, Adm h k → Ne k → qf (Kr k) F ≤ c := by
  refine ext_all hc (P := fun k => qf (Kr k) F ≤ c) (fun k j w w' hk _ hle hu => ?_)
    (fun k j w w' t _ _ _ t0 t1 hu hu' => ?_) base
  · exact (bf_mono (Kr_up_mono hk j hle) hF hF).trans hu
  · rw [qf_mix (Kr_up_mix k j w w' t)]
    have := mul_le_mul_of_nonneg_left hu t0
    have := mul_le_mul_of_nonneg_left hu' (by linarith : 0 ≤ 1 - t)
    linarith

/-! ### The list of extreme weights -/

/-- the weights `6w` for the hosts given by four truth values -/
def exq (h0 h1 h2 h3 : Bool) : List Q4 :=
  (6, 6, 6, 6) :: ((if h0 && !h1 && !h2 && !h3 then [(8, 4, 4, 4)] else []) ++
    (if !h0 && h1 && !h2 && !h3 then [(4, 8, 4, 4)] else []) ++
    (if !h0 && !h1 && h2 && !h3 then [(4, 4, 8, 4)] else []) ++
    (if !h0 && !h1 && !h2 && h3 then [(4, 4, 4, 8)] else []) ++
    (if h0 && h1 then [(8, 8, 4, 4)] else []) ++ (if h0 && h2 then [(8, 4, 8, 4)] else []) ++
    (if h0 && h3 then [(8, 4, 4, 8)] else []) ++ (if h1 && h2 then [(4, 8, 8, 4)] else []) ++
    (if h1 && h3 then [(4, 8, 4, 8)] else []) ++ if h2 && h3 then [(4, 4, 8, 8)] else [])

lemma exq_le : ∀ h0 h1 h2 h3 : Bool, ∀ e ∈ exq h0 h1 h2 h3, ∀ a, ev e a ≤ 8 := by decide

lemma exq_WA : ∀ H A : Finset L, A ⊆ H → H.Nonempty → A.card = min 2 H.card →
    ∃ e ∈ exq (decide (0 ∈ H)) (decide (1 ∈ H)) (decide (2 ∈ H)) (decide (3 ∈ H)),
      ∀ a, ev e a = if a ∈ A then 8 else 4 := by decide +kernel

lemma exq_spec {H : Finset L} {w : L → ℝ} (h : Xt H w) :
    ∃ e ∈ exq (decide (0 ∈ H)) (decide (1 ∈ H)) (decide (2 ∈ H)) (decide (3 ∈ H)),
      w = fun a => (ev e a : ℝ) / 6 := by
  rcases h with rfl | ⟨A, hA, hH, hc, rfl⟩
  · refine ⟨_, List.mem_cons_self, ?_⟩
    funext a
    fin_cases a <;> simp [ev]
  · obtain ⟨e, he, h⟩ := exq_WA H A hA hH hc
    refine ⟨e, he, ?_⟩
    funext a
    rw [h, WA]; split_ifs <;> norm_num

/-- membership in the list of choices -/
lemma mem_ch {k : ℕ} (E : Fin k → List Q4) (cs : Fin k → Option Q4)
    (h : ∀ j e, cs j = some e → e ∈ E j) : List.ofFn cs ∈ ch (List.ofFn E) := by
  induction k with
  | zero => simp [ch]
  | succ k ih =>
    rw [List.ofFn_succ, List.ofFn_succ]
    have := ih (fun j => E j.succ) (fun j => cs j.succ) fun j e he => h j.succ e he
    simp only [ch, List.mem_append, List.mem_flatMap, List.mem_map]
    cases e : cs 0 with
    | none => exact Or.inr ⟨_, this, rfl⟩
    | some w => exact Or.inl ⟨w, h 0 w e, _, this, rfl⟩

lemma ch_split (R : List (List Q4)) :
    ∃ c, ch R = c ++ [List.replicate R.length none] := by
  induction R with
  | nil => exact ⟨[], rfl⟩
  | cons E R ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨(E.flatMap fun e => (ch R).map (some e :: ·)) ++ c.map (none :: ·), ?_⟩
    rw [ch, hc, List.map_append, List.append_assoc]
    rfl

/-- the choices except for the last one, no weight at all -/
lemma mem_take {R : List (List Q4)} {cs : List (Option Q4)} (h : cs ∈ ch R) (e : Q4)
    (he : some e ∈ cs) : cs ∈ (ch R).take ((ch R).length - 1) := by
  obtain ⟨c, hc⟩ := ch_split R
  rw [hc] at h ⊢
  rw [List.length_append, List.length_singleton, Nat.add_sub_cancel, List.take_left]
  rw [List.mem_append, List.mem_singleton] at h
  rcases h with h | rfl
  · exact h
  · rw [List.mem_replicate] at he; cases he.2

lemma ch_le {R : List (List Q4)} (hR : ∀ E ∈ R, ∀ e ∈ E, ∀ a, ev e a ≤ 8)
    {cs : List (Option Q4)} (h : cs ∈ ch R) : ∀ e, some e ∈ cs → ∀ a, ev e a ≤ 8 := by
  induction R generalizing cs with
  | nil => simp [ch] at h; simp [h]
  | cons E R ih =>
    have ih' := fun {cs} => ih (cs := cs) fun E hE => hR E (by simp [hE])
    simp only [ch, List.mem_append, List.mem_flatMap, List.mem_map] at h
    rcases h with ⟨w, hw, x, hx, rfl⟩ | ⟨x, hx, rfl⟩ <;> intro e he
    · rw [List.mem_cons] at he
      rcases he with he | he
      · cases he; exact hR E (by simp) _ hw
      · exact ih' hx e he
    · rw [List.mem_cons] at he
      rcases he with he | he
      · cases he
      · exact ih' hx e he

end
end Cactus
