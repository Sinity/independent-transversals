import CacTree
import CacHull
import Target

/-!
# The cactus theorem at degree two

The final statements, in the terms of `Main.lean` and `Target.lean`. A system has the rows `I` and the
labels `I × Fin (2 * 2)`.
-/

namespace Cactus
open Finset
noncomputable section

variable {I : Type*} [Fintype I]

open scoped Classical in
/-- labels of the row `i` without conflicts -/
def Hosts (G : SimpleGraph (I × Fin (2 * 2))) (i : I) : Finset (Fin 4) :=
  {a | ∀ w, ¬ G.Adj (i, a) w}

open scoped Classical in
/-- `c_S(P;W)` -/
def cost (P : (I → Fin (2 * 2)) → ℝ) (S : Finset I) (W : I → Fin 4 → ℝ) : ℝ :=
  2 ^ S.card * ∑ y : S → Fin (2 * 2), Thick.marginal P S y ^ 2 * ∏ r : S, W r (y r)

open scoped Classical in
/-- `P` is a strong law: a law on the independent transversals such that `c_S(P;W) ≤ 1/2` for all
nonempty `S` and all weights `W_r ∈ 𝒲(H_r)`, where `H_r` is the set of hosts of the row `r`. -/
def Strong (G : SimpleGraph (I × Fin (2 * 2))) (P : (I → Fin (2 * 2)) → ℝ) : Prop :=
  (∀ z, 0 ≤ P z) ∧ ∑ z, P z = 1 ∧ (∀ z, P z ≠ 0 → ∀ i j, ¬ G.Adj (i, z i) (j, z j)) ∧
    ∀ S : Finset I, S.Nonempty → ∀ W : I → Fin 4 → ℝ, (∀ r ∈ S, Weight (Hosts G r) (W r)) →
      cost P S W ≤ 1 / 2

/-- strong laws are good -/
theorem Strong.good {G : SimpleGraph (I × Fin (2 * 2))} {P : (I → Fin (2 * 2)) → ℝ}
    (h : Strong G P) : Thick.Good G P := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun S hS => ?_⟩
  have := h.2.2.2 S hS (fun _ _ => 1) fun r _ => Weight.one _
  simpa [cost] using this

/-! ### Quadratic forms and costs -/

variable {J : Type*} [Fintype J] [DecidableEq J]

lemma Kr_eq (S : Finset J) (W : J → L → ℝ) (z z' : J → L) :
    Kr (fun j => if j ∈ S then some (W j) else none) z z' =
      if (fun j : S => z j) = (fun j : S => z' j) then 2 ^ S.card * ∏ j : S, W j (z j) else 0 := by
  unfold Kr
  have e : ∀ j, ker (if j ∈ S then some (W j) else none) (z j) (z' j)
      = if j ∈ S then (if z j = z' j then 2 * W j (z j) else 0) else 1 := fun j => by
    split_ifs <;> simp_all [ker]
  simp only [e]
  rw [prod_ite_mem, univ_inter]
  split_ifs with h
  · have h : ∀ j ∈ S, z j = z' j := fun j hj => congrFun h ⟨j, hj⟩
    rw [prod_congr rfl fun j hj => ite_eq_left (h j hj), prod_mul_distrib, prod_const,
      ← prod_coe_sort S fun j => W j (z j)]
  · have : ∃ j ∈ S, z j ≠ z' j := by
      by_contra h'
      push Not at h'
      exact h (funext fun j => h' j j.2)
    obtain ⟨j, hj, hne⟩ := this
    exact prod_eq_zero hj (ite_eq_right hne)

lemma marg_eq (S : Finset J) (P : (J → L) → ℝ) (y : S → L) :
    Thick.marginal P S y = ∑ z, if (fun j : S => z j) = y then P z else 0 := by
  unfold Thick.marginal
  exact sum_congr (by congr; exact Subsingleton.elim _ _) fun z _ => by congr

lemma qf_eq (S : Finset J) (W : J → L → ℝ) (P : (J → L) → ℝ) :
    qf (Kr fun j => if j ∈ S then some (W j) else none) P =
      2 ^ S.card * ∑ y : S → L, Thick.marginal P S y ^ 2 * ∏ j : S, W j (y j) := by
  have e : ∀ y : S → L, Thick.marginal P S y ^ 2 * ∏ j : S, W j (y j)
      = ∑ z, if (fun j : S => z j) = y then P z * Thick.marginal P S y * ∏ j : S, W j (y j) else 0 := by
    intro y
    rw [sq]
    conv_lhs => enter [1, 1]; rw [marg_eq]
    rw [sum_mul, sum_mul]
    refine sum_congr rfl fun z _ => ?_
    split_ifs
    · rfl
    · simp
  rw [sum_congr rfl fun y _ => e y, sum_comm, mul_sum]
  unfold qf bf
  refine sum_congr rfl fun z _ => ?_
  rw [sum_ite_eq, ite_eq_left (mem_univ _)]
  rw [marg_eq]
  rw [mul_sum, sum_mul, mul_sum]
  refine sum_congr rfl fun z' _ => ?_
  rw [Kr_eq]
  by_cases h : (fun j : S => z j) = fun j : S => z' j
  · rw [ite_eq_left h, ite_eq_left h.symm]; ring
  · rw [ite_eq_right h, ite_eq_right fun h' => h h'.symm]; ring

/-! ### Laws of a part of the system -/

variable [DecidableEq I]

omit [Fintype I] in
/-- the rows `A` with the conflicts among them have a strong law -/
def SL (G : SimpleGraph (I × L)) (r : J → I) (A : Finset I) : Prop :=
  ∃ P : (J → L) → ℝ, (∀ z, 0 ≤ P z) ∧ ∑ z, P z = 1 ∧
    (∀ z, P z ≠ 0 → ∀ i j, cf G (r i) (r j) (z i) (z j) = false) ∧
    ∀ k, Adm (fun j => hosts G A (r j)) k → Ne k → qf (Kr k) P ≤ 1 / 2

variable {T : Type*} [Fintype T] [DecidableEq T]

omit [Fintype I] [DecidableEq I] in
lemma SL.move {G : SimpleGraph (I × L)} {r : J → I} {r' : T → I} {A : Finset I}
    (e : En r A) (e' : En r' A) (h : SL G r A) : SL G r' A := by
  choose f hf using fun j => e'.surj (r j) (e.mem j)
  have fi : Function.Injective f := fun i j h => e.inj (by rw [← hf, ← hf, h])
  have fs : Function.Surjective f := fun t => by
    obtain ⟨j, hj⟩ := e.surj (r' t) (e'.mem t)
    exact ⟨j, e'.inj (by rw [hf, hj])⟩
  set g : J ≃ T := Equiv.ofBijective f ⟨fi, fs⟩ with hg
  have hp : ∀ j, r' (g j) = r j := fun j => hf j
  set E : (T → L) ≃ (J → L) := g.symm.arrowCongr (Equiv.refl L) with hE
  have hEz : ∀ z j, E z j = z (g j) := fun z j => rfl
  obtain ⟨P, p1, p2, p3, p4⟩ := h
  refine ⟨fun z => P (E z), fun z => p1 _, by rw [Equiv.sum_comp E P, p2], fun z hz i j => ?_,
    fun k hk ne => ?_⟩
  · have := p3 _ hz (g.symm i) (g.symm j)
    simpa only [hEz, ← hp, g.apply_symm_apply] using this
  · obtain ⟨t, ht⟩ := ne
    have := p4 (fun j => k (g j)) (fun j w e => by have := hk _ w e; beta_reduce at this ⊢; rwa [hp] at this)
      ⟨g.symm t, by simpa using ht⟩
    rw [← qf_equiv E] at this
    refine le_of_eq_of_le ?_ this
    congr 1
    funext z z'
    unfold Kr
    exact (Equiv.prod_comp g fun t => ker (k t) (z t) (z' t)).symm

omit [Fintype I] in
/-- a law without a root is the same as a kernel that does not depend on the root -/
lemma const_rtd {h : J → Finset L} {P : (J → L) → ℝ} (p1 : ∀ z, 0 ≤ P z)
    (H : ∀ k, Adm h k → Ne k → qf (Kr k) P ≤ 1 / 2) : Rtd (fun _ => P) h ∅ := by
  intro k hk ne
  have e : ∀ p : L → ℝ, N (fun _ => P) k p = (∑ a, p a) ^ 2 * qf (Kr k) P := fun p => by
    have : push (fun _ => P) p = fun z => (∑ a, p a) * P z := by
      funext z; unfold push; rw [sum_mul]
    unfold N
    rw [this]
    unfold qf bf
    rw [mul_sum]
    refine sum_congr rfl fun z _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun z' _ => by ring
  have h0 : 0 ≤ qf (Kr k) P := bf_nonneg (fun z z' => prod_nonneg fun j _ => by
    cases h : k j with
    | none => exact zero_le_one
    | some w =>
      simp only [ker]
      split_ifs; exacts [mul_nonneg zero_le_two (hk.nn j w h _), le_rfl]) p1 p1
  have h1 := H k hk ne
  refine ⟨R13.of_le_sq _ (fun a => ?_) fun p _ => ?_, ?_⟩
  · rw [e]; positivity
  · rw [e]; exact mul_le_of_le_one_right (sq_nonneg _) (by linarith)
  · rw [e, sum_one4]; linarith

omit [Fintype I] in
lemma of_const {κ : L → (J → L) → ℝ} {h : J → Finset L} {D : Finset L}
    (H : Weak κ h D) : ∀ k, Adm h k → Ne k → qf (Kr k) (push κ fun _ => 1 / 4) ≤ 1 / 2 := by
  intro k hk ne
  have := (H k hk ne).2
  unfold N at this
  have e : push κ (fun _ => 1 / 4) = fun z => (1 / 4 : ℝ) * push κ one4 z := by
    funext z; unfold push one4; rw [mul_sum]
    exact sum_congr rfl fun a _ => by ring
  rw [e]
  have : qf (Kr k) (fun z => (1 / 4 : ℝ) * push κ one4 z) = 1 / 16 * qf (Kr k) (push κ one4) := by
    unfold qf bf
    rw [mul_sum]
    refine sum_congr rfl fun z _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun z' _ => by ring
  rw [this]; linarith

lemma sum_push4 {κ : L → (J → L) → ℝ} (hκ : IsKer κ) : ∑ z, push κ (fun _ => 1 / 4) z = 1 := by
  rw [sum_push hκ]; norm_num

/-- **Lemma 6.2**: a system that shares the row `v` with a system with a strong law. -/
lemma SL.attach {G : SimpleGraph (I × L)} (S : Sys G) {r₁ : J → I} {r₂ : T → I} {A₁ A₂ : Finset I}
    {v : I} (e₁ : En (Sum.elim r₁ fun _ : Unit => v) A₁) (e₂ : En r₂ A₂) (hd : Disjoint A₁ A₂)
    (hn : ∀ i ∈ A₁, i ≠ v → ∀ j ∈ A₂, ∀ a b, ¬ G.Adj (i, a) (j, b))
    (h₁ : SL G (Sum.elim r₁ fun _ : Unit => v) A₁) (h₂ : RL G r₂ A₂ v) :
    SL G (Sum.elim r₁ (Sum.elim (fun _ : Unit => v) r₂)) (A₁ ∪ A₂) := by
  obtain ⟨P, p1, p2, p3, p4⟩ := h₁
  obtain ⟨κ₂, l1, l2, l3⟩ := h₂
  have hr₁ : ∀ j, r₁ j ≠ v := fun j h => by
    have := e₁.inj (a₁ := .inl j) (a₂ := .inr ()) h
    cases this
  obtain ⟨w1, w2⟩ := hang_hosts S (v := v) hd
  have W : Weak (hang κ₂) (Sum.elim (fun _ => hosts G (A₁ ∪ A₂) v)
      fun j => hosts G (insert v A₂) (r₂ j)) (hosts G A₁ v) :=
    (l3.weak_hang l1 w1).mono (fun _ => subset_rfl) w2
  have k1 : IsKer fun _ : L => P := ⟨fun _ => p1, fun _ => p2⟩
  have R := Rtd.subst k1 l1.hang (const_rtd p1 p4) W
  have ks := k1.subst l1.hang
  refine ⟨push (subst (fun _ => P) (hang κ₂)) fun _ => 1 / 4,
    fun z => push_nn ks.nn (fun _ => by norm_num) z, sum_push4 ks, fun z hz => ?_, ?_⟩
  · obtain ⟨a, -, ha⟩ := exists_ne_zero_of_sum_ne_zero hz
    obtain ⟨q, -, hq⟩ := exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul ha)
    have p2 := p3 _ (left_ne_zero_of_mul hq)
    have h3 := right_ne_zero_of_mul hq
    unfold hang at h3
    rw [ne_eq, ite_eq_right_iff, Classical.not_imp] at h3
    obtain ⟨hzq, h3⟩ := h3
    beta_reduce at hzq
    obtain ⟨q1, q2⟩ := l2 q _ h3
    have n1 : ∀ j t, cf G (r₁ j) (r₂ t) (z (.inl j)) (z (.inr (.inr t))) = false := fun j t =>
      cf_false (hn _ (e₁.mem (.inl j)) (hr₁ j) _ (e₂.mem t)) _ _
    rintro (j | j | t) (j' | j' | t')
    · exact p2 (.inl j) (.inl j')
    · have := p2 (.inl j) (.inr ())
      rw [← hzq] at this
      exact this
    · exact n1 j t'
    · have := p2 (.inr ()) (.inl j')
      rw [← hzq] at this
      exact this
    · exact cf_false (S.rows v) _ _
    · have := q1 t'
      rw [← hzq] at this
      exact this
    · rw [cf_symm]; exact n1 j' t
    · have := q1 t
      rw [← hzq] at this
      rw [cf_symm]
      exact this
    · exact q2 t t'
  · refine of_const (h := _) (D := ∅) fun k hk ne => ?_
    have := (R.mono (h' := fun j => hosts G (A₁ ∪ A₂) (Sum.elim r₁ (Sum.elim (fun _ => v) r₂) j))
      ?_ subset_rfl) k hk ne
    · exact ⟨this.1.2, this.2⟩
    · have sub : insert v A₂ ⊆ A₁ ∪ A₂ :=
        insert_subset (mem_union_left _ (e₁.mem (.inr ()))) subset_union_right
      rintro (j | j | t)
      · exact hosts_anti G subset_union_left _
      · exact subset_rfl
      · exact hosts_anti G sub _

omit [Fintype I] [DecidableEq I] in
/-- one row -/
lemma SL.one (G : SimpleGraph (I × L)) (rows : ∀ i a b, ¬ G.Adj (i, a) (i, b)) (v : I) :
    SL G (Sum.elim (Empty.elim : Empty → I) fun _ : Unit => v) {v} := by
  refine ⟨fun _ => 1 / 4, fun _ => by norm_num, ?_, fun z _ => ?_, fun k hk ne => ?_⟩
  · rw [sum_const, card_univ]
    simp
  · rintro (i | i) (j | j)
    exacts [i.elim, i.elim, j.elim, cf_false (rows v) _ _]
  · obtain ⟨j, hj⟩ := ne
    obtain ⟨w, hw⟩ : ∃ w, k (.inr ()) = some w := by
      cases h : k (.inr ()) with
      | none => rcases j with j | j; exacts [j.elim, absurd h hj]
      | some w => exact ⟨w, rfl⟩
    have hW := hk _ w hw
    have s := hW.sum_le
    set E : L ≃ (Empty ⊕ Unit → L) := ⟨fun a _ => a, fun z => z (.inr ()), fun _ => rfl, fun z => by
      funext j; rcases j with j | j; exacts [j.elim, rfl]⟩ with hE
    rw [← qf_equiv E]
    have : ∀ x y : L, Kr k (E x) (E y) = if x = y then 2 * w x else 0 := fun x y => by
      simp [Kr, hE, hw, ker]
    simp only [this]
    unfold qf bf
    simp only [ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
    rw [← sum_mul, ← mul_sum]; linarith

/-! ### Original terms -/

omit [DecidableEq I] in
/-- a system in original terms -/
lemma sys_of {G : SimpleGraph (I × Fin (2 * 2))} (rows : ∀ i a b, ¬ G.Adj (i, a) (i, b))
    (deg : ∀ v, (G.neighborSet v).ncard ≤ 2) : Sys (G : SimpleGraph (I × L)) := by
  classical
  refine ⟨rows, fun i a => (deg (i, a)).trans' (le_of_eq ?_)⟩
  have e : G.neighborSet (i, a) = ((univ.filter fun w : I × L => G.Adj (i, a) w : Finset (I × L)) :
      Set (I × L)) := by ext w; simp
  rw [e, Set.ncard_coe_finset, card_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => ?_
  unfold dout cf
  rw [card_filter]
  simp

lemma hosts_univ (G : SimpleGraph (I × Fin (2 * 2))) (i : I) : Hosts G i = hosts G univ i := by
  ext a
  rw [mem_hosts]
  unfold Hosts dg
  simp only [mem_filter, mem_univ, true_and]
  rw [sum_eq_zero_iff]
  constructor
  · intro h j _
    rw [dout_eq_zero]
    exact fun b => by simp only [cf, decide_eq_false_iff_not]; exact h (j, b)
  · intro h w hw
    have := h w.1 (mem_univ _)
    rw [dout_eq_zero] at this
    have := this w.2
    simp only [cf, decide_eq_false_iff_not] at this
    exact this hw

/-- the rows `A` with the conflicts among them -/
def sub (G : SimpleGraph (I × Fin (2 * 2))) (A : Finset I) : SimpleGraph (A × Fin (2 * 2)) :=
  G.comap fun v => (v.1.1, v.2)

omit [Fintype I] [DecidableEq I] in
lemma dg_sub (G : SimpleGraph (I × Fin (2 * 2))) (A : Finset I) (B : Finset A) (i : A) (a : L) :
    dg (sub G A : SimpleGraph (A × L)) B i a
      = dg G (B.map (Function.Embedding.subtype _)) i.1 a := by
  unfold dg; rw [sum_map]; rfl

omit [Fintype I] [DecidableEq I] in
lemma hosts_sub (G : SimpleGraph (I × Fin (2 * 2))) (A : Finset I) (B : Finset A) (i : A) :
    hosts (sub G A : SimpleGraph (A × L)) B i = hosts G (B.map (Function.Embedding.subtype _)) i.1 := by
  ext a; rw [mem_hosts, mem_hosts, dg_sub]

omit [Fintype I] [DecidableEq I] in
lemma Dt_sub (G : SimpleGraph (I × Fin (2 * 2))) (A : Finset I) (B : Finset A) (i : A) :
    Dt (sub G A : SimpleGraph (A × L)) B i = Dt G (B.map (Function.Embedding.subtype _)) i.1 := by
  ext a; rw [mem_Dt, mem_Dt, dg_sub]

omit [Fintype I] [DecidableEq I] in
lemma SL.of_sub {G : SimpleGraph (I × Fin (2 * 2))} {A : Finset I}
    {inst : DecidableEq A}
    (h : SL (sub G A : SimpleGraph (A × L)) id univ) : SL (G : SimpleGraph (I × L)) (fun j : A => j.1) A := by
  obtain ⟨P, p1, p2, p3, p4⟩ := h
  refine ⟨P, p1, p2, p3, fun k hk ne => p4 k (fun j w e => ?_) ne⟩
  have : univ.map (Function.Embedding.subtype fun i => i ∈ A) = A := by
    ext i; simp
  have h := hk j w e
  simp only [id, hosts_sub, this]
  exact h

omit [Fintype I] in
lemma RL.of_sub {G : SimpleGraph (I × Fin (2 * 2))} {A : Finset I} {B : Finset A} {c : A} {r : J → A}
    (h : RL (sub G A : SimpleGraph (A × L)) r B c) :
    RL (G : SimpleGraph (I × L)) (fun j => (r j).1) (B.map (Function.Embedding.subtype _)) c.1 := by
  obtain ⟨κ, k1, k2, k3⟩ := h
  refine ⟨κ, k1, k2, ?_⟩
  rw [Dt_sub] at k3
  refine k3.mono (fun j => ?_) subset_rfl
  rw [hosts_sub, map_insert]
  exact subset_rfl

omit [DecidableEq I] in
lemma rowsOf_eq (G : SimpleGraph (I × Fin (2 * 2))) :
    RG (G : SimpleGraph (I × L)) univ = Thick.rowsOf G := by
  ext i j
  simp only [RG, Thick.rowsOf, mem_univ, true_and]

omit [Fintype I] [DecidableEq I] in
lemma sub_deg {G : SimpleGraph (I × Fin (2 * 2))} [Finite I] (deg : ∀ v, (G.neighborSet v).ncard ≤ 2)
    (A : Finset I) (v : A × Fin (2 * 2)) : ((sub G A).neighborSet v).ncard ≤ 2 := by
  refine le_trans ?_ (deg (v.1.1, v.2))
  refine Set.ncard_le_ncard_of_injOn (fun w => (w.1.1, w.2)) (fun w hw => hw) (fun w _ w' _ h => ?_)
    (Set.toFinite _)
  exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (congrArg (fun x : I × Fin (2 * 2) => x.2) h)

/-- a rooted law of the system on `B`, rooted at `c` -/
lemma RL.of_cactus (cyc : ∀ n, 1 ≤ n → ∀ H, V n H → RC n H)
    (lin : ∀ K : Lk, (∀ a, dout K a ≤ 2) → (∀ b, din K b ≤ 2) → (∃ a b, K a b = true) → RC 1 (lnk K))
    {G : SimpleGraph (I × Fin (2 * 2))} (rows : ∀ i a b, ¬ G.Adj (i, a) (i, b))
    (deg : ∀ v, (G.neighborSet v).ncard ≤ 2) {B : Finset I} {c : I} (cB : c ∈ B)
    (hc : IsCactus (Thick.rowsOf (sub G B))) :
    RL (G : SimpleGraph (I × L)) (fun j : {i // i ∈ B.erase c} => j.1) (B.erase c) c := by
  have S : Sys (sub G B : SimpleGraph (B × L)) := sys_of (fun i a b => rows i.1 a b) (sub_deg deg B)
  have R := (cactus_rooted cyc lin S _ univ rfl ⟨c, cB⟩ (mem_univ _) (by rw [rowsOf_eq]; exact hc)).of_sub
  have e : (univ.erase (⟨c, cB⟩ : B)).map (Function.Embedding.subtype _) = B.erase c := by
    ext i
    simp only [mem_map, mem_erase, mem_univ, and_true, Function.Embedding.coe_subtype, Subtype.exists,
      exists_and_right, exists_eq_right]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨fun h => h2 (Subtype.ext h), h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2, fun h => h1 (congrArg Subtype.val h)⟩
  rw [e] at R
  refine R.move ⟨fun i j h => Subtype.ext (Subtype.ext h), fun j => ?_, fun i hi => ?_⟩ (en_sub _)
  · exact mem_erase.2 ⟨fun h => (mem_erase.1 j.2).1 (Subtype.ext h), j.1.2⟩
  · rw [mem_erase] at hi
    exact ⟨⟨⟨i, hi.2⟩, mem_erase.2 ⟨fun h => hi.1 (congrArg Subtype.val h), mem_univ _⟩⟩, rfl⟩

/-- attaching rows to the row `c` of a system with a strong law -/
lemma SL.union {G : SimpleGraph (I × L)} (S : Sys G) {B C : Finset I} {c : I} (hU : B ∪ C = univ)
    (hI : B ∩ C = {c}) (hno : ∀ i ∈ C, i ≠ c → ∀ j ∈ B, j ≠ c → ∀ a b, ¬ G.Adj (i, a) (j, b))
    (h₁ : SL G (fun j : C => j.1) C)
    (h₂ : RL G (fun j : {i // i ∈ B.erase c} => j.1) (B.erase c) c) : SL G id univ := by
  have cc : c ∈ B ∩ C := hI ▸ mem_singleton_self c
  rw [mem_inter] at cc
  have E₁ : En (Sum.elim (fun j : {i // i ∈ C.erase c} => j.1) fun _ : Unit => c) C := by
    have := en_sum (en_sub (C.erase c)) (en_one c) (disjoint_singleton_right.2 (notMem_erase c C))
    rwa [union_comm, ← insert_eq, insert_erase cc.2] at this
  have hd : Disjoint C (B.erase c) := by
    rw [disjoint_left]
    intro i h1 h2
    rw [mem_erase] at h2
    exact h2.1 (mem_singleton.1 (hI ▸ mem_inter.2 ⟨h2.2, h1⟩))
  have R := SL.attach S E₁ (en_sub _) hd (fun i hi hic j hj => hno i hi hic j (mem_erase.1 hj).2
    (mem_erase.1 hj).1) (h₁.move (en_sub C) E₁) h₂
  have hU' : C ∪ B.erase c = univ := by
    rw [← hU]; ext i
    simp only [mem_union, mem_erase]
    constructor
    · rintro (h | h); exacts [Or.inr h, Or.inl h.2]
    · rintro (h | h)
      · by_cases hi : i = c
        · exact Or.inl (hi ▸ cc.2)
        · exact Or.inr ⟨hi, h⟩
      · exact Or.inl h
  have E : En (Sum.elim (fun j : {i // i ∈ C.erase c} => j.1)
      (Sum.elim (fun _ : Unit => c) fun j : {i // i ∈ B.erase c} => j.1)) (C ∪ B.erase c) := by
    have := en_sum (en_sub (C.erase c)) (en_sum (en_one c) (en_sub (B.erase c))
      (disjoint_singleton_left.2 (notMem_erase c B))) (by
        rw [disjoint_union_right]
        exact ⟨disjoint_singleton_right.2 (notMem_erase c C), hd.mono_left (erase_subset _ _)⟩)
    rwa [← union_assoc, union_comm (C.erase c), ← insert_eq, insert_erase cc.2] at this
  rw [hU'] at R E
  exact R.move E ⟨Function.injective_id, fun _ => mem_univ _, fun i _ => ⟨i, rfl⟩⟩

end

noncomputable section
open scoped Classical

variable {I : Type*} [Fintype I]

/-- strong laws in original terms -/
lemma strong_iff (G : SimpleGraph (I × Fin (2 * 2))) :
    (∃ P, Strong G P) ↔ SL (G : SimpleGraph (I × L)) id univ := by
  constructor
  · rintro ⟨P, p1, p2, p3, p4⟩
    refine ⟨P, p1, p2, fun z hz i j => by simpa [cf] using p3 z hz i j, fun k hk ne => ?_⟩
    set S : Finset I := {j | (k j).isSome} with hS
    have e : k = fun j => if j ∈ S then some ((k j).getD fun _ => 1) else none := by
      funext j
      cases h : k j <;> simp [hS, h]
    have := p4 S (by
      obtain ⟨j, hj⟩ := ne
      exact ⟨j, by simp [hS, Option.isSome_iff_ne_none, hj]⟩) (fun j => (k j).getD fun _ => 1) fun j hj => by
        obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 (mem_filter.1 hj).2
        rw [hw, hosts_univ]
        exact (hk j w hw).weight
    rw [e, qf_eq]
    exact this
  · rintro ⟨P, p1, p2, p3, p4⟩
    refine ⟨P, p1, p2, fun z hz i j => by simpa [cf] using p3 z hz i j, fun S hS W hW => ?_⟩
    have := p4 (fun j => if j ∈ S then some (W j) else none) (fun j w e => ?_) ?_
    · rw [qf_eq] at this
      exact this
    · beta_reduce at e ⊢
      by_cases hj : j ∈ S
      · rw [ite_eq_left hj, Option.some.injEq] at e
        rw [← e]
        have := (hW j hj).wt
        rwa [hosts_univ] at this
      · rw [ite_eq_right hj] at e; cases e
    · obtain ⟨j, hj⟩ := hS
      exact ⟨j, by beta_reduce; rw [ite_eq_left hj]; simp⟩

end
end Cactus
