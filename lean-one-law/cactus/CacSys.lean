import CacGraph
import CacStep

/-!
# Systems of rows

`G` is the graph of conflicts between the labels `(i,a)` of rows `i`. `RL G r A c` says that the rows
`A` have a law that is rooted at the row `c`, where `c` is not in `A` and only the conflicts among
`A ∪ {c}` are taken into account. The rows in `A` are indexed by a type `J` and `r : J → I`.
-/

namespace Cactus
open Finset
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

open scoped Classical in
/-- conflicts between two rows -/
def cf (G : SimpleGraph (I × L)) (i j : I) : Lk := fun a b => decide (G.Adj (i, a) (j, b))

/-- a system of degree at most two -/
structure Sys (G : SimpleGraph (I × L)) : Prop where
  rows : ∀ i a b, ¬ G.Adj (i, a) (i, b)
  deg : ∀ i a, ∑ j, dout (cf G i j) a ≤ 2

omit [Fintype I] [DecidableEq I] in
lemma cf_symm (G : SimpleGraph (I × L)) (i j : I) (a b : L) : cf G i j a b = cf G j i b a := by
  unfold cf; rw [G.adj_comm]

omit [Fintype I] [DecidableEq I] in
lemma din_cf (G : SimpleGraph (I × L)) (i j : I) (b : L) : din (cf G i j) b = dout (cf G j i) b := by
  unfold din dout; simp only [cf_symm G i j]

/-- conflicts of a label with labels in the rows `B` -/
def dg (G : SimpleGraph (I × L)) (B : Finset I) (i : I) (a : L) : ℕ := ∑ j ∈ B, dout (cf G i j) a

/-- labels without conflicts with the rows `B` -/
def hosts (G : SimpleGraph (I × L)) (B : Finset I) (i : I) : Finset L := {a | dg G B i a = 0}

/-- labels with two conflicts with the rows `B` -/
def Dt (G : SimpleGraph (I × L)) (B : Finset I) (i : I) : Finset L := {a | 2 ≤ dg G B i a}

omit [Fintype I] [DecidableEq I] in
lemma mem_hosts {G : SimpleGraph (I × L)} {B : Finset I} {i : I} {a : L} :
    a ∈ hosts G B i ↔ dg G B i a = 0 := by simp [hosts]

omit [Fintype I] [DecidableEq I] in
lemma mem_Dt {G : SimpleGraph (I × L)} {B : Finset I} {i : I} {a : L} :
    a ∈ Dt G B i ↔ 2 ≤ dg G B i a := by simp [Dt]

omit [Fintype I] [DecidableEq I] in
lemma dg_mono (G : SimpleGraph (I × L)) {B B' : Finset I} (h : B ⊆ B') (i : I) (a : L) :
    dg G B i a ≤ dg G B' i a := sum_le_sum_of_subset h

lemma Sys.le {G : SimpleGraph (I × L)} (S : Sys G) (B : Finset I) (i : I) (a : L) : dg G B i a ≤ 2 :=
  (dg_mono G (subset_univ B) i a).trans (S.deg i a)

omit [Fintype I] in
lemma dg_union (G : SimpleGraph (I × L)) {B B' : Finset I} (h : Disjoint B B') (i : I) (a : L) :
    dg G (B ∪ B') i a = dg G B i a + dg G B' i a := sum_union h

omit [Fintype I] [DecidableEq I] in
lemma hosts_anti (G : SimpleGraph (I × L)) {B B' : Finset I} (h : B ⊆ B') (i : I) :
    hosts G B' i ⊆ hosts G B i := fun a ha => by
  rw [mem_hosts] at ha ⊢
  have := dg_mono G h i a
  omega

/-- an enumeration of the rows `A` -/
structure En {J : Type*} (r : J → I) (A : Finset I) : Prop where
  inj : Function.Injective r
  mem : ∀ j, r j ∈ A
  surj : ∀ i ∈ A, ∃ j, r j = i

/-- a law of the rows `A` that is rooted at `c` -/
def RL {J : Type*} [Fintype J] [DecidableEq J] (G : SimpleGraph (I × L)) (r : J → I) (A : Finset I)
    (c : I) : Prop :=
  ∃ κ : L → (J → L) → ℝ, IsKer κ ∧ (∀ a z, κ a z ≠ 0 → (∀ j, cf G c (r j) a (z j) = false) ∧
    ∀ i j, cf G (r i) (r j) (z i) (z j) = false) ∧
    Rtd κ (fun j => hosts G (insert c A) (r j)) (Dt G A c)

variable {J T : Type*} [Fintype J] [Fintype T] [DecidableEq J] [DecidableEq T]

omit [Fintype I] in
lemma RL.move {G : SimpleGraph (I × L)} {r : J → I} {r' : T → I} {A : Finset I} {c : I}
    (e : En r A) (e' : En r' A) (h : RL G r A c) : RL G r' A c := by
  choose f hf using fun j => e'.surj (r j) (e.mem j)
  have fi : Function.Injective f := fun i j h => e.inj (by rw [← hf, ← hf, h])
  have fs : Function.Surjective f := fun t => by
    obtain ⟨j, hj⟩ := e.surj (r' t) (e'.mem t)
    exact ⟨j, e'.inj (by rw [hf, hj])⟩
  set g : J ≃ T := Equiv.ofBijective f ⟨fi, fs⟩ with hg
  have hp : ∀ t, r (g.symm t) = r' t := fun t => by
    rw [← hf]; congr 1; exact g.apply_symm_apply t
  obtain ⟨κ, k1, k2, k3⟩ := h
  refine ⟨_, k1.equiv g, fun a z hz => ?_, ?_⟩
  · obtain ⟨l1, l2⟩ := k2 a _ hz
    refine ⟨fun t => ?_, fun t t' => ?_⟩
    · have := l1 (g.symm t)
      beta_reduce at this
      rwa [g.apply_symm_apply, hp] at this
    · have := l2 (g.symm t) (g.symm t')
      beta_reduce at this
      rwa [g.apply_symm_apply, g.apply_symm_apply, hp, hp] at this
  · have := Rtd.equiv g k3
    simp only [hp] at this
    exact this

omit [Fintype I] [DecidableEq I] in
lemma cf_false {G : SimpleGraph (I × L)} {i j : I} (h : ∀ a b, ¬ G.Adj (i, a) (j, b)) (a b : L) :
    cf G i j a b = false := by unfold cf; simp [h a b]

/-- two laws with the same root -/
lemma RL.same {G : SimpleGraph (I × L)} (S : Sys G) {r₁ : J → I} {r₂ : T → I} {A₁ A₂ : Finset I}
    {c : I} (e₁ : En r₁ A₁) (e₂ : En r₂ A₂) (hd : Disjoint A₁ A₂)
    (hn : ∀ i ∈ A₁, ∀ j ∈ A₂, ∀ a b, ¬ G.Adj (i, a) (j, b)) (h₁ : RL G r₁ A₁ c) (h₂ : RL G r₂ A₂ c) :
    RL G (Sum.elim r₁ r₂) (A₁ ∪ A₂) c := by
  obtain ⟨κ₁, k1, k2, k3⟩ := h₁
  obtain ⟨κ₂, l1, l2, l3⟩ := h₂
  have dj : Disjoint (Dt G A₁ c) (Dt G A₂ c) := by
    rw [disjoint_left]
    intro a h1 h2
    rw [mem_Dt] at h1 h2
    have := S.le (A₁ ∪ A₂) c a
    rw [dg_union G hd] at this
    omega
  refine ⟨prodK κ₁ κ₂, k1.prod l1, fun a z hz => ?_, (Rtd.glue k1 l1 k3 l3 dj).mono ?_ ?_⟩
  · obtain ⟨p1, p2⟩ := k2 a _ (left_ne_zero_of_mul hz)
    obtain ⟨q1, q2⟩ := l2 a _ (right_ne_zero_of_mul hz)
    refine ⟨?_, ?_⟩
    · rintro (j | t)
      exacts [p1 j, q1 t]
    · rintro (j | t) (j' | t')
      · exact p2 j j'
      · exact cf_false (hn _ (e₁.mem j) _ (e₂.mem t')) _ _
      · rw [cf_symm]; exact cf_false (hn _ (e₁.mem j') _ (e₂.mem t)) _ _
      · exact q2 t t'
  · rintro (j | t)
    · exact hosts_anti G (insert_subset_insert _ subset_union_left) _
    · exact hosts_anti G (insert_subset_insert _ subset_union_right) _
  · intro a ha
    rw [mem_union, mem_Dt, mem_Dt] at ha
    rw [mem_Dt]
    rcases ha with ha | ha
    · exact ha.trans (dg_mono G subset_union_left c a)
    · exact ha.trans (dg_mono G subset_union_right c a)

lemma Weak.mono {κ : L → (T → L) → ℝ} {h h' : T → Finset L} {D D' : Finset L} (H : Weak κ h D)
    (hh : ∀ j, h' j ⊆ h j) (hD : D ⊆ D') : Weak κ h' D' := fun k hk ne =>
  have := H k (fun j w e => (hk j w e).mono (hh j)) ne
  ⟨this.1.mono hD, this.2⟩

/-- hosts of the row `v`, when the rows `A₂` hang on it: the labels that are hosts in the rest, or
have two conflicts with `A₂` -/
lemma hang_hosts {G : SimpleGraph (I × L)} (S : Sys G) {B A₂ : Finset I} {v : I}
    (hd : Disjoint B A₂) : Disjoint (hosts G (B ∪ A₂) v) (Dt G A₂ v) ∧
      hosts G (B ∪ A₂) v ∪ Dt G A₂ v ⊆ hosts G B v := by
  constructor
  · rw [disjoint_left]
    intro a h1 h2
    rw [mem_hosts, dg_union G hd] at h1
    rw [mem_Dt] at h2
    omega
  · intro a ha
    rw [mem_union, mem_hosts, mem_Dt, dg_union G hd] at ha
    rw [mem_hosts]
    have := S.le (B ∪ A₂) v a
    rw [dg_union G hd] at this
    omega

/-- the rows `A₂` hang on the row `v` of a system with another root -/
lemma RL.other {G : SimpleGraph (I × L)} (S : Sys G) {r₁ : J → I} {r₂ : T → I} {A₁ A₂ : Finset I}
    {c v : I} (e₁ : En (Sum.elim r₁ fun _ : Unit => v) A₁) (e₂ : En r₂ A₂) (hd : Disjoint A₁ A₂)
    (hc : c ∉ A₂) (hv : v ≠ c)
    (hn : ∀ i ∈ insert c A₁, i ≠ v → ∀ j ∈ A₂, ∀ a b, ¬ G.Adj (i, a) (j, b))
    (h₁ : RL G (Sum.elim r₁ fun _ : Unit => v) A₁ c) (h₂ : RL G r₂ A₂ v) :
    RL G (Sum.elim r₁ (Sum.elim (fun _ : Unit => v) r₂)) (A₁ ∪ A₂) c := by
  obtain ⟨κ₁, k1, k2, k3⟩ := h₁
  obtain ⟨κ₂, l1, l2, l3⟩ := h₂
  have hd' : Disjoint (insert c A₁) A₂ := by
    rw [disjoint_insert_left]; exact ⟨hc, hd⟩
  have hr₁ : ∀ j, r₁ j ≠ v := fun j h => by
    have := e₁.inj (a₁ := .inl j) (a₂ := .inr ()) h
    cases this
  obtain ⟨w1, w2⟩ := hang_hosts S (v := v) hd'
  have W : Weak (hang κ₂) (Sum.elim (fun _ => hosts G (insert c A₁ ∪ A₂) v)
      fun j => hosts G (insert v A₂) (r₂ j)) (hosts G (insert c A₁) v) :=
    (l3.weak_hang l1 w1).mono (fun _ => subset_rfl) w2
  refine ⟨subst κ₁ (hang κ₂), k1.subst l1.hang, fun a z hz => ?_, (Rtd.subst k1 l1.hang k3 W).mono ?_ ?_⟩
  · obtain ⟨q, -, hq⟩ := exists_ne_zero_of_sum_ne_zero hz
    obtain ⟨p1, p2⟩ := k2 a _ (left_ne_zero_of_mul hq)
    have h3 := right_ne_zero_of_mul hq
    unfold hang at h3
    rw [ne_eq, ite_eq_right_iff, Classical.not_imp] at h3
    obtain ⟨hzq, h3⟩ := h3
    beta_reduce at hzq
    obtain ⟨q1, q2⟩ := l2 q _ h3
    have mem₁ : ∀ j, r₁ j ∈ A₁ := fun j => e₁.mem (.inl j)
    have n1 : ∀ j t, cf G (r₁ j) (r₂ t) (z (.inl j)) (z (.inr (.inr t))) = false := fun j t =>
      cf_false (hn _ (mem_insert_of_mem (mem₁ j)) (hr₁ j) _ (e₂.mem t)) _ _
    refine ⟨?_, ?_⟩
    · rintro (j | j | t)
      · exact p1 (.inl j)
      · have := p1 (.inr ())
        rw [← hzq] at this
        exact this
      · exact cf_false (hn _ (mem_insert_self _ _) hv.symm _ (e₂.mem t)) _ _
    · rintro (j | j | t) (j' | j' | t')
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
  · have sub : insert v A₂ ⊆ insert c (A₁ ∪ A₂) :=
      insert_subset (mem_insert_of_mem (mem_union_left _ (e₁.mem (.inr ()))))
        (subset_union_right.trans (subset_insert _ _))
    rintro (j | j | t)
    · exact hosts_anti G (insert_subset_insert _ subset_union_left) _
    · change hosts G (insert c (A₁ ∪ A₂)) v ⊆ hosts G (insert c A₁ ∪ A₂) v
      rw [insert_union]
    · exact hosts_anti G sub _
  · intro a ha
    rw [mem_Dt] at ha ⊢
    exact ha.trans (dg_mono G subset_union_left c a)

/-- no rows besides the root -/
lemma RL.nil (G : SimpleGraph (I × L)) (r : Empty → I) (c : I) : RL G r ∅ c := by
  refine ⟨fun _ _ => 1, ⟨fun _ _ => zero_le_one, fun _ => by simp⟩,
    fun _ _ _ => ⟨fun j => j.elim, fun j => j.elim⟩, fun k _ ne => ?_⟩
  obtain ⟨j, _⟩ := ne
  exact j.elim

/-- one row without conflicts with the root -/
lemma RC.empty : RC 1 (lnk fun _ _ => false) := by
  have h0 : ∀ i a b, lnk (fun _ _ => false) i a b = false := fun i a b => by unfold lnk; split_ifs <;> rfl
  have ker1 : IsKer fun (_ : L) (_ : Fin 1 → L) => (1 / 4 : ℝ) :=
    ⟨fun _ _ => by norm_num, fun _ => by simp⟩
  refine ⟨fun _ _ => 1 / 4, ker1, fun a z _ => ⟨fun _ _ => h0 _ _ _, fun _ _ _ => h0 _ _ _,
    fun _ _ => h0 _ _ _⟩, fun k hk ne => ?_⟩
  obtain ⟨j, hj⟩ := ne
  obtain rfl : j = 0 := Subsingleton.elim _ _
  obtain ⟨w, hw⟩ : ∃ w, k 0 = some w := by
    cases h : k 0 with
    | none => exact absurd h hj
    | some w => exact ⟨w, rfl⟩
  have hW := hk 0 w hw
  have e : ∀ p : L → ℝ, N (fun (_ : L) (_ : Fin 1 → L) => (1 / 4 : ℝ)) k p
      = (∑ a, p a) ^ 2 * ((∑ a, w a) / 8) := by
    intro p
    unfold N
    have e1 : push (fun (_ : L) (_ : Fin 1 → L) => (1 / 4 : ℝ)) p = fun _ => (∑ a, p a) * (1 / 4) := by
      funext z; unfold push; rw [sum_mul]
    rw [e1, ← qf_equiv (Equiv.funUnique (Fin 1) L).symm]
    unfold qf bf
    have : ∀ x y : L, Kr k ((Equiv.funUnique (Fin 1) L).symm x) ((Equiv.funUnique (Fin 1) L).symm y)
        = if x = y then 2 * w x else 0 := fun x y => by
      simp [Kr, hw, ker]
    simp only [this, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
    rw [← sum_mul, ← mul_sum]; ring
  have s := hW.sum_le
  have s0 : 0 ≤ ∑ a, w a := sum_nonneg fun a _ => hW.nonneg a
  refine ⟨R13.of_le_sq _ (fun a => ?_) fun p _ => ?_, ?_⟩
  · rw [e]; positivity
  · rw [e]
    exact mul_le_of_le_one_right (sq_nonneg _) (by linarith)
  · rw [e, sum_one4]; linarith

/-- a cycle of rows, or two rows -/
lemma RL.of_RC {G : SimpleGraph (I × L)} {n : ℕ} (hn : 1 ≤ n) {H : ℕ → Lk} {r : Fin n → I}
    {A : Finset I} {c : I} (e : En r A) (hc : c ∉ A) (h : RC n H)
    (h0 : ∀ j : Fin n, (j : ℕ) = 0 → ∀ a b, cf G c (r j) a b = true → H 0 a b = true)
    (h1 : ∀ j : Fin n, (j : ℕ) + 1 = n → ∀ a b, cf G (r j) c a b = true → H n a b = true ∨
      (n = 1 ∧ H 0 b a = true))
    (h2 : ∀ i j : Fin n, (j : ℕ) = i + 1 → ∀ a b, cf G (r i) (r j) a b = true → H (i + 1) a b = true)
    (hrows : ∀ i a b, ¬ G.Adj (i, a) (i, b))
    (no0 : ∀ j : Fin n, (j : ℕ) ≠ 0 → (j : ℕ) + 1 ≠ n → ∀ a b, cf G c (r j) a b = false)
    (no : ∀ i j : Fin n, (i : ℕ) + 1 < j → ∀ a b, cf G (r i) (r j) a b = false)
    (hh : ∀ j, hosts G (insert c A) (r j) ⊆ hst H (ps n j)) (hD : Dr n H ⊆ Dt G A c) :
    RL G r A c := by
  obtain ⟨κ, k1, k2, k3⟩ := h
  refine ⟨κ, k1, fun a z hz => ?_, k3.mono hh hD⟩
  have l := k2 a z hz
  have F : ∀ {x y : Bool}, (x = true → y = true) → y = false → x = false := by decide
  have step : ∀ i j : Fin n, (i : ℕ) < j → cf G (r i) (r j) (z i) (z j) = false := fun i j hij => by
    rcases Nat.lt_or_ge ((i : ℕ) + 1) j with h | h
    · exact no i j h _ _
    · have h' : (j : ℕ) = i + 1 := by omega
      exact F (h2 i j h' _ _) (l.step i j (by unfold ps; omega))
  refine ⟨fun j => ?_, fun i j => ?_⟩
  · by_cases j0 : (j : ℕ) = 0
    · exact F (h0 j j0 _ _) (l.first j (by unfold ps; omega))
    · by_cases j1 : (j : ℕ) + 1 = n
      · rw [cf_symm]
        cases hx : cf G (r j) c (z j) a with
        | false => rfl
        | true =>
          rcases h1 j j1 _ _ hx with h | ⟨h, _⟩
          · rw [l.last j (by unfold ps; omega)] at h; cases h
          · omega
      · exact no0 j j0 j1 _ _
  · rcases lt_trichotomy (i : ℕ) j with h | h | h
    · exact step i j h
    · obtain rfl : i = j := Fin.ext h
      exact cf_false (hrows _) _ _
    · rw [cf_symm]; exact step j i h

end
end Cactus
