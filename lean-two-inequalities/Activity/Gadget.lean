import Activity.Expansion
import CheckFree
import Mathlib.Tactic

/-!
# Finite trees of rows, built by unions and one new row

Every row has three labels. A gadget is a finite full system with an isolated set of marks.
-/

open Finset Function FreeLabel
open scoped Classical
namespace Neutral

/-- Labels: three in every row. -/
abbrev V (R : Type) : Type := Σ _ : R, Fin 3

section Union
variable {R₁ R₂ : Type}

/-- Disjoint union of two conflict graphs. -/
def unionG (G₁ : SimpleGraph (V R₁)) (G₂ : SimpleGraph (V R₂)) : SimpleGraph (V (R₁ ⊕ R₂)) where
  Adj u v := Sum.elim
    (fun r => Sum.elim (fun s => G₁.Adj ⟨r, u.2⟩ ⟨s, v.2⟩) (fun _ => False) v.1)
    (fun r => Sum.elim (fun _ => False) (fun s => G₂.Adj ⟨r, u.2⟩ ⟨s, v.2⟩) v.1) u.1
  symm := ⟨by
    rintro ⟨r | r, a⟩ ⟨s | s, b⟩ h
    · exact G₁.adj_symm h
    · exact h
    · exact h
    · exact G₂.adj_symm h⟩
  loopless := ⟨by
    rintro ⟨r | r, a⟩ h
    · exact G₁.irrefl h
    · exact G₂.irrefl h⟩

def unionM (m₁ : V R₁ → ℝ) (m₂ : V R₂ → ℝ) (u : V (R₁ ⊕ R₂)) : ℝ :=
  Sum.elim (fun r => m₁ ⟨r, u.2⟩) (fun r => m₂ ⟨r, u.2⟩) u.1

def unionS (S₁ : Set (V R₁)) (S₂ : Set (V R₂)) : Set (V (R₁ ⊕ R₂)) :=
  {u | Sum.elim (fun r => (⟨r, u.2⟩ : V R₁) ∈ S₁) (fun r => (⟨r, u.2⟩ : V R₂) ∈ S₂) u.1}

theorem off_union (S₁ : Set (V R₁)) (S₂ : Set (V R₂)) (m₁ : V R₁ → ℝ) (m₂ : V R₂ → ℝ) :
    off (unionS S₁ S₂) (unionM m₁ m₂) = unionM (off S₁ m₁) (off S₂ m₂) := by
  funext u
  rcases u with ⟨r | r, a⟩ <;> simp [off, unionS, unionM] <;> congr

variable [Fintype R₁] [Fintype R₂]

omit [Fintype R₁] [Fintype R₂] in
/-- Reindexing. The finiteness instances are arbitrary, since those of `count` are classical. -/
theorem sum_arrow {i : Fintype ((r : R₁ ⊕ R₂) → Option (Fin 3))}
    {j : Fintype (R₁ → Option (Fin 3))} {k : Fintype (R₂ → Option (Fin 3))}
    (F : ((r : R₁ ⊕ R₂) → Option (Fin 3)) → ℝ) :
    ∑ x, F x = ∑ p : (R₁ → Option (Fin 3)) × (R₂ → Option (Fin 3)),
      F ((Equiv.sumArrowEquivProdArrow R₁ R₂ (Option (Fin 3))).symm p) :=
  Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow R₁ R₂ (Option (Fin 3))) _ _ fun x => by
    rw [Equiv.symm_apply_apply]

theorem count_union (G₁ : SimpleGraph (V R₁)) (G₂ : SimpleGraph (V R₂)) (m₁ : V R₁ → ℝ)
    (m₂ : V R₂ → ℝ) (z : ℝ) :
    FreeLabel.count (unionG G₁ G₂) (unionM m₁ m₂) (fun _ => z) univ =
      FreeLabel.count G₁ m₁ (fun _ => z) univ * FreeLabel.count G₂ m₂ (fun _ => z) univ := by
  simp only [FreeLabel.count, total, mul_one]
  rw [sum_mul_sum, ← Fintype.sum_prod_type']
  refine (sum_arrow _).trans (sum_congr rfl fun p _ => ?_)
  obtain ⟨x, y⟩ := p
  have e : Compatible (L := fun _ : R₁ ⊕ R₂ => Fin 3) (unionG G₁ G₂)
      ((Equiv.sumArrowEquivProdArrow R₁ R₂ (Option (Fin 3))).symm (x, y)) ↔
      Compatible (L := fun _ : R₁ => Fin 3) G₁ x ∧ Compatible (L := fun _ : R₂ => Fin 3) G₂ y := by
    constructor
    · intro h
      exact ⟨fun r s hrs a ha b hb => h (.inl r) (.inl s) (by simpa using hrs) a ha b hb,
        fun r s hrs a ha b hb => h (.inr r) (.inr s) (by simpa using hrs) a ha b hb⟩
    · rintro ⟨h1, h2⟩ (r | r) (s | s) hrs a ha b hb
      · exact h1 r s (by simpa using hrs) a ha b hb
      · exact id
      · exact id
      · exact h2 r s (by simpa using hrs) a ha b hb
  have hp : ∏ r, factor (L := fun _ : R₁ ⊕ R₂ => Fin 3) (unionM m₁ m₂) (fun _ => z) univ r
      ((Equiv.sumArrowEquivProdArrow R₁ R₂ (Option (Fin 3))).symm (x, y) r) =
      (∏ r, factor (L := fun _ : R₁ => Fin 3) m₁ (fun _ => z) univ r (x r)) *
        ∏ r, factor (L := fun _ : R₂ => Fin 3) m₂ (fun _ => z) univ r (y r) := by
    rw [Fintype.prod_sum_type]
    congr 1
    · refine prod_congr rfl fun r _ => ?_
      change factor (L := fun _ : R₁ ⊕ R₂ => Fin 3) (unionM m₁ m₂) (fun _ => z) univ (.inl r) (x r) = _
      cases x r <;> simp [factor, unionM]
    · refine prod_congr rfl fun r _ => ?_
      change factor (L := fun _ : R₁ ⊕ R₂ => Fin 3) (unionM m₁ m₂) (fun _ => z) univ (.inr r) (y r) = _
      cases y r <;> simp [factor, unionM]
  rw [hp]
  by_cases h1 : Compatible (L := fun _ : R₁ => Fin 3) G₁ x <;>
    by_cases h2 : Compatible (L := fun _ : R₂ => Fin 3) G₂ y <;> simp [e, h1, h2]

end Union

section Cone
variable {R : Type}

/-- One new row `none`; its label `a` is in conflict with the old labels in `N a`. -/
def coneG (G : SimpleGraph (V R)) (N : Fin 3 → Set (V R)) : SimpleGraph (V (Option R)) where
  Adj u v := Option.elim u.1
    (Option.elim v.1 False fun s => (⟨s, v.2⟩ : V R) ∈ N u.2)
    (fun r => Option.elim v.1 ((⟨r, u.2⟩ : V R) ∈ N v.2) fun s => G.Adj ⟨r, u.2⟩ ⟨s, v.2⟩)
  symm := ⟨by
    rintro ⟨_ | r, a⟩ ⟨_ | s, b⟩ h
    · exact h
    · exact h
    · exact h
    · exact G.adj_symm h⟩
  loopless := ⟨by
    rintro ⟨_ | r, a⟩ h
    · exact h
    · exact G.irrefl h⟩

def coneM (w : Fin 3 → ℝ) (m : V R → ℝ) (u : V (Option R)) : ℝ :=
  Option.elim u.1 (w u.2) fun r => m ⟨r, u.2⟩

variable [Fintype R]

omit [Fintype R] in
theorem sum_option_arrow {i : Fintype ((r : Option R) → Option (Fin 3))}
    {j : Fintype (R → Option (Fin 3))} (F : ((r : Option R) → Option (Fin 3)) → ℝ) :
    ∑ x, F x = ∑ p : Option (Fin 3) × (R → Option (Fin 3)),
      F ((Equiv.piOptionEquivProd (β := fun _ : Option R => Option (Fin 3))).symm p) :=
  Fintype.sum_equiv (Equiv.piOptionEquivProd (β := fun _ : Option R => Option (Fin 3))) _ _
    fun x => by rw [Equiv.symm_apply_apply]

/-- Both counts needed below: `B` contains all the old rows, and possibly the new one. -/
theorem count_cone (G : SimpleGraph (V R)) (N : Fin 3 → Set (V R)) (w : Fin 3 → ℝ) (m : V R → ℝ)
    (z : ℝ) (B : Finset (Option R)) (hB : ∀ r, some r ∈ B) :
    FreeLabel.count (coneG G N) (coneM w m) (fun _ => z) B =
      (if none ∈ B then z else 1) * FreeLabel.count G m (fun _ => z) univ +
        ∑ a, (if none ∈ B then w a else 0) * FreeLabel.count G (off (N a) m) (fun _ => z) univ := by
  simp only [FreeLabel.count, total, mul_one]
  refine (sum_option_arrow (j := Pi.instFintype) _).trans ?_
  rw [Fintype.sum_prod_type, Fintype.sum_option]
  have hp (o : Option (Fin 3)) (x : R → Option (Fin 3)) :
      ∏ r, factor (L := fun _ : Option R => Fin 3) (coneM w m) (fun _ => z) B r
        ((Equiv.piOptionEquivProd (β := fun _ : Option R => Option (Fin 3))).symm (o, x) r) =
      factor (L := fun _ : Option R => Fin 3) (coneM w m) (fun _ => z) B none o *
        ∏ r, factor (L := fun _ : R => Fin 3) m (fun _ => z) univ r (x r) := by
    rw [Fintype.prod_option]
    congr 1
    refine prod_congr rfl fun r _ => ?_
    change factor (L := fun _ : Option R => Fin 3) (coneM w m) (fun _ => z) B (some r) (x r) = _
    cases x r <;> simp [factor, coneM, hB]
  congr 1
  · rw [mul_sum]
    refine sum_congr rfl fun x _ => ?_
    have e : Compatible (L := fun _ : Option R => Fin 3) (coneG G N)
        ((Equiv.piOptionEquivProd (β := fun _ : Option R => Option (Fin 3))).symm (none, x)) ↔
        Compatible (L := fun _ : R => Fin 3) G x := by
      constructor
      · intro h r s hrs a ha b hb
        exact h (some r) (some s) (by simpa using hrs) a ha b hb
      · rintro h (_ | r) (_ | s) hrs a ha b hb
        · exact id
        · cases ha
        · cases hb
        · exact h r s (by simpa using hrs) a ha b hb
    rw [hp]
    by_cases h : Compatible (L := fun _ : R => Fin 3) G x <;> simp [e, h, factor]
  · refine sum_congr rfl fun a _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun x _ => ?_
    have e : Compatible (L := fun _ : Option R => Fin 3) (coneG G N)
        ((Equiv.piOptionEquivProd (β := fun _ : Option R => Option (Fin 3))).symm (some a, x)) ↔
        Compatible (L := fun _ : R => Fin 3) G x ∧
          ∀ r, ∀ b ∈ x r, (⟨r, b⟩ : V R) ∉ N a := by
      constructor
      · intro h
        exact ⟨fun r s hrs a ha b hb => h (some r) (some s) (by simpa using hrs) a ha b hb,
          fun r b hb => h none (some r) (by simp) a rfl b hb⟩
      · rintro ⟨h, h'⟩ (_ | r) (_ | s) hrs c hc b hb
        · exact id
        · cases hc; exact h' s b hb
        · cases hb; exact h' r c hc
        · exact h r s (by simpa using hrs) c hc b hb
    rw [hp, prod_off]
    by_cases h : Compatible (L := fun _ : R => Fin 3) G x
    · by_cases h' : ∀ r, ∀ b ∈ x r, (⟨r, b⟩ : V R) ∉ N a
      · rw [ite_eq_left (e.mpr ⟨h, h'⟩), ite_eq_left h, ite_eq_left h']
        by_cases hn : none ∈ B <;> simp [factor, coneM, hn]
      · rw [ite_eq_right (fun k => h' (e.mp k).2), ite_eq_left h, ite_eq_right h', mul_zero]
    · rw [ite_eq_right (fun k => h (e.mp k).1), ite_eq_right h, mul_zero]

end Cone

/-! ### Gadgets -/

theorem isSystem_of_load {R : Type} [Fintype R] {G : SimpleGraph (V R)} {m : V R → ℝ}
    (h0 : ∀ v, 0 ≤ m v) (h1 : ∀ r, ∑ a, m ⟨r, a⟩ = 2)
    (h2 : ∀ v, ∑ u, conflict G v u * m u ≤ 1) : IsSystem G m where
  nonneg := h0
  rows := h1
  conflicts v := by
    simpa only [conflict, ite_mul, one_mul, zero_mul, sum_filter] using h2 v

/-- A finite full system with isolated marks of mass at most `μ`, whose reciprocal avoidance
probability at vacancy weight `z` is `X`. Every label meets at most `q` rows, and the marks lie in at
most `c` rows. -/
def Gad (q c : ℕ) (z μ X : ℝ) : Prop :=
  ∃ (R : Type) (_ : Fintype R) (G : SimpleGraph (V R)) (m : V R → ℝ) (S : Set (V R)),
    IsSystem G m ∧ (∀ v ∈ S, ∀ u, ¬ G.Adj v u) ∧ ∑ r, mark S m r ≤ μ ∧
      Capped q G m ∧ InRows c S m ∧
      FreeLabel.count G m (fun _ => z) univ = X * FreeLabel.count G (off S m) (fun _ => z) univ

theorem Gad.mono {q c c' : ℕ} {z μ ν X : ℝ} (h : Gad q c z μ X) (hμ : μ ≤ ν) (hc : c ≤ c') :
    Gad q c' z ν X := by
  obtain ⟨R, i, G, m, S, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨R, i, G, m, S, h1, h2, h3.trans hμ, h4, h5.trans hc, h6⟩

theorem gad_empty (q : ℕ) (z : ℝ) : Gad q 0 z 0 1 := by
  refine ⟨Empty, inferInstance, ⊥, fun _ => 0, ∅, ?_, by simp, by simp, fun v => v.1.elim,
    by simp [InRows], ?_⟩
  · exact isSystem_of_load (fun _ => le_rfl) (fun r => r.elim) fun v => v.1.elim
  · rw [off_empty, one_mul]

theorem isSystem_union {R₁ R₂ : Type} [Fintype R₁] [Fintype R₂] {G₁ : SimpleGraph (V R₁)}
    {G₂ : SimpleGraph (V R₂)} {m₁ : V R₁ → ℝ} {m₂ : V R₂ → ℝ} (h₁ : IsSystem G₁ m₁)
    (h₂ : IsSystem G₂ m₂) : IsSystem (unionG G₁ G₂) (unionM m₁ m₂) := by
  refine isSystem_of_load ?_ ?_ ?_
  · rintro ⟨r | r, a⟩
    exacts [h₁.nonneg _, h₂.nonneg _]
  · rintro (r | r)
    exacts [h₁.rows r, h₂.rows r]
  · rintro ⟨r | r, a⟩
    · refine le_trans (le_of_eq ?_) (CheckFree.load h₁ ⟨r, a⟩)
      rw [Fintype.sum_sigma, Fintype.sum_sigma, Fintype.sum_sum_type]
      simp [conflict, unionG, unionM]
    · refine le_trans (le_of_eq ?_) (CheckFree.load h₂ ⟨r, a⟩)
      rw [Fintype.sum_sigma, Fintype.sum_sigma, Fintype.sum_sum_type]
      simp [conflict, unionG, unionM]

theorem inRows_union {R₁ R₂ : Type} [Fintype R₁] [Fintype R₂] {S₁ : Set (V R₁)} {S₂ : Set (V R₂)}
    {m₁ : V R₁ → ℝ} {m₂ : V R₂ → ℝ} {c d : ℕ} (h₁ : InRows c S₁ m₁) (h₂ : InRows d S₂ m₂) :
    InRows (c+d) (unionS S₁ S₂) (unionM m₁ m₂) := by
  have e1 (r : R₁) : mark (unionS S₁ S₂) (unionM m₁ m₂) (.inl r) = mark S₁ m₁ r := by
    simp only [mark, unionS, unionM, Set.mem_ofPred_eq, Sum.elim_inl]; congr
  have e2 (r : R₂) : mark (unionS S₁ S₂) (unionM m₁ m₂) (.inr r) = mark S₂ m₂ r := by
    simp only [mark, unionS, unionM, Set.mem_ofPred_eq, Sum.elim_inr]; congr
  unfold InRows at *
  rw [card_filter] at *
  rw [Fintype.sum_sum_type]
  simp only [e1, e2]
  exact add_le_add h₁ h₂

theorem inRows_empty {R : Type} [Fintype R] (m : V R → ℝ) (c : ℕ) : InRows c ∅ m := by
  simp [InRows, mark]

theorem capped_union {R₁ R₂ : Type} [Fintype R₁] [Fintype R₂] {G₁ : SimpleGraph (V R₁)}
    {G₂ : SimpleGraph (V R₂)} {m₁ : V R₁ → ℝ} {m₂ : V R₂ → ℝ} {q : ℕ} (h₁ : Capped q G₁ m₁)
    (h₂ : Capped q G₂ m₂) : Capped q (unionG G₁ G₂) (unionM m₁ m₂) := by
  rintro ⟨r | r, a⟩
  · have e : nbr (unionG G₁ G₂) ⟨.inl r, a⟩ = unionS (nbr G₁ ⟨r, a⟩) ∅ := by
      ext ⟨s | s, b⟩ <;> simp [nbr, unionG, unionS]
    rw [e]
    exact inRows_union (h₁ _) (inRows_empty m₂ 0)
  · have e : nbr (unionG G₁ G₂) ⟨.inr r, a⟩ = unionS ∅ (nbr G₂ ⟨r, a⟩) := by
      ext ⟨s | s, b⟩ <;> simp [nbr, unionG, unionS]
    rw [e]
    simpa using inRows_union (inRows_empty m₁ 0) (h₂ ⟨r, a⟩)

theorem Gad.union {q c d : ℕ} {z μ ν X Y : ℝ} (h : Gad q c z μ X) (h' : Gad q d z ν Y) :
    Gad q (c+d) z (μ+ν) (X*Y) := by
  obtain ⟨R₁, _, G₁, m₁, S₁, s1, i1, k1, p1, n1, c1⟩ := h
  obtain ⟨R₂, _, G₂, m₂, S₂, s2, i2, k2, p2, n2, c2⟩ := h'
  refine ⟨R₁ ⊕ R₂, inferInstance, unionG G₁ G₂, unionM m₁ m₂, unionS S₁ S₂,
    isSystem_union s1 s2, ?_, ?_, capped_union p1 p2, inRows_union n1 n2, ?_⟩
  · rintro ⟨r | r, a⟩ hv ⟨s | s, b⟩
    · exact i1 _ hv _
    · exact id
    · exact id
    · exact i2 _ hv _
  · rw [Fintype.sum_sum_type]
    refine le_trans (le_of_eq ?_) (add_le_add k1 k2)
    simp only [mark, unionS, unionM, Set.mem_ofPred_eq, Sum.elim_inl, Sum.elim_inr]
    congr
  · rw [off_union, count_union, count_union, c1, c2]
    ring

theorem Gad.pow {q c : ℕ} {z μ X : ℝ} (h : Gad q c z μ X) (n : ℕ) :
    Gad q (n*c) z (n*μ) (X^n) := by
  induction n with
  | zero => simpa using gad_empty q z
  | succ n ih =>
    have := ih.union h
    rw [pow_succ, add_mul, one_mul]
    convert this using 1
    push_cast; ring

/-- The links of the new row: the first label is free, the others meet one copy each. -/
def links {R : Type} (S : Set (V R)) : Fin 3 → Set (V (R ⊕ R)) :=
  ![∅, unionS S ∅, unionS ∅ S]

/-- The full system with a new row of masses `μ, 1, 1-μ` over two copies of a gadget. -/
theorem isSystem_cone {R : Type} [Fintype R] {G : SimpleGraph (V R)} {m : V R → ℝ} {S : Set (V R)}
    (h : IsSystem G m) (hS : ∀ v ∈ S, ∀ u, ¬ G.Adj v u) (hm : ∑ r, mark S m r ≤ 1)
    {μ : ℝ} (h0 : 0 ≤ μ) (h1 : μ ≤ 1) :
    IsSystem (coneG (unionG G G) (links S)) (coneM ![μ, 1, 1-μ] (unionM m m)) := by
  have hU := isSystem_union h h
  have hm' : ∑ r, ∑ a, (if (⟨r, a⟩ : V R) ∈ S then m ⟨r, a⟩ else 0) ≤ 1 := hm
  refine isSystem_of_load ?_ ?_ ?_
  · rintro ⟨_ | r, a⟩
    · fin_cases a <;> simp [coneM, h0, h1]
    · exact hU.nonneg _
  · rintro (_ | r)
    · simp only [coneM, Option.elim_none, Fin.sum_univ_three, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      ring
    · exact hU.rows r
  · rintro ⟨_ | r, a⟩
    · rw [Fintype.sum_sigma, Fintype.sum_option, Fintype.sum_sum_type]
      fin_cases a
      · simp [conflict, coneG, coneM, links]
      · simpa [conflict, coneG, coneM, links, unionS, unionM] using hm'
      · simpa [conflict, coneG, coneM, links, unionS, unionM] using hm'
    · have hl := CheckFree.load hU ⟨r, a⟩
      rw [Fintype.sum_sigma] at hl ⊢
      rw [Fintype.sum_option]
      have e : ∑ s, ∑ b, conflict (coneG (unionG G G) (links S)) ⟨some r, a⟩ ⟨some s, b⟩ *
          coneM ![μ, 1, 1-μ] (unionM m m) ⟨some s, b⟩ =
          ∑ s, ∑ b, conflict (unionG G G) ⟨r, a⟩ ⟨s, b⟩ * unionM m m ⟨s, b⟩ := by
        simp [conflict, coneG, coneM]
      rw [e]
      by_cases hr : ∃ s, (⟨s, a⟩ : V R) ∈ S ∧ (r = .inl s ∨ r = .inr s)
      · obtain ⟨s, hs, hr⟩ := hr
        have z : ∑ s, ∑ b, conflict (unionG G G) ⟨r, a⟩ ⟨s, b⟩ * unionM m m ⟨s, b⟩ = 0 := by
          refine sum_eq_zero fun s' _ => sum_eq_zero fun b _ => ?_
          rw [conflict, ite_eq_right, zero_mul]
          rintro ⟨-, hadj⟩
          rcases hr with rfl | rfl <;> rcases s' with s' | s'
          · exact hS _ hs _ hadj
          · exact hadj
          · exact hadj
          · exact hS _ hs _ hadj
        rw [z]
        rcases hr with rfl | rfl <;>
          simp [Fin.sum_univ_three, conflict, coneG, coneM, links, unionS, hs, h0]
      · push Not at hr
        have : ∑ b, conflict (coneG (unionG G G) (links S)) ⟨some r, a⟩ ⟨none, b⟩ *
            coneM ![μ, 1, 1-μ] (unionM m m) ⟨none, b⟩ = 0 := by
          rcases r with s | s
          · have : (⟨s, a⟩ : V R) ∉ S := fun h => (hr s h).1 rfl
            simp [Fin.sum_univ_three, conflict, coneG, links, unionS, this]
          · have : (⟨s, a⟩ : V R) ∉ S := fun h => (hr s h).2 rfl
            simp [Fin.sum_univ_three, conflict, coneG, links, unionS, this]
        rw [this, zero_add]
        exact hl

theorem capped_cone {R : Type} [Fintype R] {G : SimpleGraph (V R)} {m : V R → ℝ} {S : Set (V R)}
    {q c : ℕ} (hS : ∀ v ∈ S, ∀ u, ¬ G.Adj v u) (hG : Capped q G m) (hc : InRows c S m)
    (hcq : c ≤ q) (hq : 1 ≤ q) (w : Fin 3 → ℝ) :
    Capped q (coneG (unionG G G) (links S)) (coneM w (unionM m m)) := by
  -- the rows met among the old rows, and the new row, are counted separately
  have split (T : Set (V (Option (R ⊕ R)))) :
      #{r | 0 < mark T (coneM w (unionM m m)) r} =
        (if 0 < mark T (coneM w (unionM m m)) none then 1 else 0) +
          #{r | 0 < mark {u : V (R ⊕ R) | (⟨some u.1, u.2⟩ : V (Option (R ⊕ R))) ∈ T}
            (unionM m m) r} := by
    rw [card_filter, card_filter, Fintype.sum_option]
    rfl
  rintro ⟨_ | r, a⟩
  · rw [InRows, split]
    have h0 : mark (nbr (coneG (unionG G G) (links S)) ⟨none, a⟩) (coneM w (unionM m m)) none = 0 := by
      simp [mark, nbr]
    have e : {u : V (R ⊕ R) | (⟨some u.1, u.2⟩ : V (Option (R ⊕ R))) ∈
        nbr (coneG (unionG G G) (links S)) ⟨none, a⟩} = links S a := by
      ext u; simp [nbr, coneG]
    rw [h0, e, ite_eq_right (lt_irrefl _), zero_add]
    have key : InRows c (links S a) (unionM m m) := by
      fin_cases a
      · exact inRows_empty _ _
      · exact inRows_union hc (inRows_empty m 0)
      · simpa [links] using inRows_union (inRows_empty m 0) hc
    exact key.trans hcq
  · rw [InRows, split]
    have e : {u : V (R ⊕ R) | (⟨some u.1, u.2⟩ : V (Option (R ⊕ R))) ∈
        nbr (coneG (unionG G G) (links S)) ⟨some r, a⟩} = nbr (unionG G G) ⟨r, a⟩ := by
      ext u; simp [nbr, coneG]
    rw [e]
    by_cases hr : ∃ s, (⟨s, a⟩ : V R) ∈ S ∧ (r = .inl s ∨ r = .inr s)
    · obtain ⟨s, hs, hr⟩ := hr
      have hn : nbr (unionG G G) ⟨r, a⟩ = ∅ := by
        ext ⟨s', b⟩
        simp only [nbr, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro _ hadj
        rcases hr with rfl | rfl <;> rcases s' with s' | s'
        · exact hS _ hs _ hadj
        · exact hadj
        · exact hadj
        · exact hS _ hs _ hadj
      have := inRows_empty (unionM m m) 0
      unfold InRows at this
      rw [hn]
      split_ifs <;> omega
    · push Not at hr
      have h0 : mark (nbr (coneG (unionG G G) (links S)) ⟨some r, a⟩)
          (coneM w (unionM m m)) none = 0 := by
        rcases r with s | s
        · have : (⟨s, a⟩ : V R) ∉ S := fun h => (hr s h).1 rfl
          simp [mark, Fin.sum_univ_three, nbr, coneG, links, unionS, this]
        · have : (⟨s, a⟩ : V R) ∉ S := fun h => (hr s h).2 rfl
          simp [mark, Fin.sum_univ_three, nbr, coneG, links, unionS, this]
      rw [h0, ite_eq_right (lt_irrefl _), zero_add]
      exact capped_union hG hG _

/-- The count of the cone, in terms of the count `C` and the avoiding count `C'` of the gadget. -/
theorem count_links {R : Type} [Fintype R] (G : SimpleGraph (V R)) (m : V R → ℝ) (S : Set (V R))
    (w : Fin 3 → ℝ) (z : ℝ) :
    FreeLabel.count (coneG (unionG G G) (links S)) (coneM w (unionM m m)) (fun _ => z) univ =
      (z + w 0) * FreeLabel.count G m (fun _ => z) univ ^ 2 +
        (w 1 + w 2) * (FreeLabel.count G m (fun _ => z) univ * FreeLabel.count G (off S m) (fun _ => z) univ) := by
  rw [count_cone _ _ _ _ _ _ (fun _ => mem_univ _), Fin.sum_univ_three]
  simp only [mem_univ, ite_true, links, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, off_empty, off_union, count_union]
  ring

theorem Gad.cone {q d : ℕ} {z μ X : ℝ} (hz : 0 < z) (hX : 0 < X) (h : Gad q d z 1 X) (hd : d ≤ q)
    (hq : 1 ≤ q) (h0 : 0 ≤ μ) (h1 : μ ≤ 1) : Gad q 1 z μ (1 + μ/(z + (2-μ)/X)) := by
  obtain ⟨R, _, G, m, S, s, i, k, p, n, c⟩ := h
  refine ⟨Option (R ⊕ R), inferInstance, coneG (unionG G G) (links S),
    coneM ![μ, 1, 1-μ] (unionM m m), {u | u.1 = none ∧ u.2 = 0},
    isSystem_cone s i k h0 h1, ?_, ?_, capped_cone i p n hd hq _, ?_, ?_⟩
  · rintro ⟨r, a⟩ ⟨hr, ha⟩ ⟨_ | s, b⟩ hadj
    · obtain rfl : r = none := hr
      exact hadj
    · obtain rfl : r = none := hr
      obtain rfl : a = 0 := ha
      exact hadj
  · rw [Fintype.sum_option]
    simp [mark, coneM]
  · have (r : R ⊕ R) : mark {u : V (Option (R ⊕ R)) | u.1 = none ∧ u.2 = 0}
        (coneM ![μ, 1, 1-μ] (unionM m m)) (some r) = 0 := by simp [mark]
    rw [InRows, card_filter, Fintype.sum_option]
    simp only [this, lt_irrefl, ite_false, sum_const_zero, add_zero]
    split_ifs <;> omega
  · have e : off {u : V (Option (R ⊕ R)) | u.1 = none ∧ u.2 = 0}
        (coneM ![μ, 1, 1-μ] (unionM m m)) = coneM ![0, 1, 1-μ] (unionM m m) := by
      funext u
      rcases u with ⟨_ | r, a⟩
      · fin_cases a <;> simp [off, coneM]
      · simp [off, coneM]
    rw [e, count_links, count_links, c]
    have : 0 < z + (2-μ)/X := by
      have : 0 ≤ 2 - μ := by linarith
      positivity
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have h2 : z * X + (2-μ) ≠ 0 := by nlinarith [mul_pos hz hX]
    field_simp
    ring

end Neutral
