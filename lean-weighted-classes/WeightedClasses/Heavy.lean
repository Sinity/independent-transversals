module

public import WeightedClasses.Components
public import WeightedClasses.Pair

/-!
# Merging two rows along a heavy component

If a component meets only the rows `a` and `b` and has probability more than `1`, these rows become
one row, whose labels are the allowed pairs with at least one label in the component. The new system
has the same properties, and the bound for it gives the bound for the old one (`sysBound_merge`).
`sysBound` is the bound for all systems.
-/

@[expose] public noncomputable section
open Finset Real
open scoped Classical
namespace WeightedClasses

theorem pow_eq_exp {w p : ℝ} (hw : 0 < w) (hp : 0 ≤ p) :
    (w / p) ^ p = exp (p * log (w / p)) := by
  rcases hp.eq_or_lt with rfl | hp
  · simp
  · rw [rpow_def_of_pos (div_pos hw hp), mul_comm]

/-- The price of a joint law is at most a factor `2`. -/
theorem merge_cost {X Y : Type*} [Fintype X] [Fintype Y] {p : X → ℝ} {q : Y → ℝ} {h : X → Y → ℝ}
    {w : X → ℝ} {z : Y → ℝ} (hw : ∀ x, 0 < w x) (hz : ∀ y, 0 < z y) (hp : ∀ x, 0 ≤ p x)
    (p1 : ∑ x, p x = 1) (hq : ∀ y, 0 ≤ q y) (h0 : ∀ x y, 0 ≤ h x y)
    (hr : ∀ x, ∑ y, q y * h x y = 1) (hc : ∀ y, ∑ x, p x * h x y = 1)
    (h2 : ∑ x, ∑ y, p x * q y * h x y ^ 2 ≤ 2) :
    (∏ x, (w x / p x) ^ p x) * ∏ y, (z y / q y) ^ q y ≤
      2 * ∏ x, ∏ y, (w x * z y / (p x * q y * h x y)) ^ (p x * q y * h x y) := by
  have e1 := prod_congr rfl fun x (_ : x ∈ univ) => pow_eq_exp (hw x) (hp x)
  have e2 := prod_congr rfl fun y (_ : y ∈ univ) => pow_eq_exp (hz y) (hq y)
  have e3 := prod_congr rfl fun x (_ : x ∈ univ) => prod_congr rfl fun y (_ : y ∈ univ) =>
    pow_eq_exp (mul_pos (hw x) (hz y)) (mul_nonneg (mul_nonneg (hp x) (hq y)) (h0 x y))
  rw [e1, e2, e3]
  simp only [← exp_sum]
  rw [← exp_add]
  nth_rw 1 [← exp_log two_pos]
  rw [← exp_add]
  refine exp_le_exp.mpr ?_
  have t : ∀ x y, p x * q y * h x y * log (w x / p x) + p x * q y * h x y * log (z y / q y) -
      (p x * q y * h x y * (log 2 - 1) + p x * q y * h x y ^ 2 / 2) ≤
      p x * q y * h x y * log (w x * z y / (p x * q y * h x y)) := by
    intro x y
    by_cases hπ : p x * q y * h x y = 0
    · have : 0 ≤ p x * q y * h x y ^ 2 / 2 := by have := hp x; have := hq y; positivity
      rw [hπ]
      linarith
    have hx : 0 < p x := lt_of_le_of_ne (hp x) fun h' => hπ (by rw [← h']; ring)
    have hy : 0 < q y := lt_of_le_of_ne (hq y) fun h' => hπ (by rw [← h']; ring)
    have hh : 0 < h x y := lt_of_le_of_ne (h0 x y) fun h' => hπ (by rw [← h']; ring)
    have l : log (w x * z y / (p x * q y * h x y)) =
        log (w x / p x) + log (z y / q y) - log (h x y) := by
      rw [← log_mul (div_pos (hw x) hx).ne' (div_pos (hz y) hy).ne',
        ← log_div (mul_pos (div_pos (hw x) hx) (div_pos (hz y) hy)).ne' hh.ne']
      congr 1
      field_simp
    have l2 : log (h x y) ≤ log 2 + (h x y / 2 - 1) := by
      have := log_le_sub_one_of_pos (half_pos hh)
      rw [log_div hh.ne' two_ne_zero] at this
      linarith
    have := mul_le_mul_of_nonneg_left l2 (mul_pos (mul_pos hx hy) hh).le
    rw [l]
    linarith
  have s := sum_le_sum fun x (_ : x ∈ univ) => sum_le_sum fun y (_ : y ∈ univ) => t x y
  have s1 : ∑ x, ∑ y, p x * q y * h x y * log (w x / p x) = ∑ x, p x * log (w x / p x) := by
    refine sum_congr rfl fun x _ => ?_
    calc _ = p x * log (w x / p x) * ∑ y, q y * h x y := by
          rw [mul_sum]; exact sum_congr rfl fun y _ => by ring
      _ = _ := by rw [hr, mul_one]
  have s2 : ∑ x, ∑ y, p x * q y * h x y * log (z y / q y) = ∑ y, q y * log (z y / q y) := by
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    calc _ = q y * log (z y / q y) * ∑ x, p x * h x y := by
          rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
      _ = _ := by rw [hc, mul_one]
  have s3 : ∑ x, ∑ y, p x * q y * h x y * (log 2 - 1) = log 2 - 1 := by
    calc _ = ∑ x, p x * (log 2 - 1) * ∑ y, q y * h x y := by
          refine sum_congr rfl fun x _ => ?_
          rw [mul_sum]; exact sum_congr rfl fun y _ => by ring
      _ = _ := by simp only [hr, mul_one]; rw [← sum_mul, p1, one_mul]
  have s4 : ∑ x, ∑ y, p x * q y * h x y ^ 2 / 2 = (∑ x, ∑ y, p x * q y * h x y ^ 2) / 2 := by
    simp only [sum_div]
  simp only [sum_sub_distrib, sum_add_distrib] at s
  rw [s1, s2, s3, s4] at s
  linarith

variable {ι V : Type*}

theorem sum_sub [Fintype V] (Q : V → Prop) [DecidablePred Q] [Fintype {v // Q v}] (f : V → ℝ) :
    ∑ v : {v // Q v}, f v = ∑ v, if Q v then f v else 0 := by
  rw [← sum_filter]
  exact (Finset.sum_subtype _ (by simp) f).symm

theorem prod_sub [Fintype V] (Q : V → Prop) [DecidablePred Q] [Fintype {v // Q v}] (f : V → ℝ) :
    ∏ v : {v // Q v}, f v = ∏ v, if Q v then f v else 1 := by
  rw [← prod_filter]
  exact (Finset.prod_subtype _ (by simp) f).symm

/-- The labels after merging: the labels of the other rows, and the allowed pairs of labels of the
rows `a` and `b` that use the component `c`. -/
abbrev Merged (row : V → ι) (G : SimpleGraph V) (a b : ι) (c : G.ConnectedComponent) :=
  {v // row v ≠ a ∧ row v ≠ b} ⊕ {q : V × V // row q.1 = a ∧ row q.2 = b ∧
    (G.connectedComponentMk q.1 = c ∨ G.connectedComponentMk q.2 = c) ∧ ¬G.Adj q.1 q.2}

section Merge

variable {row : V → ι} {G : SimpleGraph V} {a b : ι} {c : G.ConnectedComponent}

/-- The first label. -/
def fst' : Merged row G a b c → V := Sum.elim (fun v => v.1) fun q => q.1.1

/-- The second label, or the only one. -/
def snd' : Merged row G a b c → V := Sum.elim (fun v => v.1) fun q => q.1.2

/-- The new rows. -/
def row' (hab : a ≠ b) : Merged row G a b c → {i // i ≠ b} :=
  Sum.elim (fun v => ⟨row v.1, v.2.2⟩) fun _ => ⟨a, hab⟩

/-- The new conflicts. -/
def graph' (hab : a ≠ b) : SimpleGraph (Merged row G a b c) where
  Adj s t := row' hab s ≠ row' hab t ∧ ∃ x y, (x = fst' s ∨ x = snd' s) ∧ (y = fst' t ∨ y = snd' t) ∧
    G.Adj x y
  symm := ⟨fun _ _ ⟨h, x, y, hx, hy, e⟩ => ⟨h.symm, y, x, hy, hx, e.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The new probabilities, for the joint law with density `h`. -/
def prob' (p : V → ℝ) (h : V → V → ℝ) : Merged row G a b c → ℝ :=
  Sum.elim (fun v => p v.1) fun q => p q.1.1 * p q.1.2 * h q.1.1 q.1.2

variable (hab : a ≠ b)

theorem row_of_ne {s : Merged row G a b c} {x : V} (hx : x = fst' s ∨ x = snd' s) :
    row x = (row' hab s).1 ∨ ((row' hab s).1 = a ∧ row x = b) := by
  rcases s with v | q
  · exact Or.inl (by rcases hx with rfl | rfl <;> rfl)
  · rcases hx with rfl | rfl
    · exact Or.inl q.2.1
    · exact Or.inr ⟨rfl, q.2.2.1⟩

/-- Different new rows come from different old rows. -/
theorem row_ne {s t : Merged row G a b c} {x y : V} (hx : x = fst' s ∨ x = snd' s)
    (hy : y = fst' t ∨ y = snd' t) (h : row' hab s ≠ row' hab t) : row x ≠ row y := by
  intro e
  have h' : (row' hab s).1 ≠ (row' hab t).1 := fun h' => h (Subtype.ext h')
  rcases row_of_ne hab hx with h1 | ⟨h1, h1'⟩ <;> rcases row_of_ne hab hy with h2 | ⟨h2, h2'⟩
  · exact h' (h1.symm.trans (e.trans h2))
  · exact (row' hab s).2 (h1.symm.trans (e.trans h2'))
  · exact (row' hab t).2 (h2.symm.trans (e.symm.trans h1'))
  · exact h' (h1.trans h2.symm)

variable (hc : ∀ v, G.connectedComponentMk v = c → row v = a ∨ row v = b)

include hc in
/-- A label of the component has no conflicts outside the two rows. -/
theorem not_adj_of_mem {x y : V} (hx : G.connectedComponentMk x = c) (h1 : row y ≠ a)
    (h2 : row y ≠ b) : ¬G.Adj x y := fun h =>
  (hc y ((comp_eq_of_adj h).symm.trans hx)).elim h1 h2

variable [Fintype V] {p : V → ℝ} {h : V → V → ℝ}

include hc in
theorem sys_merge (hS : Sys row G p) (h0 : ∀ x y, 0 ≤ h x y)
    (supp : ∀ x y, row x = a → row y = b → h x y ≠ 0 →
      (G.connectedComponentMk x = c ∨ G.connectedComponentMk y = c) ∧ ¬G.Adj x y)
    (hr : ∀ x, ∑ y, (if row y = b then p y else 0) * h x y = 1)
    (hl : ∀ y, ∑ x, (if row x = a then p x else 0) * h x y = 1) :
    Sys (row' hab) (graph' hab) (prob' (row := row) (G := G) (a := a) (b := b) (c := c) p h) := by
  -- sums over the pairs
  have pairs : ∀ [Fintype {q : V × V // row q.1 = a ∧ row q.2 = b ∧
        (G.connectedComponentMk q.1 = c ∨ G.connectedComponentMk q.2 = c) ∧ ¬G.Adj q.1 q.2}]
      (g : V → V → ℝ), ∑ q : {q : V × V // row q.1 = a ∧ row q.2 = b ∧
        (G.connectedComponentMk q.1 = c ∨ G.connectedComponentMk q.2 = c) ∧ ¬G.Adj q.1 q.2},
          p q.1.1 * p q.1.2 * h q.1.1 q.1.2 * g q.1.1 q.1.2 =
        ∑ x, ∑ y, (if row x = a then p x else 0) * (if row y = b then p y else 0) * h x y * g x y := by
    intro _ g
    rw [sum_sub (fun q : V × V => row q.1 = a ∧ row q.2 = b ∧
      (G.connectedComponentMk q.1 = c ∨ G.connectedComponentMk q.2 = c) ∧ ¬G.Adj q.1 q.2)
      (fun q => p q.1 * p q.2 * h q.1 q.2 * g q.1 q.2), Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    by_cases h1 : row x = a
    · by_cases h2 : row y = b
      · by_cases h3 : h x y = 0
        · simp [h3]
        · have h4 := supp x y h1 h2 h3
          simp only [h1, h2, true_and, ite_true]
          exact ite_eq_left h4
      · simp [h2]
    · simp [h1]
  have nn : ∀ s, 0 ≤ prob' (row := row) (G := G) (a := a) (b := b) (c := c) p h s := by
    rintro (v | q)
    · exact hS.nonneg _
    · exact mul_nonneg (mul_nonneg (hS.nonneg _) (hS.nonneg _)) (h0 _ _)
  refine ⟨nn, fun i => ?_, fun s t hst => hst.1, fun s t t' h1 h2 hne => ?_, fun s => ?_⟩
  · rw [Fintype.sum_sum_type]
    by_cases hi : i.1 = a
    · have hi' : (⟨a, hab⟩ : {i // i ≠ b}) = i := Subtype.ext hi.symm
      refine (congrArg₂ (· + ·) (sum_eq_zero fun v _ => ite_eq_right fun h' =>
        v.2.1 ((congrArg Subtype.val h').trans hi)) ?_).trans (zero_add 1)
      calc _ = _ := sum_congr rfl fun q _ => ite_eq_left hi'
        _ = _ := sum_congr rfl fun q _ => (mul_one _).symm
        _ = _ := pairs fun _ _ => 1
        _ = ∑ x, (if row x = a then p x else 0) *
            ∑ y, (if row y = b then p y else 0) * h x y :=
          sum_congr rfl fun x _ => by
            rw [mul_sum]; exact sum_congr rfl fun y _ => by ring
        _ = 1 := by simp only [hr, mul_one]; exact hS.sum a
    · refine (congrArg₂ (· + ·) ?_ (sum_eq_zero fun q _ => ite_eq_right fun h' =>
        hi (congrArg Subtype.val h').symm)).trans (add_zero 1)
      rw [← hS.sum i.1]
      calc _ = ∑ v : {v // row v ≠ a ∧ row v ≠ b}, if row v.1 = i.1 then p v.1 else 0 := by
            refine sum_congr rfl fun v _ => ?_
            by_cases h' : row v.1 = i.1
            · rw [ite_eq_left h']; exact ite_eq_left (Subtype.ext h')
            · rw [ite_eq_right h']; exact ite_eq_right fun h2 => h' (congrArg Subtype.val h2)
        _ = _ := by
            rw [sum_sub (fun v => row v ≠ a ∧ row v ≠ b) fun v => if row v = i.1 then p v else 0]
            refine sum_congr rfl fun v _ => ?_
            by_cases h' : row v = i.1
            · have : row v ≠ a ∧ row v ≠ b := ⟨fun h2 => hi (h'.symm.trans h2),
                fun h2 => i.2 (h'.symm.trans h2)⟩
              rw [ite_eq_left this]
            · simp [h']
  · obtain ⟨n1, x, y, hx, hy, e⟩ := h1
    obtain ⟨n2, x', y', hx', hy', e'⟩ := h2
    refine ⟨hne, y, y', hy, hy', ?_⟩
    have hyy : row y ≠ row y' := row_ne hab hy hy' hne
    by_cases hxx : x = x'
    · subst hxx
      exact hS.closed x y y' e e' hyy
    exfalso
    rcases s with v | q
    · exact hxx (by rcases hx with rfl | rfl <;> rcases hx' with rfl | rfl <;> rfl)
    -- the neighbours are outside the two rows, but one of the labels is in the component
    have out : ∀ {t : Merged row G a b c} {y : V},
        row' hab (Sum.inr q : Merged row G a b c) ≠ row' hab t → (y = fst' t ∨ y = snd' t) →
          row y ≠ a ∧ row y ≠ b := fun n hy =>
      ⟨fun h' => row_ne hab (x := q.1.1) (Or.inl rfl) hy n (q.2.1.trans h'.symm),
        fun h' => row_ne hab (x := q.1.2) (Or.inr rfl) hy n (q.2.2.1.trans h'.symm)⟩
    have o1 := out n1 hy
    have o2 := out n2 hy'
    have c1 : G.connectedComponentMk x ≠ c := fun h' => not_adj_of_mem hc h' o1.1 o1.2 e
    have c2 : G.connectedComponentMk x' ≠ c := fun h' => not_adj_of_mem hc h' o2.1 o2.2 e'
    have hq := q.2.2.2.1
    change x = q.1.1 ∨ x = q.1.2 at hx
    change x' = q.1.1 ∨ x' = q.1.2 at hx'
    rcases hx with rfl | rfl <;> rcases hx' with rfl | rfl
    · exact hxx rfl
    · exact hq.elim c1 c2
    · exact hq.elim c2 c1
    · exact hxx rfl
  · rw [Fintype.sum_sum_type]
    rcases s with v | q
    · refine (add_le_add
        (b := ∑ u, if row u ≠ a ∧ row u ≠ b then (if G.Adj v.1 u then p u else 0) else 0)
        (d := ∑ x, (if G.Adj v.1 x then if row x = a then p x else 0 else 0) +
          ∑ y, (if G.Adj v.1 y then if row y = b then p y else 0 else 0)) ?_ ?_).trans
          (le_trans (le_of_eq ?_) (hS.load v.1))
      · rw [← sum_sub (fun v => row v ≠ a ∧ row v ≠ b) fun u => if G.Adj v.1 u then p u else 0]
        refine sum_le_sum fun u _ => ?_
        have p0 := hS.nonneg u.1
        change (if _ then p u.1 else 0) ≤ _
        split_ifs with h2 h3
        · exact le_rfl
        · obtain ⟨_, x, y, hx, hy, e⟩ := h2
          have hx : x = v.1 := hx.elim id id
          have hy : y = u.1 := hy.elim id id
          exact absurd (hx ▸ hy ▸ e) h3
        · exact p0
        · exact le_rfl
      · -- the part in the merged row
        calc _ ≤ _ := sum_le_sum fun q _ => ?_
          _ = _ := pairs fun x y => (if G.Adj v.1 x then 1 else 0) + if G.Adj v.1 y then 1 else 0
          _ = ∑ x, (if G.Adj v.1 x then if row x = a then p x else 0 else 0) *
                ∑ y, (if row y = b then p y else 0) * h x y +
              ∑ y, (if G.Adj v.1 y then if row y = b then p y else 0 else 0) *
                ∑ x, (if row x = a then p x else 0) * h x y := by
            simp only [mul_sum]
            rw [sum_comm (s := (univ : Finset V)) (t := (univ : Finset V))
              (f := fun y x => (if G.Adj v.1 y then if row y = b then p y else 0 else 0) *
                ((if row x = a then p x else 0) * h x y)), ← sum_add_distrib]
            refine sum_congr rfl fun x _ => ?_
            rw [← sum_add_distrib]
            refine sum_congr rfl fun y _ => ?_
            by_cases h1 : G.Adj v.1 x <;> by_cases h2 : G.Adj v.1 y <;> simp only [h1, h2,
              ite_true, ite_false] <;> ring
          _ = _ := by simp only [hr, hl, mul_one]
        have h1 := nn (Sum.inr q)
        change 0 ≤ p q.1.1 * p q.1.2 * h q.1.1 q.1.2 at h1
        change (if _ then p q.1.1 * p q.1.2 * h q.1.1 q.1.2 else 0) ≤ _
        split_ifs with h2 h3 h4 h4 <;> norm_num <;> try linarith
        obtain ⟨_, x, y, hx, hy, e⟩ := h2
        have hx : x = v.1 := hx.elim id id
        subst hx
        change y = q.1.1 ∨ y = q.1.2 at hy
        rcases hy with rfl | rfl
        · exact absurd e h3
        · exact absurd e h4
      · rw [← sum_add_distrib, ← sum_add_distrib]
        refine sum_congr rfl fun u _ => ?_
        by_cases h1 : G.Adj v.1 u
        · by_cases h2 : row u = a
          · have : row u ≠ b := fun h3 => hab (h2.symm.trans h3)
            simp [h1, h2, hab]
          · by_cases h3 : row u = b <;> simp [h1, h2, h3, hab.symm]
        · simp [h1]
    · refine (congrArg₂ (· + ·) rfl (sum_eq_zero fun q' _ =>
        ite_eq_right fun h' => h'.1 rfl)).trans_le ?_
      rw [add_zero]
      -- only one of the two labels has conflicts in other rows
      obtain ⟨z, hz⟩ : ∃ z, ∀ u, row u ≠ a → row u ≠ b → G.Adj q.1.1 u ∨ G.Adj q.1.2 u →
          G.Adj z u := by
        rcases q.2.2.2.1 with h1 | h1
        · exact ⟨q.1.2, fun u ha hb h2 =>
            h2.resolve_left (not_adj_of_mem hc h1 ha hb)⟩
        · exact ⟨q.1.1, fun u ha hb h2 =>
            h2.resolve_right (not_adj_of_mem hc h1 ha hb)⟩
      refine le_trans ?_ (hS.load z)
      calc _ ≤ ∑ u : {v // row v ≠ a ∧ row v ≠ b}, if G.Adj z u.1 then p u.1 else 0 := by
            refine sum_le_sum fun u _ => ?_
            have p0 := hS.nonneg u.1
            change (if _ then p u.1 else 0) ≤ _
            split_ifs with h2 h3
            · exact le_rfl
            · obtain ⟨_, x, y, hx, hy, e⟩ := h2
              have hy : y = u.1 := hy.elim id id
              refine absurd (hz u.1 u.2.1 u.2.2 ?_) h3
              rcases hx with rfl | rfl
              · exact Or.inl (hy ▸ e)
              · exact Or.inr (hy ▸ e)
            · exact p0
            · exact le_rfl
        _ ≤ _ := by
            rw [sum_sub (fun v => row v ≠ a ∧ row v ≠ b) fun u => if G.Adj z u then p u else 0]
            refine sum_le_sum fun u _ => ?_
            have p0 := hS.nonneg u
            split_ifs <;> first | exact le_rfl | exact p0

/-- The weight of a new label. -/
def weight' (w : V → ℝ) : Merged row G a b c → ℝ :=
  Sum.elim (fun v => w v.1) fun q => w q.1.1 * w q.1.2

theorem sum_choices_le [Fintype ι] {w : V → ℝ} (hw : ∀ v, 0 < w v) :
    ∑ f ∈ choices (row' hab) (graph' hab), ∏ i, weight' (row := row) (G := G) (c := c) w (f i) ≤
      ∑ f ∈ choices row G, ∏ i, w (f i) := by
  let a' : {i // i ≠ b} := ⟨a, hab⟩
  let idx : ι → {i // i ≠ b} := fun i => if h : i = b then a' else ⟨i, h⟩
  let ext : ({i // i ≠ b} → Merged row G a b c) → ι → V := fun f i =>
    if i = b then snd' (f a') else fst' (f (idx i))
  have idxb : idx b = a' := by simp [idx]
  have idxi : ∀ i : {i // i ≠ b}, idx i.1 = i := fun i => by simp [idx, i.2]
  have extb : ∀ f, ext f b = snd' (f a') := fun f => by simp [ext]
  have exti : ∀ f (i : {i // i ≠ b}), ext f i.1 = fst' (f i) := fun f i => by
    simp [ext, i.2, idxi]
  have mem : ∀ f i, ext f i = fst' (f (idx i)) ∨ ext f i = snd' (f (idx i)) := fun f i => by
    by_cases h : i = b
    · subst h; right; rw [extb, idxb]
    · left; exact (exti f ⟨i, h⟩).trans (by rw [show idx i = ⟨i, h⟩ from idxi ⟨i, h⟩])
  -- what the labels of the new rows are
  have inr : ∀ s : Merged row G a b c, row' hab s = a' → ∃ q, s = Sum.inr q := by
    rintro (v | q) hs
    · exact absurd (congrArg Subtype.val hs) v.2.1
    · exact ⟨q, rfl⟩
  have inl : ∀ s : Merged row G a b c, row' hab s ≠ a' → ∃ v, s = Sum.inl v := by
    rintro (v | q) hs
    · exact ⟨v, rfl⟩
    · exact absurd rfl hs
  have noadj : ∀ (s : Merged row G a b c) x y, (x = fst' s ∨ x = snd' s) →
      (y = fst' s ∨ y = snd' s) → ¬G.Adj x y := by
    rintro (v | q) x y hx hy
    · have hx : x = v.1 := hx.elim id id
      have hy : y = v.1 := hy.elim id id
      rw [hx, hy]; exact G.irrefl
    · change x = q.1.1 ∨ x = q.1.2 at hx
      change y = q.1.1 ∨ y = q.1.2 at hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      exacts [G.irrefl, q.2.2.2.2, fun h => q.2.2.2.2 h.symm, G.irrefl]
  have split : ∀ g : ι → ℝ, ∏ i, g i = g b * (g a * ∏ i ∈ univ.erase a', g i.1) := by
    intro g
    rw [mul_prod_erase univ (fun i : {i // i ≠ b} => g i.1) (mem_univ a'),
      ← mul_prod_erase univ g (mem_univ b)]
    congr 1
    exact prod_subtype (univ.erase b) (by simp) g
  have val : ∀ f ∈ choices (row' hab) (graph' hab),
      ∏ i, weight' (row := row) (G := G) (c := c) w (f i) = ∏ i, w (ext f i) := by
    intro f hf
    have hrow := (mem_choices.mp hf).1
    obtain ⟨q, hq⟩ := inr (f a') (hrow a')
    rw [split, ← mul_prod_erase univ _ (mem_univ a'), extb, exti f a', hq]
    change w q.1.1 * w q.1.2 * _ = w q.1.2 * (w q.1.1 * _)
    rw [prod_congr rfl fun i hi => show weight' (row := row) (G := G) (c := c) w (f i) =
      w (ext f i.1) by
        obtain ⟨v, hv⟩ := inl (f i) (by rw [hrow]; exact ne_of_mem_erase hi)
        rw [exti, hv]; rfl]
    ring
  have inj : Set.InjOn ext ((choices (row' hab) (graph' hab) :
      Finset ({i // i ≠ b} → Merged row G a b c)) : Set ({i // i ≠ b} → Merged row G a b c)) := by
    intro f hf g hg h
    have hf := (mem_choices.mp (mem_coe.mp hf)).1
    have hg := (mem_choices.mp (mem_coe.mp hg)).1
    funext i
    have h1 := congrFun h i.1
    rw [exti, exti] at h1
    by_cases hi : i = a'
    · subst hi
      have h2 := congrFun h b
      rw [extb, extb] at h2
      obtain ⟨q, hq⟩ := inr _ (hf a')
      obtain ⟨q', hq'⟩ := inr _ (hg a')
      rw [hq, hq'] at h1 h2 ⊢
      exact congrArg Sum.inr (Subtype.ext (Prod.ext h1 h2))
    · obtain ⟨v, hv⟩ := inl (f i) (by rw [hf]; exact hi)
      obtain ⟨v', hv'⟩ := inl (g i) (by rw [hg]; exact hi)
      rw [hv, hv'] at h1 ⊢
      exact congrArg Sum.inl (Subtype.ext h1)
  rw [sum_congr rfl val, ← sum_image (f := fun g : ι → V => ∏ i, w (g i)) inj]
  refine sum_le_sum_of_subset_of_nonneg (fun g hg => ?_) fun g _ _ =>
    prod_nonneg fun i _ => (hw _).le
  obtain ⟨f, hf, rfl⟩ := mem_image.mp hg
  obtain ⟨hrow, hadj⟩ := mem_choices.mp hf
  refine mem_choices.mpr ⟨fun i => ?_, fun i j h => ?_⟩
  · by_cases hi : i = b
    · obtain ⟨q, hq⟩ := inr _ (hrow a')
      rw [hi, extb, hq]
      exact q.2.2.1
    · rw [exti f ⟨i, hi⟩]
      have h1 := hrow ⟨i, hi⟩
      rcases hs : f ⟨i, hi⟩ with v | q
      · rw [hs] at h1
        exact congrArg Subtype.val h1
      · rw [hs] at h1
        exact q.2.1.trans (congrArg Subtype.val h1)
  · by_cases hij : idx i = idx j
    · exact noadj (f (idx i)) _ _ (mem f i) (hij ▸ mem f j) h
    · exact hadj (idx i) (idx j) ⟨by rw [hrow, hrow]; exact hij, _, _, mem f i, mem f j, h⟩

/-- **Merging.** -/
theorem sysBound_merge [Fintype ι] (hS : Sys row G p) (h0 : ∀ x y, 0 ≤ h x y)
    (supp : ∀ x y, row x = a → row y = b → h x y ≠ 0 →
      (G.connectedComponentMk x = c ∨ G.connectedComponentMk y = c) ∧ ¬G.Adj x y)
    (hr : ∀ x, ∑ y, (if row y = b then p y else 0) * h x y = 1)
    (hl : ∀ y, ∑ x, (if row x = a then p x else 0) * h x y = 1)
    (h2 : ∑ x, ∑ y, (if row x = a then p x else 0) * (if row y = b then p y else 0) * h x y ^ 2 ≤ 2)
    (hB : SysBound (row' hab) (graph' hab)
      (prob' (row := row) (G := G) (a := a) (b := b) (c := c) p h)) : SysBound row G p := by
  intro w hw
  have h3 := hB (weight' w) (by
    rintro (v | q)
    exacts [hw _, mul_pos (hw _) (hw _)])
  have h4 := sum_choices_le (row := row) (G := G) (c := c) hab hw
  have hcard : Fintype.card ι = Fintype.card {i // i ≠ b} + 1 := by
    have h3 := Fintype.card_subtype_compl fun i => i = b
    have h4 : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨b⟩
    simp only [Fintype.card_subtype_eq] at h3
    change _ = Fintype.card {i // ¬i = b} + 1
    omega
  have pa0 : ∀ x, 0 ≤ if row x = a then p x else 0 := fun x => by
    split_ifs <;> [exact hS.nonneg x; exact le_rfl]
  have pb0 : ∀ x, 0 ≤ if row x = b then p x else 0 := fun x => by
    split_ifs <;> [exact hS.nonneg x; exact le_rfl]
  have cost := merge_cost hw hw pa0 (hS.sum a) pb0 h0 hr hl h2
  set O := ∏ v, (if row v ≠ a ∧ row v ≠ b then (w v / p v) ^ p v else 1) with hO
  have O0 : 0 ≤ O := prod_nonneg fun v _ => by
    split_ifs <;> [exact rpow_nonneg (div_nonneg (hw _).le (hS.nonneg _)) _; exact zero_le_one]
  have g1 : ∏ v, (w v / p v) ^ p v =
      ((∏ x, (w x / if row x = a then p x else 0) ^ (if row x = a then p x else 0)) *
        ∏ x, (w x / if row x = b then p x else 0) ^ (if row x = b then p x else 0)) * O := by
    rw [hO, ← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun v _ => ?_
    by_cases h1 : row v = a
    · simp [h1, hab]
    · by_cases h2 : row v = b <;> simp [h1, h2, hab.symm]
  have g2 : ∏ s : Merged row G a b c, (weight' w s / prob' p h s) ^ prob' p h s =
      O * ∏ x, ∏ y, (w x * w y / ((if row x = a then p x else 0) *
        (if row y = b then p y else 0) * h x y)) ^ ((if row x = a then p x else 0) *
          (if row y = b then p y else 0) * h x y) := by
    rw [Fintype.prod_sum_type]
    refine congrArg₂ (· * ·) (prod_sub (fun v => row v ≠ a ∧ row v ≠ b) fun v => (w v / p v) ^ p v)
      ((prod_sub (fun q : V × V => row q.1 = a ∧ row q.2 = b ∧
        (G.connectedComponentMk q.1 = c ∨ G.connectedComponentMk q.2 = c) ∧ ¬G.Adj q.1 q.2)
        fun q => (w q.1 * w q.2 / (p q.1 * p q.2 * h q.1 q.2)) ^ (p q.1 * p q.2 * h q.1 q.2)).trans ?_)
    rw [Fintype.prod_prod_type]
    refine prod_congr rfl fun x _ => prod_congr rfl fun y _ => ?_
    by_cases h1 : row x = a
    · by_cases h2 : row y = b
      · by_cases h3 : h x y = 0
        · simp [h3]
        · have h4 := supp x y h1 h2 h3
          simp only [h1, h2, true_and, ite_true]
          exact ite_eq_left h4
      · simp [h2]
    · simp [h1]
  rw [g2] at h3
  have h5 := mul_le_mul_of_nonneg_right cost O0
  rw [← g1] at h5
  have h6 := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ 2 ^ Fintype.card {i // i ≠ b})
  rw [hcard, pow_succ]
  linarith

end Merge

/-- **The bound for all systems.** -/
theorem sysBound_aux (n : ℕ) : ∀ {ι V : Type*} [Fintype ι] [Fintype V] [Nonempty ι] {row : V → ι}
    {G : SimpleGraph V} {p : V → ℝ}, Fintype.card ι = n → Sys row G p → SysBound row G p := by
  induction n with
  | zero => intro ι V _ _ _ row G p h; exact absurd h Fintype.card_ne_zero
  | succ n ih =>
    intro ι V _ _ _ row G p hn hS
    by_cases light : ∀ c, Narrow row G c → compMass G p c ≤ 1
    · exact sysBound_terminal hS light
    push Not at light
    obtain ⟨c, ⟨a, b, hc⟩, heavy⟩ := light
    have hab : a ≠ b := by
      rintro rfl
      refine heavy.not_ge ?_
      rw [← hS.sum a, compMass]
      refine sum_le_sum fun v _ => ?_
      by_cases h : G.connectedComponentMk v = c
      · rw [ite_eq_left h, ite_eq_left ((hc v h).elim id id)]
      · rw [ite_eq_right h]
        split_ifs <;> [exact hS.nonneg v; exact le_rfl]
    have load : ∀ (r : ι) (v : V),
        ∑ u, (if G.Adj v u then if row u = r then p u else 0 else 0) ≤ 1 / 2 := fun r v =>
      (sum_le_sum fun u _ => by
        have := hS.nonneg u
        split_ifs <;> first | exact le_rfl | exact this).trans (hS.load v)
    obtain ⟨h, h0, h1, h2, h3, h4⟩ := exists_density
      (p := fun v => if row v = a then p v else 0) (q := fun v => if row v = b then p v else 0)
      (A := fun v => G.connectedComponentMk v = c) (B := fun v => G.connectedComponentMk v = c)
      (C := G.Adj) (fun v => by split_ifs <;> [exact hS.nonneg v; exact le_rfl])
      (hS.sum a) (fun v => by split_ifs <;> [exact hS.nonneg v; exact le_rfl])
      (hS.sum b) (load b) (fun v => by simpa only [G.adj_comm] using load a v) (by
        refine heavy.trans_le (le_of_eq ?_)
        rw [compMass, ← sum_add_distrib]
        refine sum_congr rfl fun v _ => ?_
        by_cases h : G.connectedComponentMk v = c
        · rcases hc v h with h' | h'
          · simp [h, h', hab]
          · simp [h, h', hab.symm]
        · simp [h])
    have supp : ∀ x y, row x = a → row y = b → h x y ≠ 0 →
        (G.connectedComponentMk x = c ∨ G.connectedComponentMk y = c) ∧ ¬G.Adj x y := by
      intro x y _ _ hxy
      obtain ⟨k1, k2⟩ := h1 x y hxy
      refine ⟨k1, fun hadj => k2 ?_⟩
      have e := comp_eq_of_adj hadj
      rcases k1 with k | k
      · exact ⟨k, e.symm.trans k, hadj⟩
      · exact ⟨e.trans k, k, hadj⟩
    have : Nonempty {i // i ≠ b} := ⟨⟨a, hab⟩⟩
    refine sysBound_merge hab hS h0 supp h2 h3 h4 (ih ?_ (sys_merge hab hc hS h0 supp h2 h3))
    have h5 := Fintype.card_subtype_compl fun i => i = b
    simp only [Fintype.card_subtype_eq] at h5
    change Fintype.card {i // ¬i = b} = n
    omega

theorem sysBound {ι V : Type*} [Fintype ι] [Fintype V] [Nonempty ι] {row : V → ι}
    {G : SimpleGraph V} {p : V → ℝ} (hS : Sys row G p) : SysBound row G p :=
  sysBound_aux _ rfl hS

end WeightedClasses
