module

public import MoreTransversals.Forward
public import MoreTransversals.PairScalar

@[expose] public section

/-!
# Two blockers: the counts

The label `u` is blocked by the rows `j` and `l` only. We count free labels, singles and their
completions in these rows and check the conditions of `pair_scalar`.
-/

namespace MoreTransversals

open Finset Function
open ConstantTen (deg sum_deg Closed bl mem_bl bl_eq_empty)

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

noncomputable section

variable (G : SimpleGraph (ι × κ)) [DecidableRel G.Adj] (d : ℕ) (D : Finset ι) (X : ι → κ)
  (u : ι × κ)

/-- The free labels of row `j` that are not adjacent to `u`. -/
def fr (j : ι) : Finset κ := {c | bl G X (j, c) = ∅ ∧ ¬ G.Adj u (j, c)}

/-- The singles of row `j`. -/
def sg (j : ι) : Finset κ := {c | ¬ G.Adj u (j, c) ∧ ∃ m, m ∉ D ∧ bl G X (j, c) = {m}}

/-- The remaining labels. -/
def rest (j : ι) : Finset κ := {c | ¬ G.Adj u (j, c) ∧ c ∉ fr G X u j ∧ c ∉ sg G D X u j}

/-- The pairs of free labels without an edge. -/
def prs (j l : ι) : Finset (κ × κ) :=
  {p ∈ fr G X u j ×ˢ fr G X u l | ¬ G.Adj (j, p.1) (l, p.2)}

/-- The free labels of row `l` that are adjacent to neither `u` nor `v`. -/
def comp (v : ι × κ) (l : ι) : Finset κ := {z ∈ fr G X u l | ¬ G.Adj v (l, z)}

/-- The completions of a single `v` with the blocker `m`. -/
def comps (v : ι × κ) (l m : ι) : Finset (κ × κ) :=
  {p ∈ comp G X u v l ×ˢ comp G X u v m | ¬ G.Adj (l, p.1) (m, p.2)}

def tt (j l : ι) (c : κ) : ℝ := (#{z ∈ fr G X u l | G.Adj (j, c) (l, z)} : ℝ) / d

/-- The neighbours of `u` in the row of the blocker, if this row is neither `j` nor `l`. -/
def ext (j l m : ι) : ℝ := if m = j ∨ m = l then 0 else nb G d u m

def SS (j l : ι) (c : κ) : ℝ :=
  charge G X (L1 G d D X) (j, c) + charge G X (ext G d u j l) (j, c)

def PP (j l : ι) (c : κ) : ℝ :=
  ∑ m, if bl G X (j, c) = {m} then (if m = l then 2 * (#(comp G X u (j, c) l) : ℝ) / d else
    (#(comps G X u (j, c) l m) : ℝ) / d ^ 2) else 0

variable {G d D X u} {F : Finset (ι → κ)} {j l m : ι}

omit [Fintype ι] [DecidableEq κ] in
theorem ext_nonneg (m : ι) : 0 ≤ ext G d u j l m := by
  unfold ext; split_ifs <;> [rfl; exact nb_nonneg _ _]

omit [DecidableEq κ] in
theorem PP_eq {c : κ} (hm : bl G X (j, c) = {m}) : PP G d X u j l c =
    if m = l then 2 * (#(comp G X u (j, c) l) : ℝ) / d else
      (#(comps G X u (j, c) l m) : ℝ) / d ^ 2 := by
  unfold PP
  rw [sum_eq_single m]
  · rw [ite_eq_left hm]
  · intro m' _ hm'
    rw [ite_eq_right]
    intro e
    rw [hm, singleton_inj] at e
    exact hm' e.symm
  · simp

omit [DecidableEq ι] [DecidableEq κ] [Fintype ι] [Fintype κ] in
theorem card_swap (S T : Finset κ) (l m : ι) :
    #{p ∈ S ×ˢ T | ¬ G.Adj (l, p.1) (m, p.2)} = #{p ∈ T ×ˢ S | ¬ G.Adj (m, p.1) (l, p.2)} := by
  refine card_equiv (Equiv.prodComm κ κ) fun p ↦ ?_
  simp only [mem_filter, mem_product, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap,
    G.adj_comm (l, p.1)]
  tauto

omit [DecidableEq κ] in
theorem card_prs_swap : #(prs G X u j l) = #(prs G X u l j) := card_swap _ _ _ _

omit [DecidableEq ι] [DecidableEq κ] [Fintype ι] [Fintype κ] in
theorem card_product_filter (S T : Finset κ) (l m : ι) :
    (#{p ∈ S ×ˢ T | ¬ G.Adj (l, p.1) (m, p.2)} : ℝ) =
      ∑ b ∈ S, (#{e ∈ T | ¬ G.Adj (l, b) (m, e)} : ℝ) := by
  simp only [card_filter, Nat.cast_sum]
  rw [sum_product]

omit [DecidableEq ι] [DecidableEq κ] [Fintype ι] [Fintype κ] in
theorem card_split (T : Finset κ) (v : ι × κ) (m : ι) :
    (#{e ∈ T | ¬ G.Adj v (m, e)} : ℝ) = #T - #{e ∈ T | G.Adj v (m, e)} := by
  have := card_filter_add_card_filter_not (s := T) (fun e ↦ G.Adj v (m, e))
  have : (#T : ℝ) = #{e ∈ T | G.Adj v (m, e)} + #{e ∈ T | ¬ G.Adj v (m, e)} := by
    exact_mod_cast this.symm
  linarith

omit [DecidableEq κ] in
theorem comp_mass (c : κ) : (#(comp G X u (j, c) l) : ℝ) / d =
    (#(fr G X u l) : ℝ) / d - tt G d X u j l c := by
  rw [comp, card_split, tt, sub_div]

section

variable (h : Closed G d F)
include h

omit [DecidableEq κ] in
/-- The neighbours of a label in subsets of two rows. -/
theorem two_rows (v : ι × κ) (S T : Finset κ) (hjm : j ≠ m) :
    (#{c ∈ S | G.Adj v (j, c)} : ℝ) + #{c ∈ T | G.Adj v (m, c)} ≤ d := by
  have h1 : #{c ∈ S | G.Adj v (j, c)} ≤ deg G v j :=
    card_le_card (filter_subset_filter _ (subset_univ S))
  have h2 : #{c ∈ T | G.Adj v (m, c)} ≤ deg G v m :=
    card_le_card (filter_subset_filter _ (subset_univ T))
  have h3 := h.deg_add_le v hjm
  have h1' : (#{c ∈ S | G.Adj v (j, c)} : ℝ) ≤ deg G v j := by exact_mod_cast h1
  have h2' : (#{c ∈ T | G.Adj v (m, c)} : ℝ) ≤ deg G v m := by exact_mod_cast h2
  linarith

omit [DecidableEq κ] in
theorem prs_ge : (#(fr G X u j) : ℝ) / d * (#(fr G X u l) / d - 1) ≤
    (#(prs G X u j l) : ℝ) / d ^ 2 := pairs_ge h _ _ j l

/-- **The conditions on the singles of row `j`.** -/
theorem singles (hjl : j ≠ l) : Singles (sg G D X u j) (fun _ ↦ 1 / (d : ℝ)) (tt G d X u j l)
    (SS G d D X u j l) (PP G d X u j l) ((#(fr G X u j) : ℝ) / d) ((#(fr G X u l) : ℝ) / d)
    ((#(prs G X u j l) : ℝ) / d ^ 2) := by
  have hd := h.d_pos
  have ht0 (c) : 0 ≤ tt G d X u j l c := by unfold tt; positivity
  have htn (c) : tt G d X u j l c ≤ nb G d (j, c) l := by
    unfold tt nb
    refine div_le_div_of_nonneg_right ?_ hd.le
    exact_mod_cast card_le_card (filter_subset_filter _ (subset_univ (fr G X u l)))
  have ht1 (c) : tt G d X u j l c ≤ 1 := (htn c).trans (nb_le_one h _ _)
  have hty (c) : tt G d X u j l c ≤ (#(fr G X u l) : ℝ) / d := by
    unfold tt
    refine div_le_div_of_nonneg_right ?_ hd.le
    exact_mod_cast card_le_card (filter_subset _ _)
  have hS0 (c) : 0 ≤ SS G d D X u j l c :=
    add_nonneg (charge_nonneg L1_nonneg _) (charge_nonneg ext_nonneg _)
  have hM : 0 ≤ (#(prs G X u j l) : ℝ) / d ^ 2 := by positivity
  -- a single with the blocker `m ≠ l`
  have key (c m) (hmD : m ∉ D) (hm : bl G X (j, c) = {m}) (hml : m ≠ l) :
      1 + tt G d X u j l c - SS G d D X u j l c ≤ (#(comp G X u (j, c) m) : ℝ) / d := by
    have hmj : m ≠ j := fun e ↦ h.self_notMem X (j, c) (by rw [hm, e]; simp)
    have h1 := free_two' (X := X) h hmD u (j, c)
    have h2 := nb_add_le h (j, c) hml
    have h3 : SS G d D X u j l c = L1 G d D X m + nb G d u m := by
      simp [SS, charge, hm, ext, hmj, hml]
    have h4 : ({z | bl G X (m, z) = ∅ ∧ ¬ G.Adj u (m, z) ∧ ¬ G.Adj (j, c) (m, z)} : Finset κ) =
        comp G X u (j, c) m := by
      ext z; simp [comp, fr, and_assoc]
    rw [h4] at h1
    linarith [htn c]
  refine ⟨fun _ _ ↦ by positivity, fun c _ ↦ ht0 c, fun c _ ↦ ht1 c, fun c _ ↦ hty c,
    fun c _ ↦ hS0 c, fun c hc ↦ ?_, fun c hc ↦ ?_, fun c hc ↦ ?_, ?_⟩
  · obtain ⟨m, -, hm⟩ := (mem_filter.1 hc).2.2
    rw [PP_eq hm]
    split_ifs <;> positivity
  · obtain ⟨m, hmD, hm⟩ := (mem_filter.1 hc).2.2
    rw [PP_eq hm]
    have h5 := comp_mass (G := G) (d := d) (X := X) (u := u) (j := j) (l := l) c
    split_ifs with hml
    · have h6 := prs_ge (X := X) (u := u) (j := l) (l := j) h
      rw [card_prs_swap] at h6
      rw [mul_div_assoc, h5]
      have a1 := ht0 c
      have a2 := ht1 c
      have a3 := hty c
      have a4 := hS0 c
      generalize tt G d X u j l c = t at *
      generalize SS G d D X u j l c = S at *
      generalize (#(prs G X u j l) : ℝ) / d ^ 2 = M at *
      have hx : 0 ≤ (#(fr G X u j) : ℝ) / d := by positivity
      generalize (#(fr G X u j) : ℝ) / d = x at *
      generalize (#(fr G X u l) : ℝ) / d = y at *
      have b1 : (y - t) * (x + t - S) ≤ (y - t) * (2 + (x - 1)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have b2 : (y - t) * (x - 1) ≤ M := by
        rcases le_total x 1 with hx1 | hx1
        · exact (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)).trans hM
        · exact (mul_le_mul_of_nonneg_right (by linarith) (by linarith)).trans h6
      linarith
    · have hmj : m ≠ j := fun e ↦ h.self_notMem X (j, c) (by rw [hm, e]; simp)
      have h6 := key c m hmD hm hml
      have h7 : (#(comp G X u (j, c) l) : ℝ) * (#(comp G X u (j, c) m) - d + #(fr G X u j)) ≤
          #(comps G X u (j, c) l m) + #(prs G X u j l) := by
        have e1 : (#(comps G X u (j, c) l m) : ℝ) = _ := card_product_filter _ _ _ _
        have e2 : (#(prs G X u l j) : ℝ) = _ := card_product_filter _ _ _ _
        rw [card_prs_swap, e1, e2]
        calc
          _ = ∑ z ∈ comp G X u (j, c) l,
              ((#(comp G X u (j, c) m) : ℝ) - d + #(fr G X u j)) := by
            rw [sum_const, nsmul_eq_mul]
          _ ≤ ∑ z ∈ comp G X u (j, c) l,
              ((#{e ∈ comp G X u (j, c) m | ¬ G.Adj (l, z) (m, e)} : ℝ) +
                #{e ∈ fr G X u j | ¬ G.Adj (l, z) (j, e)}) := by
            refine sum_le_sum fun z _ ↦ ?_
            rw [card_split, card_split]
            linarith [two_rows h (l, z) (comp G X u (j, c) m) (fr G X u j) hmj]
          _ ≤ _ := by
            rw [sum_add_distrib]
            refine add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
              fun _ _ _ ↦ Nat.cast_nonneg _)
      have h8 : (#(comp G X u (j, c) l) : ℝ) / d *
          ((#(comp G X u (j, c) m) : ℝ) / d - 1 + (#(fr G X u j) : ℝ) / d) ≤
            (#(comps G X u (j, c) l m) : ℝ) / d ^ 2 + (#(prs G X u j l) : ℝ) / d ^ 2 := by
        rw [← add_div, le_div_iff₀ (by positivity)]
        refine le_trans (le_of_eq ?_) h7
        field_simp
      refine le_trans ?_ h8
      rw [h5]
      exact mul_le_mul_of_nonneg_left (by linarith) (by linarith [hty c])
  · obtain ⟨m, hmD, hm⟩ := (mem_filter.1 hc).2.2
    rw [PP_eq hm]
    have h5 := comp_mass (G := G) (d := d) (X := X) (u := u) (j := j) (l := l) c
    rw [← h5]
    split_ifs with hml
    · refine ⟨2, zero_le_two, by linarith [ht1 c, hS0 c], ?_⟩
      rw [mul_div_assoc]
      linarith
    · refine ⟨_, by positivity, key c m hmD hm hml, ?_⟩
      rw [comps, card_swap]
      exact pairs_ge h _ _ m l
  · have e1 : ∑ c ∈ sg G D X u j, 1 / (d : ℝ) * tt G d X u j l c =
        (∑ z ∈ fr G X u l, (#{c ∈ sg G D X u j | G.Adj (l, z) (j, c)} : ℝ)) / d ^ 2 := by
      simp only [tt, card_filter, Nat.cast_sum, sum_div, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun z _ ↦ sum_congr rfl fun c _ ↦ ?_
      by_cases e : G.Adj (j, c) (l, z)
      · simp only [e, e.symm, ite_true, Nat.cast_one]; ring
      · have e' : ¬ G.Adj (l, z) (j, c) := fun e' ↦ e e'.symm
        simp [e, e']
    have e2 : (#(prs G X u l j) : ℝ) = _ := card_product_filter _ _ _ _
    rw [e1, card_prs_swap, e2, div_le_iff₀ (by positivity)]
    calc
      _ ≤ ∑ z ∈ fr G X u l, ((d : ℝ) - #(fr G X u j) +
          #{e ∈ fr G X u j | ¬ G.Adj (l, z) (j, e)}) := by
        refine sum_le_sum fun z _ ↦ ?_
        rw [card_split]
        have hdis : Disjoint (sg G D X u j) (fr G X u j) := by
          refine disjoint_left.2 fun c hc hc' ↦ ?_
          obtain ⟨m, -, hm⟩ := (mem_filter.1 hc).2.2
          rw [(mem_filter.1 hc').2.1] at hm
          exact absurd hm.symm (singleton_nonempty m).ne_empty
        have h1 : #{c ∈ sg G D X u j | G.Adj (l, z) (j, c)} +
            #{c ∈ fr G X u j | G.Adj (l, z) (j, c)} ≤ d := by
          rw [← card_union_of_disjoint (disjoint_filter_filter hdis), ← filter_union]
          exact (card_le_card (filter_subset_filter _ (subset_univ _))).trans (h.deg_le (l, z) j)
        have h1' : (#{c ∈ sg G D X u j | G.Adj (l, z) (j, c)} : ℝ) +
            #{c ∈ fr G X u j | G.Adj (l, z) (j, c)} ≤ d := by exact_mod_cast h1
        linarith
      _ = _ := by
        rw [sum_add_distrib, sum_const, nsmul_eq_mul]
        field_simp

omit h in
theorem card_clear (j : ι) : (#{c | ¬ G.Adj u (j, c)} : ℝ) =
    #(fr G X u j) + #(sg G D X u j) + #(rest G D X u j) := by
  have e (S : Finset κ) : (#S : ℝ) = ∑ c, if c ∈ S then (1 : ℝ) else 0 := by simp
  rw [e, e (fr G X u j), e (sg G D X u j), e (rest G D X u j), ← sum_add_distrib,
    ← sum_add_distrib]
  refine sum_congr rfl fun c _ ↦ ?_
  have h3 : c ∈ fr G X u j → c ∉ sg G D X u j := fun h1 h2 ↦ by
    obtain ⟨m, -, hm⟩ := (mem_filter.1 h2).2.2
    rw [(mem_filter.1 h1).2.1] at hm
    exact absurd hm.symm (singleton_nonempty m).ne_empty
  have h4 : c ∈ fr G X u j → ¬ G.Adj u (j, c) := fun h1 ↦ (mem_filter.1 h1).2.2
  have h5 : c ∈ sg G D X u j → ¬ G.Adj u (j, c) := fun h1 ↦ (mem_filter.1 h1).2.1
  have h6 : c ∈ rest G D X u j ↔ ¬ G.Adj u (j, c) ∧ c ∉ fr G X u j ∧ c ∉ sg G D X u j := by
    simp [rest]
  by_cases h1 : c ∈ fr G X u j
  · simp [h1, h3 h1, h4 h1, h6]
  by_cases h2 : c ∈ sg G D X u j
  · simp [h1, h2, h5 h2, h6]
  by_cases h7 : G.Adj u (j, c) <;> simp [h1, h2, h6, h7]

theorem clear_mass (j : ι) :
    (#(fr G X u j) : ℝ) / d + #(sg G D X u j) / d + #(rest G D X u j) / d = 2 - nb G d u j := by
  have hd := h.d_pos
  rw [← add_div, ← add_div, ← card_clear (G := G) (D := D) (X := X) (u := u) j, nb, deg, card_split, card_univ, h.size]
  push_cast
  field_simp

theorem row_cost (hj : j ∉ D) : (#(sg G D X u j) : ℝ) / d + 2 * (#(rest G D X u j) / d) +
    ∑ c, charge G X (L2 G d D X) (j, c) / d ≤ L3 G d D X j := by
  have hd := h.d_pos
  have e1 : (#(sg G D X u j) : ℝ) / d = ∑ c, (if c ∈ sg G D X u j then (1 : ℝ) else 0) / d := by
    rw [← sum_div, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_one]
  have e2 : (#(rest G D X u j) : ℝ) / d =
      ∑ c, (if c ∈ rest G D X u j then (1 : ℝ) else 0) / d := by
    rw [← sum_div, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_one]
  rw [L3, row, ite_eq_right hj, e1, e2, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun c _ ↦ ?_
  rw [mul_div_assoc', ← add_div, ← add_div]
  refine div_le_div_of_nonneg_right (add_le_add ?_ le_rfl) hd.le
  have h1 := bad_nonneg (G := G) (X := X) (j, c)
  have h2 := hit_nonneg (G := G) (D := D) (X := X) (j, c)
  by_cases h3 : c ∈ sg G D X u j
  · have h4 : c ∉ rest G D X u j := fun e ↦ (mem_filter.1 e).2.2.2 h3
    obtain ⟨m, -, hm⟩ := (mem_filter.1 h3).2.2
    have := one_le_bad (G := G) (X := X) (u := (j, c)) (by rw [hm]; simp)
    rw [ite_eq_left h3, ite_eq_right h4]
    linarith
  rw [ite_eq_right h3]
  by_cases h4 : c ∈ rest G D X u j
  swap
  · rw [ite_eq_right h4]; linarith
  rw [ite_eq_left h4]
  obtain ⟨h5, h6, h7⟩ := (mem_filter.1 h4).2
  have h8 : bl G X (j, c) ≠ ∅ := fun e ↦ h6 (mem_filter.2 ⟨mem_univ c, e, h5⟩)
  have h9 := one_le_bad h8
  by_cases hD : Disjoint (bl G X (j, c)) D
  swap
  · rw [hit_eq_one hD]; linarith
  have : 2 ≤ #(bl G X (j, c)) := by
    by_contra hc
    have h10 := card_pos.2 (ne_empty_iff_nonempty.1 h8)
    obtain ⟨m, hm⟩ := card_eq_one.1 (by omega : #(bl G X (j, c)) = 1)
    refine h7 (mem_filter.2 ⟨mem_univ c, h5, m, ?_, hm⟩)
    rwa [hm, disjoint_singleton_left] at hD
  have : (2 : ℝ) ≤ bad G X (j, c) := by unfold bad; exact_mod_cast this
  linarith

omit [DecidableEq κ] in
/-- The costs of the singles in both rows. -/
theorem single_costs (hjl : j ≠ l) :
    ∑ c ∈ sg G D X u j, 1 / (d : ℝ) * SS G d D X u j l c +
      ∑ c ∈ sg G D X u l, 1 / (d : ℝ) * SS G d D X u l j c ≤
    (∑ c, charge G X (L2 G d D X) (j, c) / d + ∑ c, charge G X (L2 G d D X) (l, c) / d) +
      (1 - nb G d u j - nb G d u l) := by
  have hd := h.d_pos
  have one (j l : ι) : ∑ c ∈ sg G D X u j, 1 / (d : ℝ) * SS G d D X u j l c ≤
      ∑ c, charge G X (L2 G d D X) (j, c) / d +
        ∑ m, ext G d u j l m * nb G d (m, X m) j := by
    rw [← sum_blockers (ext G d u j l) j, ← sum_add_distrib]
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun c _ _ ↦ mul_nonneg (by positivity)
      (add_nonneg (charge_nonneg L1_nonneg _) (charge_nonneg ext_nonneg _))).trans
        (sum_le_sum fun c _ ↦ ?_)
    rw [← add_div, one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right (add_le_add (charge_mono L1_le_L2 _) le_rfl) hd.le
  have h1 := one j l
  have h2 := one l j
  have h3 : ext G d u l j = ext G d u j l := by
    funext m; simp only [ext, or_comm]
  rw [h3] at h2
  have h4 : ∑ m, ext G d u j l m * nb G d (m, X m) j + ∑ m, ext G d u j l m * nb G d (m, X m) l ≤
      1 - nb G d u j - nb G d u l := by
    rw [← sum_add_distrib]
    calc
      _ ≤ ∑ m, ext G d u j l m := sum_le_sum fun m _ ↦ by
        rw [← mul_add]
        exact mul_le_of_le_one_right (ext_nonneg m) (nb_add_le h _ hjl)
      _ = ∑ m, nb G d u m - ∑ m ∈ {j, l}, nb G d u m := by
        have e : ∑ m ∈ {j, l}, nb G d u m = ∑ m, if m ∈ ({j, l} : Finset ι) then nb G d u m else 0 := by
          rw [sum_ite_mem, univ_inter]
        rw [e, ← sum_sub_distrib]
        refine sum_congr rfl fun m _ ↦ ?_
        simp only [ext, mem_insert, mem_singleton]
        split_ifs <;> ring
      _ ≤ _ := by
        rw [sum_pair hjl]
        linarith [sum_nb_le h u]
  linarith

/-- **Two blockers**: enough pairs and completions. -/
theorem pair_count (hj : j ∉ D) (hl : l ∉ D) (hjl : j ≠ l) :
    2 - L3 G d D X j - L3 G d D X l ≤ pairWeight G d u j l *
      (2 * ((#(prs G X u j l) : ℝ) / d ^ 2) + (∑ c ∈ sg G D X u j, 1 / (d : ℝ) * PP G d X u j l c +
        ∑ c ∈ sg G D X u l, 1 / (d : ℝ) * PP G d X u l j c)) := by
  have hd := h.d_pos
  have hs1 := nb_add_le h u hjl
  have h0j := nb_nonneg (G := G) (d := d) u j
  have h0l := nb_nonneg (G := G) (d := d) u l
  have hI := singles (D := D) (X := X) (u := u) h hjl
  have hJ := singles (D := D) (X := X) (u := u) h hjl.symm
  rw [← card_prs_swap (j := j) (l := l)] at hJ
  have hm2 := prs_ge (X := X) (u := u) (j := l) (l := j) h
  rw [← card_prs_swap (j := j) (l := l)] at hm2
  have cj := clear_mass (D := D) (X := X) (u := u) h j
  have cl := clear_mass (D := D) (X := X) (u := u) h l
  have rj := row_cost (X := X) (u := u) h hj
  have rl := row_cost (X := X) (u := u) h hl
  have hΛ (j : ι) : 0 ≤ ∑ c, charge G X (L2 G d D X) (j, c) / d :=
    sum_nonneg fun c _ ↦ div_nonneg (charge_nonneg L2_nonneg _) hd.le
  have hr (j : ι) : 0 ≤ (#(rest G D X u j) : ℝ) / d := by positivity
  have w (j : ι) : ∑ c ∈ sg G D X u j, 1 / (d : ℝ) = (#(sg G D X u j) : ℝ) / d := by
    rw [sum_const, nsmul_eq_mul, mul_one_div]
  have main := pair_scalar (s := 1 - nb G d u j - nb G d u l)
    (B := (#(rest G D X u j) : ℝ) / d + #(rest G D X u l) / d) hI hJ (by positivity)
    (by positivity) (by linarith) (by linarith) (add_nonneg (hr j) (hr l))
    (add_nonneg (hΛ j) (hΛ l)) (by positivity) (prs_ge h) hm2
    (by rw [w]; linarith [hr j]) (by rw [w]; linarith [hr l]) (by rw [w, w]; linarith)
    (single_costs h hjl)
  have hW : 0 < 2 - nb G d u j - nb G d u l := by linarith
  rw [pairWeight, div_mul_eq_mul_div, le_div_iff₀ hW]
  refine le_trans ?_ (main.trans (le_of_eq (by ring)))
  rw [mul_comm, show 1 + (1 - nb G d u j - nb G d u l) = 2 - nb G d u j - nb G d u l by ring]
  exact mul_le_mul_of_nonneg_left (by linarith) hW.le

end

end

end MoreTransversals
