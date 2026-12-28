import Helpers.RootB

/-!
# Two blockers after removing labels

The released count `pair_count` for a root with the blockers `j` and `l`, when some free labels,
some singles and some completions are removed.
-/

namespace Helpers

open Finset Function
open ConstantTen (Closed deg bl mem_bl bl_eq_empty)
open MoreTransversals

noncomputable section

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {G : SimpleGraph (ι × κ)} [DecidableRel G.Adj] {d : ℕ} {D : Finset ι} {X : ι → κ}
  {F : Finset (ι → κ)} {j l m : ι} {u : ι × κ}

/-- The labels of `T` in row `l` that are not adjacent to `v`. -/
def off (G : SimpleGraph (ι × κ)) [DecidableRel G.Adj] (T : Finset κ) (v : ι × κ) (l : ι) :
    Finset κ := {z ∈ T | ¬ G.Adj v (l, z)}

/-- Pairs without an edge. -/
def duo (G : SimpleGraph (ι × κ)) [DecidableRel G.Adj] (S T : Finset κ) (j l : ι) :
    Finset (κ × κ) := {p ∈ S ×ˢ T | ¬ G.Adj (j, p.1) (l, p.2)}

variable (G d D X u)

def lost (C : κ → ι → Finset κ) (j l : ι) (c : κ) : ℝ :=
  ∑ m, if bl G X (j, c) = {m} ∧ m ≠ l then ((#(comp G X u (j, c) m) : ℝ) - #(C c m)) / d else 0

def fill (C : κ → ι → Finset κ) (T : Finset κ) (j l : ι) (c : κ) : ℝ :=
  ∑ m, if bl G X (j, c) = {m} then (if m = l then 2 * (#(off G T (j, c) l) : ℝ) / d else
    (#(duo G (off G T (j, c) l) (C c m) l m) : ℝ) / d ^ 2) else 0

variable {G d D X u}

omit [DecidableEq κ] in
theorem lost_eq {C : κ → ι → Finset κ} {c : κ} (hm : bl G X (j, c) = {m}) :
    lost G d X u C j l c =
      if m ≠ l then ((#(comp G X u (j, c) m) : ℝ) - #(C c m)) / d else 0 := by
  unfold lost
  rw [sum_eq_single m]
  · simp [hm]
  · intro m' _ hm'
    rw [ite_eq_right]
    rintro ⟨e, -⟩
    rw [hm, singleton_inj] at e
    exact hm' e.symm
  · simp

omit [Fintype κ] [DecidableEq κ] in
theorem fill_eq {C : κ → ι → Finset κ} {T : Finset κ} {c : κ} (hm : bl G X (j, c) = {m}) :
    fill G d X C T j l c = if m = l then 2 * (#(off G T (j, c) l) : ℝ) / d else
      (#(duo G (off G T (j, c) l) (C c m) l m) : ℝ) / d ^ 2 := by
  unfold fill
  rw [sum_eq_single m]
  · rw [ite_eq_left hm]
  · intro m' _ hm'
    rw [ite_eq_right]
    intro e
    rw [hm, singleton_inj] at e
    exact hm' e.symm
  · simp

variable (h : Closed G d F)
include h

omit [DecidableEq κ] in
theorem singles_drop (hjl : j ≠ l) {S T I : Finset κ} {C : κ → ι → Finset κ}
    (hS : S ⊆ fr G X u j) (hT : T ⊆ fr G X u l) (hI : I ⊆ sg G D X u j)
    (hC : ∀ c m, C c m ⊆ comp G X u (j, c) m) :
    Singles I (fun _ ↦ 1 / (d : ℝ)) (fun c ↦ (#{z ∈ T | G.Adj (j, c) (l, z)} : ℝ) / d)
      (fun c ↦ SS G d D X u j l c + lost G d X u C j l c) (fill G d X C T j l)
      ((#S : ℝ) / d) ((#T : ℝ) / d) ((#(duo G S T j l) : ℝ) / d ^ 2) := by
  have hd := h.d_pos
  have ht0 (c) : 0 ≤ (#{z ∈ T | G.Adj (j, c) (l, z)} : ℝ) / d := by positivity
  have htn (c) : (#{z ∈ T | G.Adj (j, c) (l, z)} : ℝ) / d ≤ nb G d (j, c) l := by
    unfold nb
    refine div_le_div_of_nonneg_right ?_ hd.le
    exact_mod_cast card_le_card (filter_subset_filter _ (subset_univ T))
  have ht1 (c) := (htn c).trans (nb_le_one h _ _)
  have hty (c) : (#{z ∈ T | G.Adj (j, c) (l, z)} : ℝ) / d ≤ (#T : ℝ) / d := by
    refine div_le_div_of_nonneg_right ?_ hd.le
    exact_mod_cast card_le_card (filter_subset _ _)
  have hl0 (c) : 0 ≤ lost G d X u C j l c := sum_nonneg fun m _ ↦ by
    split_ifs
    · refine div_nonneg (sub_nonneg.2 ?_) hd.le
      exact_mod_cast card_le_card (hC c m)
    · rfl
  have hS1 (c) : 0 ≤ SS G d D X u j l c :=
    add_nonneg (charge_nonneg L1_nonneg _) (charge_nonneg ext_nonneg _)
  have hS0 (c) : 0 ≤ SS G d D X u j l c + lost G d X u C j l c := add_nonneg (hS1 c) (hl0 c)
  have hM : 0 ≤ (#(duo G S T j l) : ℝ) / d ^ 2 := by positivity
  have hoff (c) : (#(off G T (j, c) l) : ℝ) / d =
      (#T : ℝ) / d - (#{z ∈ T | G.Adj (j, c) (l, z)} : ℝ) / d := by
    rw [off, card_split, sub_div]
  have swap : #(duo G S T j l) = #(duo G T S l j) := card_swap _ _ _ _
  have key (c m) (hmD : m ∉ D) (hm : bl G X (j, c) = {m}) (hml : m ≠ l) :
      1 + (#{z ∈ T | G.Adj (j, c) (l, z)} : ℝ) / d - (SS G d D X u j l c + lost G d X u C j l c) ≤
        (#(C c m) : ℝ) / d := by
    have hmj : m ≠ j := fun e ↦ h.self_notMem X (j, c) (by rw [hm, e]; simp)
    have h1 := free_two' (X := X) h hmD u (j, c)
    have h2 := nb_add_le h (j, c) hml
    have h3 : SS G d D X u j l c = L1 G d D X m + nb G d u m := by
      simp [SS, charge, hm, MoreTransversals.ext, hmj, hml]
    have h4 : ({z | bl G X (m, z) = ∅ ∧ ¬ G.Adj u (m, z) ∧ ¬ G.Adj (j, c) (m, z)} : Finset κ) =
        comp G X u (j, c) m := by
      ext z; simp [MoreTransversals.comp, fr, and_assoc]
    rw [h4] at h1
    rw [lost_eq hm, ite_eq_left hml, sub_div]
    linarith [htn c]
  refine ⟨fun _ _ ↦ by positivity, fun c _ ↦ ht0 c, fun c _ ↦ ht1 c, fun c _ ↦ hty c,
    fun c _ ↦ hS0 c, fun c hc ↦ ?_, fun c hc ↦ ?_, fun c hc ↦ ?_, ?_⟩
  · obtain ⟨m, -, hm⟩ := (mem_filter.1 (hI hc)).2.2
    rw [fill_eq hm]
    split_ifs <;> positivity
  · obtain ⟨m, hmD, hm⟩ := (mem_filter.1 (hI hc)).2.2
    rw [fill_eq hm]
    have h5 := hoff c
    split_ifs with hml
    · have h6 : (#T : ℝ) / d * (#S / d - 1) ≤ (#(duo G S T j l) : ℝ) / d ^ 2 := by
        rw [swap]; exact pairs_ge h _ _ l j
      rw [mul_div_assoc, h5]
      have a1 := ht0 c
      have a2 := ht1 c
      have a3 := hty c
      have a4 := hS0 c
      generalize (#{z ∈ T | G.Adj (j, c) (l, z)} : ℝ) / d = t at *
      generalize SS G d D X u j l c + lost G d X u C j l c = S' at *
      generalize (#(duo G S T j l) : ℝ) / d ^ 2 = M at *
      have hx : 0 ≤ (#S : ℝ) / d := by positivity
      generalize (#S : ℝ) / d = x at *
      generalize (#T : ℝ) / d = y at *
      have b1 : (y - t) * (x + t - S') ≤ (y - t) * (2 + (x - 1)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have b2 : (y - t) * (x - 1) ≤ M := by
        rcases le_total x 1 with hx1 | hx1
        · exact (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)).trans hM
        · exact (mul_le_mul_of_nonneg_right (by linarith) (by linarith)).trans h6
      linarith
    · have hmj : m ≠ j := fun e ↦ h.self_notMem X (j, c) (by rw [hm, e]; simp)
      have h6 := key c m hmD hm hml
      have h7 : (#(off G T (j, c) l) : ℝ) * (#(C c m) - d + #S) ≤
          #(duo G (off G T (j, c) l) (C c m) l m) + #(duo G S T j l) := by
        have e1 : (#(duo G (off G T (j, c) l) (C c m) l m) : ℝ) = _ := card_product_filter _ _ _ _
        have e2 : (#(duo G T S l j) : ℝ) = _ := card_product_filter _ _ _ _
        rw [swap, e1, e2]
        calc
          _ = ∑ z ∈ off G T (j, c) l, ((#(C c m) : ℝ) - d + #S) := by
            rw [sum_const, nsmul_eq_mul]
          _ ≤ ∑ z ∈ off G T (j, c) l, ((#{e ∈ C c m | ¬ G.Adj (l, z) (m, e)} : ℝ) +
                #{e ∈ S | ¬ G.Adj (l, z) (j, e)}) := by
            refine sum_le_sum fun z _ ↦ ?_
            rw [card_split, card_split]
            linarith [two_rows h (l, z) (C c m) S hmj]
          _ ≤ _ := by
            rw [sum_add_distrib]
            refine add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
              fun _ _ _ ↦ Nat.cast_nonneg _)
      have h8 : (#(off G T (j, c) l) : ℝ) / d * ((#(C c m) : ℝ) / d - 1 + (#S : ℝ) / d) ≤
            (#(duo G (off G T (j, c) l) (C c m) l m) : ℝ) / d ^ 2 +
              (#(duo G S T j l) : ℝ) / d ^ 2 := by
        rw [← add_div, le_div_iff₀ (by positivity)]
        refine le_trans (le_of_eq ?_) h7
        field_simp
      refine le_trans ?_ h8
      rw [h5]
      exact mul_le_mul_of_nonneg_left (by linarith) (by linarith [hty c])
  · obtain ⟨m, hmD, hm⟩ := (mem_filter.1 (hI hc)).2.2
    rw [fill_eq hm]
    rw [← hoff c]
    split_ifs with hml
    · refine ⟨2, zero_le_two, by linarith [ht1 c, hS0 c], ?_⟩
      rw [mul_div_assoc]
      linarith
    · refine ⟨_, by positivity, key c m hmD hm hml, ?_⟩
      rw [duo, card_swap]
      exact pairs_ge h _ _ m l
  · have e1 : ∑ c ∈ I, 1 / (d : ℝ) * ((#{z ∈ T | G.Adj (j, c) (l, z)} : ℝ) / d) =
        (∑ z ∈ T, (#{c ∈ I | G.Adj (l, z) (j, c)} : ℝ)) / d ^ 2 := by
      simp only [card_filter, Nat.cast_sum, sum_div, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun z _ ↦ sum_congr rfl fun c _ ↦ ?_
      by_cases e : G.Adj (j, c) (l, z)
      · simp only [e, e.symm, ite_true, Nat.cast_one]; ring
      · have e' : ¬ G.Adj (l, z) (j, c) := fun e' ↦ e e'.symm
        simp [e, e']
    have e2 : (#(duo G T S l j) : ℝ) = _ := card_product_filter _ _ _ _
    rw [e1, swap, e2, div_le_iff₀ (by positivity)]
    calc
      _ ≤ ∑ z ∈ T, ((d : ℝ) - #S + #{e ∈ S | ¬ G.Adj (l, z) (j, e)}) := by
        refine sum_le_sum fun z _ ↦ ?_
        rw [card_split]
        have hdis : Disjoint I S := by
          refine disjoint_left.2 fun c hc hc' ↦ ?_
          obtain ⟨m, -, hm⟩ := (mem_filter.1 (hI hc)).2.2
          rw [(mem_filter.1 (hS hc')).2.1] at hm
          exact absurd hm.symm (singleton_nonempty m).ne_empty
        have h1 : #{c ∈ I | G.Adj (l, z) (j, c)} + #{c ∈ S | G.Adj (l, z) (j, c)} ≤ d := by
          classical
          rw [← card_union_of_disjoint (disjoint_filter_filter hdis), ← filter_union]
          exact (card_le_card (filter_subset_filter _ (subset_univ _))).trans (h.deg_le (l, z) j)
        have h1' : (#{c ∈ I | G.Adj (l, z) (j, c)} : ℝ) + #{c ∈ S | G.Adj (l, z) (j, c)} ≤ d := by
          exact_mod_cast h1
        linarith
      _ = _ := by
        rw [sum_add_distrib, sum_const, nsmul_eq_mul]
        field_simp

/-- **Two blockers after removing labels.** -/
theorem pair_drop (hj : j ∉ D) (hl : l ∉ D) (hjl : j ≠ l) {S T I J : Finset κ}
    {C C' : κ → ι → Finset κ} (hS : S ⊆ fr G X u j) (hT : T ⊆ fr G X u l)
    (hI : I ⊆ sg G D X u j) (hJ : J ⊆ sg G D X u l)
    (hC : ∀ c m, C c m ⊆ comp G X u (j, c) m) (hC' : ∀ c m, C' c m ⊆ comp G X u (l, c) m) :
    2 - L3 G d D X j - L3 G d D X l ≤
      2 * (((#(fr G X u j) : ℝ) - #S) / d + ((#(fr G X u l) : ℝ) - #T) / d) +
      (((#(sg G D X u j) : ℝ) - #I) / d + ((#(sg G D X u l) : ℝ) - #J) / d) +
      (∑ c ∈ I, 1 / (d : ℝ) * lost G d X u C j l c + ∑ c ∈ J, 1 / (d : ℝ) * lost G d X u C' l j c) +
      2 * (2 * ((#(duo G S T j l) : ℝ) / d ^ 2) + (∑ c ∈ I, 1 / (d : ℝ) * fill G d X C T j l c +
        ∑ c ∈ J, 1 / (d : ℝ) * fill G d X C' S l j c)) := by
  have hd := h.d_pos
  have hs1 := nb_add_le h u hjl
  have h0j := nb_nonneg (G := G) (d := d) u j
  have h0l := nb_nonneg (G := G) (d := d) u l
  have hI' := singles_drop (D := D) (X := X) (u := u) h hjl hS hT hI hC
  have hJ' := singles_drop (D := D) (X := X) (u := u) h hjl.symm hT hS hJ hC'
  have swap : #(duo G S T j l) = #(duo G T S l j) := card_swap _ _ _ _
  rw [← swap] at hJ'
  have hm1 : (#S : ℝ) / d * (#T / d - 1) ≤ (#(duo G S T j l) : ℝ) / d ^ 2 := pairs_ge h _ _ j l
  have hm2 : (#T : ℝ) / d * (#S / d - 1) ≤ (#(duo G S T j l) : ℝ) / d ^ 2 := by
    rw [swap]; exact pairs_ge h _ _ l j
  have cj := clear_mass (D := D) (X := X) (u := u) h j
  have cl := clear_mass (D := D) (X := X) (u := u) h l
  have rj := row_cost (X := X) (u := u) h hj
  have rl := row_cost (X := X) (u := u) h hl
  have hΛ (j : ι) : 0 ≤ ∑ c, charge G X (L2 G d D X) (j, c) / d :=
    sum_nonneg fun c _ ↦ div_nonneg (charge_nonneg L2_nonneg _) hd.le
  have hr (j : ι) : 0 ≤ (#(rest G D X u j) : ℝ) / d := by positivity
  have w (I : Finset κ) : ∑ c ∈ I, 1 / (d : ℝ) = (#I : ℝ) / d := by
    rw [sum_const, nsmul_eq_mul, mul_one_div]
  have cost := single_costs (D := D) (X := X) (u := u) h hjl
  have sub {A B : Finset κ} (hAB : A ⊆ B) : 0 ≤ ((#B : ℝ) - #A) / d :=
    div_nonneg (sub_nonneg.2 (by exact_mod_cast card_le_card hAB)) hd.le
  have lost0 {C : κ → ι → Finset κ} {j l : ι} (hC : ∀ c m, C c m ⊆ comp G X u (j, c) m) (c) :
      0 ≤ 1 / (d : ℝ) * lost G d X u C j l c := mul_nonneg (by positivity)
    (sum_nonneg fun m _ ↦ by split_ifs <;> [exact sub (hC c m); rfl])
  have SS0 (j l : ι) (c) : 0 ≤ 1 / (d : ℝ) * SS G d D X u j l c := mul_nonneg (by positivity)
    (add_nonneg (charge_nonneg L1_nonneg _) (charge_nonneg ext_nonneg _))
  have s1 := sum_le_sum_of_subset_of_nonneg hI fun c _ _ ↦ SS0 j l c
  have s2 := sum_le_sum_of_subset_of_nonneg hJ fun c _ _ ↦ SS0 l j c
  have q1 := sum_nonneg fun c (_ : c ∈ I) ↦ lost0 (l := l) hC c
  have q2 := sum_nonneg fun c (_ : c ∈ J) ↦ lost0 (l := j) hC' c
  have z1 := sub hS
  have z2 := sub hT
  have z3 := sub hI
  have z4 := sub hJ
  have b1 := hr j
  have b2 := hr l
  have main := pair_scalar (s := 1 - nb G d u j - nb G d u l)
    (B := (#(rest G D X u j) : ℝ) / d + #(rest G D X u l) / d +
      (((#(fr G X u j) : ℝ) - #S) / d + ((#(fr G X u l) : ℝ) - #T) / d) +
      (((#(sg G D X u j) : ℝ) - #I) / d + ((#(sg G D X u l) : ℝ) - #J) / d))
    (Λ := ∑ c, charge G X (L2 G d D X) (j, c) / d + ∑ c, charge G X (L2 G d D X) (l, c) / d +
      (∑ c ∈ I, 1 / (d : ℝ) * lost G d X u C j l c + ∑ c ∈ J, 1 / (d : ℝ) * lost G d X u C' l j c))
    hI' hJ' (by positivity)
    (by positivity) (by linarith) (by linarith) (by linarith)
    (by linarith [hΛ j, hΛ l]) (by positivity) hm1 hm2
    (by rw [w]; simp only [sub_div] at z1 z3; linarith)
    (by rw [w]; simp only [sub_div] at z2 z4; linarith)
    (by rw [w, w]; simp only [sub_div]; linarith)
    (by simp only [mul_add, sum_add_distrib]; linarith)
  have p1 : 0 ≤ ∑ c ∈ I, 1 / (d : ℝ) * fill G d X C T j l c :=
    sum_nonneg fun c hc ↦ mul_nonneg (hI'.w0 c hc) (hI'.P0 c hc)
  have p2 : 0 ≤ ∑ c ∈ J, 1 / (d : ℝ) * fill G d X C' S l j c :=
    sum_nonneg fun c hc ↦ mul_nonneg (hJ'.w0 c hc) (hJ'.P0 c hc)
  have p3 : 0 ≤ (#(duo G S T j l) : ℝ) / d ^ 2 := by positivity
  have hW : 1 ≤ 1 + (1 - nb G d u j - nb G d u l) := by linarith
  generalize ∑ c ∈ I, 1 / (d : ℝ) * fill G d X C T j l c = P at *
  generalize ∑ c ∈ J, 1 / (d : ℝ) * fill G d X C' S l j c = P' at *
  generalize (#(duo G S T j l) : ℝ) / d ^ 2 = M at *
  by_contra! hc
  simp only [sub_div] at *
  set R := 2 * (2 * M + (P + P')) with hR
  have hR0 : 0 ≤ R := by positivity
  have k : R < (#S : ℝ) / d + #T / d - 1 - (1 - nb G d u j - nb G d u l) -
      ((#(rest G D X u j) : ℝ) / d + #(rest G D X u l) / d +
      ((#(fr G X u j) : ℝ) / d - #S / d + ((#(fr G X u l) : ℝ) / d - #T / d)) +
      ((#(sg G D X u j) : ℝ) / d - #I / d + ((#(sg G D X u l) : ℝ) / d - #J / d))) -
      (∑ c, charge G X (L2 G d D X) (j, c) / d + ∑ c, charge G X (L2 G d D X) (l, c) / d +
      (∑ c ∈ I, 1 / (d : ℝ) * lost G d X u C j l c +
        ∑ c ∈ J, 1 / (d : ℝ) * lost G d X u C' l j c)) := by linarith
  have k2 := mul_le_mul_of_nonneg_right hW (hR0.trans k.le)
  rw [one_mul] at k2
  linarith

end

end Helpers
