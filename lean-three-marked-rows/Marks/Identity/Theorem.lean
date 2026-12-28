import Marks.Identity.Value
import Marks.Identity.Hosts0
import Marks.Identity.Hosts1
import Marks.Identity.Hosts2
import Marks.Identity.Hosts3
import Marks.Identity.Hosts4

/-!
# Theorem 1.2

A certificate for `F ≥ 2` on the half-row matchings with eight rows, with 19 terms, cost at most eight
and at most three factors in each term.
-/

open Finset

namespace Marks.Identity

/-- Conditions on the data of a term. -/
def Tm.ok (T : Tm) : Bool :=
  let k := T.rows.length
  T.marks.all (· < k) && T.links.all (fun a ↦ a.1 < a.2 && a.2 < k && T.rows.getD a.1 0 != T.rows.getD a.2 0) &&
    T.rows.all (· < 8) && T.later == tri k T.cls && k + T.marks.length ≤ 8 && T.marks.length ≤ 3 && 0 < T.w

lemma terms_ok : ∀ T ∈ terms, T.ok = true := by decide +kernel

/-- The terms are different. -/
lemma terms_nodup : terms.length = 19 ∧ (terms.map fun T ↦ (T.rows, T.links, T.marks)).Nodup := by
  decide +kernel

/-- The number of positions is positive. -/
lemma terms_pos : ∀ T ∈ terms, 0 < T.rows.length := by decide +kernel

/-- The term with the given rows of the positions, conflicts and marked positions. -/
def Tm.term (T : Tm) (h : 0 < T.rows.length) : Term 8 where
  k := T.rows.length
  row i := Fin.ofNat 8 T.rows[i]
  pattern := univ.filter fun a ↦ (a.1.val, a.2.val) ∈ T.links
  t := T.marks.length
  mark l := ⟨T.marks[l] % T.rows.length, Nat.mod_lt _ h⟩

/-- The coefficient of a term. -/
noncomputable def Tm.coeff (T : Tm) (h : 0 < T.rows.length) : ℝ :=
  T.w * 2 ^ T.rows.length * (8).factorial / ((8 - #(univ.image (T.term h).row)).factorial * den)

lemma getD_eq {l : List ℕ} (i : Fin l.length) (d : ℕ) : l.getD i d = l[i] := getD_lt i.isLt

section
variable {S : Sys 8 Bool} {g : Port ≃ Port} {h : Host}

lemma host_free (hh : h.ok = true) (q : Port) :
    h.free.testBit (code q) = (h.mate.getD (code q) 17 == 16) := by
  simp only [Host.ok, Bool.and_eq_true] at hh
  simpa using List.all_eq_true.mp hh.1.2 q (ports_mem q)

lemma count_eq (hS : S.HalfMatching) (hg : Rows g) (hh : h.ok = true) (hm : h.mate ∈ allTypes)
    (hR : ∀ x y, S.edge (g x) (g y) ↔ adj h.mate x y = true) {T : Tm} (hT : T.ok = true)
    (h0 : 0 < T.rows.length) :
    T.coeff h0 * S.val (T.term h0) = T.w * count h T / den := by
  simp only [Tm.ok, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hT
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, -⟩, -⟩, -⟩ := hT
  have htab : tabOK h.mate h.tab = true := by
    simp only [Host.ok, Bool.and_eq_true] at hh; exact hh.1.1
  let c : ℕ → ℕ := fun i ↦ cond (T.marks.contains i) h.free 65535
  have hrow (i : Fin T.rows.length) : ((T.term h0).row i).val = T.rows[i] :=
    Nat.mod_eq_of_lt (h3 _ (List.getElem_mem _))
  have hv := val_eq hS hg hR (T.term h0) (fun i q ↦ (c i).testBit (code q)) T.cls ?_ ?_
  · have hc : count h T = W h.mate T.rows.length (fun i q ↦ (c i).testBit (code q)) T.cls := by
      rw [count, h4, go_eq htab]
    rw [hv, hc, Tm.coeff]
    have e1 : ((8 - #(univ.image (T.term h0).row)).factorial : ℝ) ≠ 0 := by
      exact_mod_cast Nat.factorial_ne_zero _
    have e2 : ((8).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    have e3 : (den : ℝ) ≠ 0 := by norm_num [den]
    have e4 : (2 : ℝ) ^ T.rows.length ≠ 0 := by positivity
    change _ * (_ / 2 ^ T.rows.length / _) = _
    generalize ((8).factorial : ℝ) = a at *
    field_simp
    rfl
  · intro i q
    have hmark : (∃ l, (T.term h0).mark l = i) ↔ T.marks.contains i.val = true := by
      rw [List.contains_iff_mem]
      constructor
      · rintro ⟨l, rfl⟩
        have hl : T.marks[l.val]'l.isLt ∈ T.marks := List.getElem_mem _
        have e : ((T.term h0).mark l).val = T.marks[l.val]'l.isLt := Nat.mod_eq_of_lt (h1 _ hl)
        rw [e]; exact hl
      · intro hi
        obtain ⟨l, hl, e⟩ := List.mem_iff_getElem.mp hi
        exact ⟨⟨l, hl⟩, Fin.ext ((Nat.mod_eq_of_lt (h1 _ (List.getElem_mem hl))).trans e)⟩
    have hfull : (65535).testBit (code q) = true := by revert q; decide +kernel
    have hfree : h.free.testBit (code q) = true ↔ ∀ y, ¬ S.edge (g q) y := by
      rw [host_free hh, beq_iff_eq]
      have h17 := allTypes_known _ hm q
      have hle : h.mate.getD (code q) 17 ≤ 16 := by
        have : ∀ t ∈ allTypes, ∀ x : Port, t.getD (code x) 17 ≤ 16 := by decide +kernel
        exact this _ hm q
      constructor
      · intro e y hy
        obtain ⟨y, rfl⟩ := g.surjective y
        rw [hR, adj, beq_iff_eq, e] at hy
        have := code_lt y; omega
      · intro hn
        by_contra e
        have hlt : h.mate.getD (code q) 17 < 16 := by omega
        refine hn (g (port _ hlt)) ((hR _ _).mpr ?_)
        rw [adj, code_port, beq_self_eq_true]
    rw [hmark]
    simp only [c]
    cases T.marks.contains i.val
    · simp [hfull]
    · simpa using hfree
  · intro i j hij
    have hp : (i, j) ∈ (T.term h0).pattern ↔ (i.val, j.val) ∈ T.links :=
      mem_filter.trans (and_iff_right (mem_univ _))
    have hr : (T.term h0).row i = (T.term h0).row j ↔ T.rows.getD i 0 = T.rows.getD j 0 := by
      have e (i : Fin T.rows.length) : T.rows.getD i 0 = ((T.term h0).row i).val :=
        (getD_eq i 0).trans (hrow i).symm
      rw [Fin.ext_iff]
      exact iff_of_eq (congrArg₂ (· = ·) (e i) (e j)).symm
    rw [hp, Ne, hr, Tm.cls]
    by_cases a : T.rows.getD i 0 = T.rows.getD j 0
    · exact .inl ⟨a, ite_eq_left a, fun h ↦ (h2 _ h).2 a⟩
    · by_cases b : (i.val, j.val) ∈ T.links
      · exact .inr (.inr ⟨a, by rw [ite_eq_right a, ite_eq_left b], b⟩)
      · exact .inr (.inl ⟨a, by rw [ite_eq_right a, ite_eq_right b], b⟩)

lemma full_eq (hS : S.HalfMatching) (hg : Rows g) (hh : h.ok = true)
    (hR : ∀ x y, S.edge (g x) (g y) ↔ adj h.mate x y = true) : S.F = full h := by
  have htab : tabOK h.mate h.tab = true := by
    simp only [Host.ok, Bool.and_eq_true] at hh; exact hh.1.1
  have h1 : full h = W h.mate 8 (fun i q ↦ (3 <<< (2 * i)).testBit (code q)) fun _ _ ↦ 1 :=
    go_eq htab 8 (fun i ↦ 3 <<< (2 * i)) fun _ _ ↦ 1
  have h2 : ∀ i : Fin 8, ∀ q : Port, (3 <<< (2 * i.val)).testBit (code q) = (q.1.val == i.val) := by
    decide +kernel
  rw [F_eq hS hg hR, h1]
  refine congrArg Nat.cast ?_
  unfold W
  refine congrArg card (filter_congr fun x _ ↦ and_congr (forall_congr' fun i ↦ ?_) Iff.rfl)
  exact iff_of_eq (congrArg (· = true) (h2 i (x i)).symm)

lemma total_eq (h : Host) (l : List Tm) : total h l = (l.map fun T ↦ T.w * count h T).sum := by
  induction l with
  | nil => rfl
  | cons T l ih => rw [total, ih]; rfl

end

lemma hosts_ok : ∀ h ∈ hosts, h.ok = true := by
  intro h hh
  simp only [hosts, List.mem_append] at hh
  rcases hh with (((hh | hh) | hh) | hh) | hh
  exacts [List.all_eq_true.mp hosts0_ok h hh, List.all_eq_true.mp hosts1_ok h hh,
    List.all_eq_true.mp hosts2_ok h hh, List.all_eq_true.mp hosts3_ok h hh,
    List.all_eq_true.mp hosts4_ok h hh]

/-- The identity for all half-row matchings with eight rows. -/
theorem identity (S : Sys 8 Bool) (hS : S.HalfMatching) :
    S.F - 2 = ∑ i : Fin terms.length, terms[i].coeff (terms_pos _ (List.getElem_mem _)) *
      S.val (terms[i].term (terms_pos _ (List.getElem_mem _))) := by
  obtain ⟨g, hg, t, ht, hR⟩ := classify (matching_edge hS)
  obtain ⟨h, hh, rfl⟩ := List.mem_map.mp ht
  have ok := hosts_ok h hh
  rw [full_eq hS hg ok hR]
  refine Eq.trans ?_ (sum_congr rfl fun i _ ↦
    (count_eq hS hg ok ht hR (terms_ok _ (List.getElem_mem i.isLt)) _).symm)
  have h1 : den * full h = 2 * den + total h terms := by
    simp only [Host.ok, Bool.and_eq_true] at ok
    exact Nat.eq_of_beq_eq_true ok.2
  have h2 : (total h terms : ℝ) = ∑ i : Fin terms.length, (terms[i].w * count h terms[i] : ℝ) := by
    rw [total_eq, ← Fin.sum_univ_fun_getElem]
    push_cast
    rfl
  have h3 : (den : ℝ) ≠ 0 := by norm_num [den]
  have h4 : (den : ℝ) * full h = 2 * den + total h terms := by exact_mod_cast h1
  rw [← sum_div]
  refine Eq.trans ?_ (congrArg (· / (den : ℝ)) h2)
  rw [eq_div_iff h3]
  linarith

/-- The certificate of Theorem 1.2. -/
noncomputable def certificate : Certificate 8 2 where
  ι := Fin terms.length
  a i := terms[i].coeff (terms_pos _ (List.getElem_mem _))
  pos i := by unfold Tm.coeff; positivity
  term i := terms[i].term (terms_pos _ (List.getElem_mem _))
  cost i := by
    have := terms_ok _ (List.getElem_mem i.isLt)
    simp only [Tm.ok, Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.1.1.2
  eq := identity

/-- **Theorem 1.2.** For eight rows there is a certificate for `F ≥ 2` on the half-row matchings with 19
terms, all with positive coefficients, and at most three factors in each term. -/
theorem nineteen_terms : ∃ C : Certificate 8 2, Nonempty (C.ι ≃ Fin 19) ∧ (∀ i, 0 < C.a i) ∧
    ∀ i, (C.term i).t ≤ 3 := by
  refine ⟨certificate, ⟨Equiv.refl _⟩, fun i ↦ ?_, fun i ↦ ?_⟩
  · have := terms_ok _ (List.getElem_mem i.isLt)
    simp only [Tm.ok, Bool.and_eq_true, decide_eq_true_eq] at this
    have hw : (0 : ℝ) < (terms[i.val]'i.isLt).w := by exact_mod_cast this.2
    have hd : (0 : ℝ) < den := by norm_num [den]
    exact div_pos (mul_pos (mul_pos hw (by positivity)) (by positivity)) (mul_pos (by positivity) hd)
  · have := terms_ok _ (List.getElem_mem i.isLt)
    simp only [Tm.ok, Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.1.2

end Marks.Identity
