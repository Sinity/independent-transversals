import Rigid

/-!
# Six rows: the counts in the case of equality

If every label has its partners in one row, five rows have exactly the count given by the matchings
of links. This gives the deletion counts of all systems in `SixEq.Extremal`.
-/

noncomputable section
namespace SixEq
open Finset Five TwoInequalities Six Six.Arithmetic
open FreeLabel hiding count
open scoped Classical
set_option linter.unusedSectionVars false
variable {R : Type*} {L : R → Type*} [Fintype R] [∀ i, Fintype (L i)]
  {G : SimpleGraph (V L)} {m : V L → ℝ}

lemma exact_five (sys : IsSystem G m) (one : OnePartnerRow (support G m)) {S : Finset R}
    (h : S.card = 5) :
    count G m 0 S = 32 - 8*E (link G m) S + 2*Wedge.M (link G m) S := by
  rw [Wedge.matching link_symm link_self,count_eq_count,← count_support,
    count_eq_matchingSum (one.onePartnerIn _) sys.rows,matchingSum_zero,link_support]
  obtain ⟨a,A,ha,rfl,hA⟩ := card_eq_succ.mp h
  obtain ⟨i,j,k,l,hij,hik,hil,hjk,hjl,hkl,rfl⟩ := card_eq_four.mp hA
  simp only [mem_insert,mem_singleton,not_or] at ha
  obtain ⟨hai,haj,hak,hal⟩ := ha
  have sum4 (f : R → ℝ) : ∑ t ∈ ({i,j,k,l} : Finset R), f t = f i + (f j + (f k + f l)) := by
    rw [sum_insert (by simp [hij,hik,hil]),sum_insert (by simp [hjk,hjl]),sum_pair hkl]
  have na : a ∉ ({i,j,k,l} : Finset R) := by simp [hai,haj,hak,hal]
  have sum5 (f : R → ℝ) :
      ∑ t ∈ insert a ({i,j,k,l} : Finset R), f t = f a + (f i + (f j + (f k + f l))) := by
    rw [sum_insert na,sum4]
  have sq5 : (∑ i' ∈ insert a ({i,j,k,l} : Finset R),
      ∑ j' ∈ (insert a ({i,j,k,l} : Finset R)).erase i', link G m i' j' ^ 2) =
      ∑ i' ∈ insert a ({i,j,k,l} : Finset R), ∑ j' ∈ insert a ({i,j,k,l} : Finset R),
        link G m i' j' ^ 2 := by
    refine sum_congr rfl fun b hb ↦ ?_
    rw [sum_erase_eq_sub hb,link_self]; ring
  have e1 : ({i,j,k,l} : Finset R).erase i = {j,k,l} := by grind
  have e2 : ({i,j,k,l} : Finset R).erase j = {i,k,l} := by grind
  have e3 : ({i,j,k,l} : Finset R).erase k = {i,j,l} := by grind
  have e4 : ({i,j,k,l} : Finset R).erase l = {i,j,k} := by grind
  rw [sq5,matchingSum_insert link_symm na,sum4,e1,e2,e3,e4,
    matchingSum_quad link_symm hij hik hil hjk hjl hkl,matchingSum_triple link_symm hjk hjl hkl,
    matchingSum_triple link_symm hik hil hkl,matchingSum_triple link_symm hij hil hjl,
    matchingSum_triple link_symm hij hik hjk]
  simp only [E,d,sum5,link_self,link_symm i a,link_symm j a,link_symm k a,link_symm l a,
    link_symm j i,link_symm k i,link_symm l i,link_symm k j,link_symm l j,link_symm l k]
  ring

lemma exact_six (sys : IsSystem G m) (hc : Fintype.card R = 6)
    (one : OnePartnerRow (support G m)) (r : R) :
    count G m 0 (univ.erase r) = GroupMu.μ (link G m) r :=
  exact_five sys one (by rw [card_erase_of_mem (mem_univ r),card_univ,hc])

/-- The three lists of deletion counts. -/
def Vectors (f : R → ℝ) :=
  (∀ i, f i = 6) ∨ (∃ i j, i ≠ j ∧ f i = 4 ∧ f j = 4 ∧ ∀ k, k ≠ i → k ≠ j → f k = 8) ∨
    ∃ i, f i = 2 ∧ ∀ j, j ≠ i → f j = 10

theorem vectors (sys : IsSystem G m) (hc : Fintype.card R = 6) (h : Extremal G m) :
    Vectors (fun r ↦ count G m 0 (univ.erase r)) := by
  obtain ⟨one,h⟩ := h
  let e := link G m
  have he : ∀ a b, 0 ≤ e a b := link_nonneg sys.nonneg
  have hx (a : R) : deficit e a = 2 - d e univ a := by rw [GroupMu.dx (e := e) link_self a]; ring
  have form (r : R) := (exact_six sys hc one r).trans (GroupMu.deletion hc link_symm link_self r)
  rcases h with ⟨hs,p,q,hpq⟩|⟨o,ho,hs,le1⟩
  · have disc (a b : R) :=
      (links_of_equality one sys.nonneg sys.rows sys.load (fun b ↦ Or.inr (hs b)) a b).1
    have x0 (a : R) : deficit (link G m) a = 0 := by
      change deficit e a = 0; rw [hx,show d e univ a = 2 from hs a,sub_self]
    have hz (r : R) : count G m 0 (univ.erase r) =
        6 + (2*d (GroupMu.C₀ e) univ r - E (GroupMu.C₀ e) univ) := by
      rw [form]; simp [x0,GroupMu.δ,Six.X,Six.Arithmetic.w,e]
    by_cases hp : ∃ i j, e i j = 2
    · right; left
      obtain ⟨i,j,hij⟩ := hp
      have hne : i ≠ j := by rintro rfl; unfold e at hij; rw [link_self] at hij; norm_num at hij
      have hji : e j i = 2 := (link_symm j i).trans hij
      have fi := only sys hij
      have fj := only sys hji
      -- A second pair would leave only one row for the link of mass 1.
      have uniq (k l : R) (hk : k ≠ i) (hk' : k ≠ j) : GroupMu.C₀ e k l = 0 := by
        unfold GroupMu.C₀ c
        rcases disc k l with h|h|h
        · rw [show e k l = 0 from h]; norm_num
        · rw [show e k l = 1 from h]; norm_num
        · exfalso
          have hkl : k ≠ l := by rintro rfl; rw [link_self] at h; norm_num at h
          have hlk : link G m l k = 2 := (link_symm l k).trans h
          have hqp : link G m q p = 1 := (link_symm q p).trans hpq
          have np {a b : R} (hab : link G m a b = 2) : p ≠ a := by
            rintro rfl
            by_cases hb : q = b
            · rw [← hb,hpq] at hab; norm_num at hab
            · rw [only sys hab q hb] at hpq; norm_num at hpq
          have nq {a b : R} (hab : link G m a b = 2) : q ≠ a := by
            rintro rfl
            by_cases hb : p = b
            · rw [← hb,hqp] at hab; norm_num at hab
            · rw [only sys hab p hb] at hqp; norm_num at hqp
          have li : l ≠ i := by
            rintro rfl; exact hk' (not_imp_comm.mp (only sys hij k) (by rw [hlk]; norm_num))
          have lj : l ≠ j := by
            rintro rfl; exact hk (not_imp_comm.mp (only sys hji k) (by rw [hlk]; norm_num))
          have hpq' : p ≠ q := by rintro rfl; rw [link_self] at hpq; norm_num at hpq
          have all : (univ : Finset R) = {i,j,k,l,p,q} := by
            refine (eq_of_subset_of_card_le (subset_univ _) ?_).symm
            rw [card_univ,hc,card_insert_of_notMem,card_insert_of_notMem,card_insert_of_notMem,
              card_insert_of_notMem,card_pair hpq'] <;>
              simp only [mem_insert,mem_singleton,not_or]
            exacts [⟨(np hlk).symm,(nq hlk).symm⟩,⟨hkl,(np h).symm,(nq h).symm⟩,
              ⟨hk'.symm,lj.symm,(np hji).symm,(nq hji).symm⟩,
              ⟨hne,hk.symm,li.symm,(np hij).symm,(nq hij).symm⟩]
          have z {a b : R} (hab : link G m a b = 2) (hb : p ≠ b) : link G m p a = 0 := by
            rw [link_symm]; exact only sys hab p hb
          have hsum := hs p
          unfold d at hsum
          have le : ∑ a, link G m p a ≤ link G m p q := by
            rw [← add_sum_erase _ _ (mem_univ q)]
            refine (add_le_iff_nonpos_right _).mpr (sum_nonpos fun a ha ↦ ?_)
            have ha' : a ∈ ({i,j,k,l,p,q} : Finset R) := all ▸ mem_univ a
            have haq := ne_of_mem_erase ha
            simp only [mem_insert,mem_singleton] at ha'
            rcases ha' with rfl|rfl|rfl|rfl|rfl|rfl
            · exact (z hij (np hji)).le
            · exact (z hji (np hij)).le
            · exact (z h (np hlk)).le
            · exact (z hlk (np h)).le
            · exact (link_self _).le
            · exact absurd rfl haq
          rw [hsum,hpq] at le
          norm_num at le
      have ci : d (GroupMu.C₀ e) univ i = -2 := by
        unfold d; rw [sum_eq_single_of_mem j (mem_univ _) fun k _ hk ↦ by
          unfold GroupMu.C₀; rw [show e i k = 0 from fi k hk]; norm_num [c]]
        unfold GroupMu.C₀; rw [hij]; norm_num [c]
      have cj : d (GroupMu.C₀ e) univ j = -2 := by
        unfold d; rw [sum_eq_single_of_mem i (mem_univ _) fun k _ hk ↦ by
          unfold GroupMu.C₀; rw [show e j k = 0 from fj k hk]; norm_num [c]]
        unfold GroupMu.C₀; rw [hji]; norm_num [c]
      have ck (k : R) (hk : k ≠ i) (hk' : k ≠ j) : d (GroupMu.C₀ e) univ k = 0 :=
        sum_eq_zero fun l _ ↦ uniq k l hk hk'
      have tot : E (GroupMu.C₀ e) univ = -2 := by
        unfold E
        rw [← add_sum_erase _ _ (mem_univ i),
          ← add_sum_erase _ _ (mem_erase.mpr ⟨hne.symm,mem_univ j⟩),ci,cj,
          sum_eq_zero fun k hk ↦ ck k (mem_erase.mp (mem_erase.mp hk).2).1 (mem_erase.mp hk).1]
        norm_num
      refine ⟨i,j,hne,?_,?_,fun k hk hk' ↦ ?_⟩
      · change count G m 0 (univ.erase i) = 4; rw [hz,ci,tot]; norm_num
      · change count G m 0 (univ.erase j) = 4; rw [hz,cj,tot]; norm_num
      · change count G m 0 (univ.erase k) = 8; rw [hz,ck k hk hk',tot]; norm_num
    · left
      push Not at hp
      intro r
      change count G m 0 (univ.erase r) = 6
      rw [hz,c_zero fun a b ↦ (disc a b).imp_right fun h ↦ h.resolve_right (hp a b)]
      simp [d,E]
  · right; right
    have disc (a b : R) : e a b = 0 ∨ e a b = 1 := by
      have := (links_of_equality one sys.nonneg sys.rows sys.load (fun b ↦ by
        by_cases hb : b = o
        · subst b; exact Or.inl ho
        · exact Or.inr (hs b hb)) a b).1
      refine this.imp_right fun h ↦ h.resolve_right fun h ↦ ?_
      linarith [le1 a b]
    have eo (a : R) : e o a = 0 :=
      (sum_eq_zero_iff_of_nonneg fun k _ ↦ he o k).mp ho a (mem_univ _)
    have xo : deficit e o = 2 := by rw [hx,show d e univ o = 0 from ho,sub_zero]
    have x0 (a : R) (ha : a ≠ o) : deficit e a = 0 := by
      rw [hx,show d e univ a = 2 from hs a ha,sub_self]
    have hd : GroupMu.δ e = 1 := by
      unfold GroupMu.δ; rw [sum_eq_single_of_mem o (mem_univ o) fun a _ ha ↦ x0 a ha,xo]; norm_num
    have hX : Six.X (deficit e) = 4 := by
      unfold Six.X; rw [sum_eq_single_of_mem o (mem_univ o) fun a _ ha ↦ by rw [x0 a ha]; norm_num,xo]
      norm_num
    have hw (a : R) : Six.Arithmetic.w (deficit e) e a = 0 := by
      unfold Six.Arithmetic.w; refine sum_eq_zero fun b _ ↦ ?_
      by_cases hb : b = o
      · subst b; rw [show e a o = 0 from (link_symm a o).trans (eo a),zero_mul]
      · rw [x0 b hb,mul_zero]
    have hz (r : R) : count G m 0 (univ.erase r) =
        10 - 8*deficit e r + 2*deficit e r ^ 2 := by
      have := form r
      rw [c_zero disc,show GroupMu.δ (link G m) = 1 from hd,
        show Six.X (deficit (link G m)) = 4 from hX,
        show Six.Arithmetic.w (deficit (link G m)) (link G m) r = 0 from hw r] at this
      rw [this]
      simp only [d,E,sum_const_zero]
      unfold e; ring
    refine ⟨o,?_,fun j hj ↦ ?_⟩
    · change count G m 0 (univ.erase o) = 2; rw [hz,xo]; norm_num
    · change count G m 0 (univ.erase j) = 10; rw [hz,x0 j hj]; norm_num

theorem vectors_sum (hc : Fintype.card R = 6) {f : R → ℝ} (h : Vectors f) :
    ∑ i, 1/f i = 1 := by
  rcases h with h|⟨i,j,hij,hi,hj,hk⟩|⟨i,hi,hj⟩
  · norm_num [h,hc]
  · have hj' : j ∈ univ.erase i := mem_erase.mpr ⟨hij.symm,mem_univ _⟩
    rw [← add_sum_erase _ _ (mem_univ i),← add_sum_erase _ _ hj',hi,hj,
      sum_congr rfl fun k h ↦ by rw [hk k (mem_erase.mp (mem_erase.mp h).2).1 (mem_erase.mp h).1],
      sum_const,card_erase_of_mem hj',card_erase_of_mem (mem_univ i),card_univ,hc]
    norm_num
  · rw [← add_sum_erase _ _ (mem_univ i),hi,
      sum_congr rfl fun j h ↦ by rw [hj j (ne_of_mem_erase h)],sum_const,
      card_erase_of_mem (mem_univ i),card_univ,hc]
    norm_num

theorem equality (sys : IsSystem G m) (hc : Fintype.card R = 6) :
    ∑ r, 1 / count G m 0 (univ.erase r) = 1 ↔ Extremal G m :=
  ⟨necessary sys hc,fun h ↦ vectors_sum hc (vectors sys hc h)⟩

theorem equality_vectors (sys : IsSystem G m) (hc : Fintype.card R = 6) :
    ∑ r, 1 / count G m 0 (univ.erase r) = 1 ↔ Vectors (fun r ↦ count G m 0 (univ.erase r)) :=
  ⟨fun h ↦ vectors sys hc (necessary sys hc h),vectors_sum hc⟩

#print axioms equality
#print axioms equality_vectors
end SixEq
