import SixRows
import Tight
import PairReduction

/-!
# Six rows: the systems with equality

First the numbers: `Six.Counts.equality` leaves the case without deficit and the case of one free
row. Then all link masses are 0 or 1, or there is a pair of rows with link mass 2. In the first case
the counts leave no room for the corrections of labels with partners in two rows.
-/

noncomputable section
namespace SixEq
open Finset Five TwoInequalities Six Six.Arithmetic
open FreeLabel hiding count
open scoped Classical
set_option linter.unusedSectionVars false
variable {R : Type*} {L : R → Type*} [Fintype R] [∀ i, Fintype (L i)]
  {G : SimpleGraph (V L)} {m : V L → ℝ}

/-- The three estimates in the form of `Six.Counts`. -/
theorem counts (sys : IsSystem G m) (hc : Fintype.card R = 6) :
    Counts (fun r ↦ count G m 0 (univ.erase r)) (deficit (link G m)) (link G m)
      ((∑ i, deficit (link G m) i)/2) := by
  have he := link_nonneg (G := G) sys.nonneg
  have hd (i : R) : deficit (link G m) i = 2 - d (link G m) univ i := by
    rw [GroupMu.dx link_self]; ring
  have hx (i : R) : 0 ≤ deficit (link G m) i := by rw [hd]; linarith [d2 sys univ i]
  refine { toEstimates := estimates hc hx he link_symm
             (fun i j ↦ link_le sys.nonneg sys.rows sys.load i j) (by ring)
             (single_of_system sys hc) (GroupMu.grouped sys hc
               (ChargeJoin.charge sys hc (ChargeJoin.funded sys)))
           six := hc, nn := hx, en := he, sym := link_symm
           deg := fun i ↦ by unfold deficit; ring
           total := by ring }

/-- A label with partners in two rows gives a positive correction. -/
lemma strict (sys : IsSystem G m) {S : Finset R} {u v z : V L}
    (huv : (support G m).Adj u v) (huz : (support G m).Adj u z)
    (hv : v.1 ≠ u.1) (hz : z.1 ≠ u.1) (hvz : v.1 ≠ z.1)
    (hu : u.1 ∈ S) (hv' : v.1 ∈ S) (hz' : z.1 ∈ S) :
    0 < ∑ i ∈ S, ∑ j ∈ S.erase i, corr G m S i j := by
  have hp := mixed sys huv huz hv hz hvz hz'
  have hn := corr0 sys S
  exact (hp.trans_le (single_le_sum (f := fun j ↦ corr G m S u.1 j) (fun j _ ↦ hn u.1 j)
    (mem_erase.mpr ⟨hv,hv'⟩))).trans_le
      (single_le_sum (f := fun i ↦ ∑ j ∈ S.erase i, corr G m S i j)
        (fun i _ ↦ sum_nonneg fun j _ ↦ hn i j) hu)

/-- If all link masses are at most 1, the terms for two adjacent links cost nothing. -/
lemma five_low (sys : IsSystem G m) (hc : Fintype.card R = 6)
    (le1 : ∀ i j, link G m i j ≤ 1) (r : R) :
    GroupMu.μ (link G m) r +
      (∑ i ∈ univ.erase r, ∑ j ∈ (univ.erase r).erase i, corr G m (univ.erase r) i j)/2 ≤
        count G m 0 (univ.erase r) := by
  have h5 : (univ.erase r).card = 5 := by rw [card_erase_of_mem (mem_univ r),card_univ,hc]
  have h := expansion_five sys h5
  have hD := Wedge.cost sys h5
  rw [sum_eq_zero fun a _ ↦ sum_eq_zero fun b _ ↦ max_eq_left (by linarith [le1 a b])] at hD
  unfold Wedge.Expansion at h
  unfold GroupMu.μ
  linarith

/-- The last link of a row, if the others have mass 0 or 1. -/
lemma lastLink (sys : IsSystem G m) {s r : R} (hs : d (link G m) univ s = 2)
    (h : ∀ t, t ≠ r → link G m s t = 0 ∨ link G m s t = 1) (le1 : link G m s r ≤ 1) :
    link G m s r = 0 ∨ link G m s r = 1 := by
  obtain ⟨n,hn⟩ : ∃ n : ℕ, ∑ t ∈ univ.erase r, link G m s t = n := by
    refine sum_induction _ (fun z : ℝ ↦ ∃ n : ℕ, z = n) ?_ ⟨0,by simp⟩ fun t ht ↦ ?_
    · rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
      exact ⟨a+b,by push_cast; rfl⟩
    · rcases h t (ne_of_mem_erase ht) with e|e
      · exact ⟨0,by simp [e]⟩
      · exact ⟨1,by simp [e]⟩
  have hd := add_sum_erase univ (link G m s) (mem_univ r)
  rw [show ∑ t, link G m s t = 2 from hs,hn] at hd
  have h0 := link_nonneg (G := G) sys.nonneg s r
  have a : n ≤ 2 := by exact_mod_cast (show (n:ℝ) ≤ 2 by linarith)
  have b : 1 ≤ n := by exact_mod_cast (show (1:ℝ) ≤ n by linarith)
  interval_cases n
  · right; norm_num at hd; linarith
  · left; norm_num at hd; exact hd

lemma c_zero {e : R → R → ℝ} (h : ∀ i j, e i j = 0 ∨ e i j = 1) : GroupMu.C₀ e = fun _ _ ↦ 0 := by
  funext i j
  unfold GroupMu.C₀ c
  rcases h i j with h|h <;> rw [h] <;> norm_num

/-- The value of one light term. -/
lemma light_zero {J : Finset R} {e : R → R → ℝ} (hs : ∀ i j, e i j = e j i)
    (nn : ∀ a b, a ≠ b → 0 ≤ light J e a b) (h : pairs univ (light J e) ≤ 0)
    {a b : R} (hab : a ≠ b) (ha : a ∈ J) (hb : b ∈ J) (h0 : 0 ≤ e a b) (h1 : e a b ≤ 1) :
    e a b = 0 ∨ e a b = 1 := by
  have hk := (keep (mem_univ a) (mem_univ b) hab (light J e)
    (by simp [light,ha,hb,hs a b]) (fun a b h _ _ ↦ nn a b h)).trans h
  have hm : max 0 (e a b * (1 - e a b)) ≤ 0 := by
    simpa [light,ha,hb] using hk
  have hz : e a b * (1 - e a b) = 0 :=
    le_antisymm ((le_max_right _ _).trans hm) (mul_nonneg h0 (sub_nonneg.mpr h1))
  rcases mul_eq_zero.mp hz with hz|hz
  · exact Or.inl hz
  · exact Or.inr (by linarith)

/-- The systems with equality: a label has all its partners in one row. Either no row has a deficit
and some link has mass 1, or one row is free, the others have no deficit and no link has mass above
1. -/
def Extremal (G : SimpleGraph (V L)) (m : V L → ℝ) :=
  OnePartnerRow (support G m) ∧
  (((∀ i, d (link G m) univ i = 2) ∧ ∃ i j, link G m i j = 1) ∨
    ∃ i, d (link G m) univ i = 0 ∧ (∀ j, j ≠ i → d (link G m) univ j = 2) ∧
      ∀ j k, link G m j k ≤ 1)

/-- No deficit. -/
theorem full_case (sys : IsSystem G m) (hc : Fintype.card R = 6)
    (eq : ∑ r, 1 / count G m 0 (univ.erase r) = 1)
    (hs : ∀ i, d (link G m) univ i = 2) {i j r : R} (hij : i ≠ j)
    (hr : ∑ s ∈ univ.erase r, count G m 0 (univ.erase s) ≤ 30+2*(τ (link G m i j))^2) :
    OnePartnerRow (support G m) ∧ ∃ p q, link G m p q = 1 := by
  by_cases hp : ∃ p q, link G m p q = 2
  · obtain ⟨p,q,hpq⟩ := hp
    exact pair_case sys hc eq hs hpq
  push Not at hp
  let e := link G m
  have he : ∀ a b, 0 ≤ e a b := link_nonneg sys.nonneg
  have h2 (a b : R) : e a b ≤ 2 := link_le sys.nonneg sys.rows sys.load a b
  have hx (a : R) : deficit e a = 0 := by
    have := GroupMu.dx (e := e) link_self a
    rw [show d e univ a = 2 from hs a] at this
    linarith
  have hd : GroupMu.δ e = 0 := by unfold GroupMu.δ; simp [hx]
  have h5 : (univ.erase r).card = 5 := by rw [card_erase_of_mem (mem_univ r),card_univ,hc]
  have g := GroupMu.grouped sys hc (ChargeJoin.charge sys hc (ChargeJoin.funded sys))
    (univ.erase r) (Or.inr h5)
  have hw (a : R) : w (deficit (link G m)) (link G m) a = 0 := by
    unfold Six.Arithmetic.w; exact sum_eq_zero fun b _ ↦ by rw [show deficit (link G m) b = 0 from hx b,mul_zero]
  have hX : X (deficit (link G m)) = 0 := by
    unfold Six.X; exact sum_eq_zero fun b _ ↦ by rw [show deficit (link G m) b = 0 from hx b]; norm_num
  simp only [h5,hw,hX,show GroupMu.δ (link G m) = 0 from hd,
    show ∀ a, deficit (link G m) a = 0 from hx,ite_true] at g
  norm_num at g
  rw [sum_erase_eq_sub (mem_univ r)] at hr
  have nl (a b : R) (hab : a ≠ b) : 0 ≤ light (univ.erase r) e a b := by
    apply light_nn
    simp only [mem_erase,mem_univ,and_true]
    grind
  have hl : 0 ≤ pairs univ (light (univ.erase r) e) := by
    refine div_nonneg (sum_nonneg fun a _ ↦ sum_nonneg fun b hb ↦ nl a b ?_) (by norm_num)
    exact (mem_erase.mp hb).1.symm
  have hv (a b : R) (hab : a ≠ b) : e a b * τ (e a b) ≤ heavy e :=
    keep (mem_univ a) (mem_univ b) hab (fun a b ↦ e a b * τ (e a b))
      (by rw [show e a b = e b a from link_symm a b])
      (fun a b _ _ _ ↦ mul_nonneg (he a b) (le_max_left _ _))
  -- The largest excess is 0 or 1, and 1 needs a pair.
  have ha : τ (e i j) = 0 := by
    have h1 := hv i j hij
    have h3 : e i j < 2 := lt_of_le_of_ne (h2 i j) (hp i j)
    unfold τ
    rcases le_total (e i j) 1 with h|h
    · exact max_eq_left (by linarith)
    rw [max_eq_right (by linarith)]
    have h4 : heavy e ≤ 2*(τ (e i j))^2 := by
      change _ ≤ 2*(τ (link G m i j))^2
      unfold e at hl ⊢; linarith
    unfold τ at h1 h4
    rw [max_eq_right (by linarith)] at h1 h4
    nlinarith
  have hh : heavy e ≤ 0 ∧ pairs univ (light (univ.erase r) e) ≤ 0 := by
    have h1 := (mul_nonneg (he i j) (le_max_left 0 _)).trans (hv i j hij)
    rw [show τ (link G m i j) = 0 from ha] at hr
    unfold e at h1 hl ⊢
    constructor <;> linarith
  have le1 (a b : R) : e a b ≤ 1 := by
    by_cases hab : a = b
    · subst b; unfold e; rw [link_self]; norm_num
    by_contra! h
    have h1 := (hv a b hab).trans hh.1
    unfold τ at h1
    rw [max_eq_right (by linarith)] at h1
    nlinarith
  have inJ {a b : R} (ha : a ≠ r) (hb : b ≠ r) : e a b = 0 ∨ e a b = 1 := by
    by_cases hab : a = b
    · subst b; exact Or.inl (link_self a)
    exact light_zero link_symm nl hh.2 hab (mem_erase.mpr ⟨ha,mem_univ _⟩)
      (mem_erase.mpr ⟨hb,mem_univ _⟩) (he a b) (le1 a b)
  have outJ {a : R} (ha : a ≠ r) : e a r = 0 ∨ e a r = 1 :=
    lastLink sys (hs a) (fun t ht ↦ inJ ha ht) (le1 a r)
  have int (a b : R) : e a b = 0 ∨ e a b = 1 := by
    by_cases ha : a = r
    · by_cases hb : b = r
      · subst a; subst b; exact Or.inl (link_self r)
      · subst a; rw [show e r b = e b r from link_symm r b]; exact outJ hb
    · by_cases hb : b = r
      · subst b; exact outJ ha
      · exact inJ ha hb
  have hμ (s : R) : GroupMu.μ e s = 6 := by
    rw [GroupMu.deletion hc link_symm link_self s,c_zero int,hx,hd,hX,hw]
    simp [d,E]
  let K (s : R) := ∑ i ∈ univ.erase s, ∑ j ∈ (univ.erase s).erase i, corr G m (univ.erase s) i j
  have hK (s : R) : 0 ≤ K s := sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ corr0 sys _ _ _
  have low (s : R) : 6 + K s/2 ≤ count G m 0 (univ.erase s) := by
    have := five_low sys hc le1 s
    rw [show GroupMu.μ (link G m) s = 6 from hμ s] at this
    exact this
  have each (s : R) : K s = 0 := by
    have hle (s : R) (_ : s ∈ univ) : 1 / count G m 0 (univ.erase s) ≤ 1/6 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [low s,hK s])
    have htot : ∑ s, 1 / count G m 0 (univ.erase s) = ∑ _s : R, (1/6 : ℝ) := by
      rw [eq,sum_const,card_univ,hc]; norm_num
    have h1 := (sum_eq_sum_iff_of_le hle).mp htot s (mem_univ s)
    have h3 : count G m 0 (univ.erase s) = 6 := by
      rw [one_div,one_div] at h1; exact inv_injective h1
    linarith [low s,hK s]
  refine ⟨fun u v z huv huz hv hz ↦ ?_,?_⟩
  · by_contra hvz
    obtain ⟨s,hs'⟩ : (univ \ ({u.1,v.1,z.1} : Finset R)).Nonempty := card_pos.mp (by
      have h1 := le_card_sdiff ({u.1,v.1,z.1} : Finset R) univ
      have h3 : #({u.1,v.1,z.1} : Finset R) ≤ 3 := card_le_three
      rw [card_univ,hc] at h1
      omega)
    simp only [mem_sdiff,mem_univ,true_and,mem_insert,mem_singleton,not_or] at hs'
    have hp := strict sys (S := univ.erase s) huv huz hv hz hvz
      (mem_erase.mpr ⟨Ne.symm hs'.1,mem_univ _⟩) (mem_erase.mpr ⟨Ne.symm hs'.2.1,mem_univ _⟩)
      (mem_erase.mpr ⟨Ne.symm hs'.2.2,mem_univ _⟩)
    exact hp.ne' (each s)
  · obtain ⟨q,-,hq⟩ := exists_ne_zero_of_sum_ne_zero (s := univ) (f := link G m i)
      (by change d (link G m) univ i ≠ 0; rw [hs i]; norm_num)
    exact ⟨i,q,(int i q).resolve_left hq⟩

/-- One free row. -/
theorem free_case (sys : IsSystem G m) (hc : Fintype.card R = 6) {o i : R} (hi : i ≠ o)
    (ho : d (link G m) univ o = 0) (hs : ∀ j, j ≠ o → d (link G m) univ j = 2)
    (hz : count G m 0 (univ.erase o) = 2)
    (h4 : ∑ s ∈ (univ.erase o).erase i, count G m 0 (univ.erase s) = 40) :
    OnePartnerRow (support G m) ∧ ∀ j k, link G m j k ≤ 1 := by
  let e := link G m
  have he : ∀ a b, 0 ≤ e a b := link_nonneg sys.nonneg
  have eo (a : R) : e o a = 0 :=
    (sum_eq_zero_iff_of_nonneg fun k _ ↦ he o k).mp ho a (mem_univ _)
  have eo' (a : R) : e a o = 0 := (link_symm a o).trans (eo a)
  have hx (a : R) : deficit e a = 2 - d e univ a := by rw [GroupMu.dx (e := e) link_self a]; ring
  have xo : deficit e o = 2 := by rw [hx,show d e univ o = 0 from ho]; norm_num
  have x0 (a : R) (ha : a ≠ o) : deficit e a = 0 := by
    rw [hx,show d e univ a = 2 from hs a ha]; norm_num
  have sums (f : R → ℝ) (hf : ∀ a, a ≠ o → f a = 0) : ∑ a, f a = f o :=
    sum_eq_single_of_mem o (mem_univ o) fun a _ ha ↦ hf a ha
  have hd : GroupMu.δ e = 1 := by unfold GroupMu.δ; rw [sums _ x0,xo]; norm_num
  have hd' : (∑ a, deficit (link G m) a)/2 = 1 := hd
  have hX : X (deficit e) = 4 := by
    unfold Six.X; rw [sums _ fun a ha ↦ by rw [x0 a ha]; norm_num,xo]; norm_num
  have hw (a : R) : w (deficit e) e a = 0 := by
    unfold Six.Arithmetic.w; refine sum_eq_zero fun b _ ↦ ?_
    by_cases hb : b = o
    · subst b; rw [eo',zero_mul]
    · rw [x0 b hb,mul_zero]
  have mo : i ∈ univ.erase o := mem_erase.mpr ⟨hi,mem_univ _⟩
  have c5 : (univ.erase o).card = 5 := by rw [card_erase_of_mem (mem_univ o),card_univ,hc]
  have c4 : ((univ.erase o).erase i).card = 4 := by rw [card_erase_of_mem mo,c5]
  -- The count without the free row excludes links above 1.
  have s1 := single_of_system sys hc o
  change _ ≤ count G m 0 (univ.erase o) at s1
  rw [hd',show deficit (link G m) o = 2 from xo,hz,
    sum_eq_zero fun k hk ↦ by
      rw [show deficit (link G m) k = 0 from x0 k (ne_of_mem_erase hk),
        show link G m o k = 0 from eo k]; norm_num] at s1
  have le1 (a b : R) : e a b ≤ 1 := by
    by_cases ha : a = o
    · rw [ha,eo]; norm_num
    by_cases hb : b = o
    · rw [hb,eo']; norm_num
    by_cases hab : a = b
    · subst b; unfold e; rw [link_self]; norm_num
    have hk := keep (mem_erase.mpr ⟨ha,mem_univ a⟩) (mem_erase.mpr ⟨hb,mem_univ b⟩) hab
      (fun a b ↦ (τ (link G m a b))^2) (by rw [link_symm a b]) (fun _ _ _ _ _ ↦ sq_nonneg _)
    have h1 : (τ (link G m a b))^2 ≤ 0 := by linarith
    have h2 : τ (link G m a b) = 0 := by simpa using le_antisymm h1 (sq_nonneg _)
    have h3 : link G m a b - 1 ≤ τ (link G m a b) := le_max_right _ _
    change link G m a b ≤ 1
    linarith
  -- The four other counts exclude links between 0 and 1.
  have g := GroupMu.grouped sys hc (ChargeJoin.charge sys hc (ChargeJoin.funded sys))
    ((univ.erase o).erase i) (Or.inl c4)
  have xJ (a : R) (ha : a ∈ (univ.erase o).erase i) : deficit (link G m) a = 0 :=
    x0 a (mem_erase.mp (mem_erase.mp ha).2).1
  rw [sum_eq_zero xJ,sum_eq_zero fun a ha ↦ by rw [xJ a ha]; norm_num,h4,
    sum_eq_zero fun a _ ↦ hw a,show X (deficit (link G m)) = 4 from hX,
    show GroupMu.δ (link G m) = 1 from hd] at g
  simp only [c4] at g
  norm_num at g
  have nl (a b : R) (hab : a ≠ b) : 0 ≤ light ((univ.erase o).erase i) e a b := by
    by_cases h : a = o ∨ b = o
    · have : e a b = 0 := by
        rcases h with h|h
        · rw [h,eo]
        · rw [h,eo']
      unfold light; rw [this]; norm_num
    · apply light_nn
      simp only [mem_erase,mem_univ,and_true]
      grind
  have inJ {a b : R} (ha : a ≠ i) (hb : b ≠ i) : e a b = 0 ∨ e a b = 1 := by
    by_cases ha' : a = o
    · rw [ha',eo]; exact Or.inl rfl
    by_cases hb' : b = o
    · rw [hb',eo']; exact Or.inl rfl
    by_cases hab : a = b
    · subst b; exact Or.inl (link_self a)
    exact light_zero link_symm nl g hab (by simp [ha,ha']) (by simp [hb,hb']) (he a b) (le1 a b)
  have outJ {a : R} (ha : a ≠ i) : e a i = 0 ∨ e a i = 1 := by
    by_cases ha' : a = o
    · rw [ha',eo]; exact Or.inl rfl
    exact lastLink sys (hs a ha') (fun t ht ↦ inJ ha ht) (le1 a i)
  have int (a b : R) : e a b = 0 ∨ e a b = 1 := by
    by_cases ha : a = i
    · by_cases hb : b = i
      · subst a; subst b; exact Or.inl (link_self i)
      · subst a; rw [show e i b = e b i from link_symm i b]; exact outJ hb
    · by_cases hb : b = i
      · subst b; exact outJ ha
      · exact inJ ha hb
  have hμ : GroupMu.μ e o = 2 := by
    rw [GroupMu.deletion hc link_symm link_self o,c_zero int,xo,hd,hX,hw]
    norm_num [d,E]
  have low := five_low sys hc le1 o
  rw [show GroupMu.μ (link G m) o = 2 from hμ,hz] at low
  refine ⟨fun u v z huv huz hv hz ↦ ?_,le1⟩
  by_contra hvz
  have l1 := link_of_adj sys huv hv
  have l2 := link_of_adj sys huz hz
  have mem {a : R} (ha : a ≠ o) : a ∈ univ.erase o := mem_erase.mpr ⟨ha,mem_univ _⟩
  have hp := strict sys (S := univ.erase o) huv huz hv hz hvz
    (mem fun h ↦ l1 (by rw [h]; exact eo _)) (mem fun h ↦ l1 (by rw [h]; exact eo' _))
    (mem fun h ↦ l2 (by rw [h]; exact eo' _))
  linarith

theorem necessary (sys : IsSystem G m) (hc : Fintype.card R = 6)
    (eq : ∑ r, 1 / count G m 0 (univ.erase r) = 1) : Extremal G m := by
  have h := counts sys hc
  have hx (a : R) : d (link G m) univ a = 2 - deficit (link G m) a := GroupMu.dx link_self a
  rcases h.equality eq with ⟨hd,i,j,k,l,r,hij,-,hr⟩|⟨hd,o,i,hi,ho,hz,h4⟩
  · have tot := h.total
    rw [hd,mul_zero] at tot
    have x0 (a : R) : deficit (link G m) a = 0 :=
      (sum_eq_zero_iff_of_nonneg fun a _ ↦ h.nn a).mp tot a (mem_univ a)
    have hs (a : R) : d (link G m) univ a = 2 := by rw [hx,x0,sub_zero]
    obtain ⟨one,unit⟩ := full_case sys hc eq hs hij
      (hr.le.trans (by linarith [sq_nonneg (τ (link G m k l))]))
    exact ⟨one,Or.inl ⟨hs,unit⟩⟩
  · have tot := add_sum_erase _ _ (mem_univ o) |>.trans h.total
    rw [hd,ho] at tot
    have rest0 : ∑ a ∈ univ.erase o, deficit (link G m) a = 0 := by linarith
    have hs (a : R) (ha : a ≠ o) : d (link G m) univ a = 2 := by
      rw [hx,(sum_eq_zero_iff_of_nonneg fun a _ ↦ h.nn a).mp rest0 a
        (mem_erase.mpr ⟨ha,mem_univ a⟩),sub_zero]
    have ho' : d (link G m) univ o = 0 := by rw [hx,ho,sub_self]
    obtain ⟨one,le1⟩ := free_case sys hc hi ho' hs hz h4
    exact ⟨one,Or.inr ⟨o,ho',hs,le1⟩⟩
#print axioms necessary
end SixEq
