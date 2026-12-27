import Finish
noncomputable section
namespace Six.Arithmetic
open Finset
variable {R : Type*} [DecidableEq R]

def pairs (S : Finset R) (f : R → R → ℝ) :=
  (∑ a ∈ S, ∑ b ∈ S.erase a, f a b) / 2

/-- Keep one unordered pair, even if its contribution is negative. -/
lemma keep {S : Finset R} {i j : R} (hi : i ∈ S) (hj : j ∈ S) (hne : i ≠ j)
    (f : R → R → ℝ) (sym : f i j = f j i)
    (nn : ∀ a b, a ≠ b → (a = i → b ≠ j) → (a = j → b ≠ i) → 0 ≤ f a b) :
    f i j ≤ pairs S f := by
  let g (a : R) := ∑ b ∈ S.erase a, f a b
  have hj' := mem_erase.mpr ⟨hne.symm,hj⟩
  have hi' := mem_erase.mpr ⟨hne,hi⟩
  have ai : 0 ≤ ∑ b ∈ (S.erase i).erase j, f i b := by
    refine sum_nonneg fun b hb ↦ nn _ _ (mem_erase.mp (mem_erase.mp hb).2).1.symm
      (fun _ ↦ (mem_erase.mp hb).1) (fun h ↦ (hne h).elim)
  have aj : 0 ≤ ∑ b ∈ (S.erase j).erase i, f j b := by
    refine sum_nonneg fun b hb ↦ nn _ _ (mem_erase.mp (mem_erase.mp hb).2).1.symm
      (fun h ↦ (hne.symm h).elim) (fun _ ↦ (mem_erase.mp hb).1)
  have rest : 0 ≤ ∑ a ∈ (S.erase i).erase j, g a := by
    refine sum_nonneg fun a ha ↦ sum_nonneg fun b hb ↦ nn _ _ (mem_erase.mp hb).1.symm
      (fun h ↦ ((mem_erase.mp (mem_erase.mp ha).2).1 h).elim)
      (fun h ↦ ((mem_erase.mp ha).1 h).elim)
  rw [sum_erase_eq_sub hj'] at ai
  rw [sum_erase_eq_sub hi'] at aj
  rw [sum_erase_eq_sub hj',sum_erase_eq_sub hi] at rest
  unfold g at rest
  unfold pairs
  linarith only [ai,aj,rest,sym]

variable [Fintype R]
def light (J : Finset R) (e : R → R → ℝ) (a b : R) :=
  ((if a ∈ J then 1 else 0 : ℝ) + (if b ∈ J then 1 else 0) - 1) *
    max 0 (e a b * (1-e a b))

def w (x : R → ℝ) (e : R → R → ℝ) (i : R) :=
  ∑ j ∈ univ.erase i, e i j * x j

def heavy (e : R → R → ℝ) := pairs univ (fun i j ↦ e i j * τ (e i j))

/-- Second line of (3), retaining the whole sum. -/
def Single (Z x : R → ℝ) (e : R → R → ℝ) (δ : ℝ) : Prop :=
  ∀ r, 6+5*(δ-x r)+(δ-x r)^2-(∑ k ∈ univ.erase r, (x k+e r k)^2)/2+
    pairs (univ.erase r) (fun i j ↦ (τ (e i j))^2) ≤ Z r

/-- Formula (4) for either size, with both signs of the light contribution. -/
def Grouped (Z x : R → ℝ) (e : R → R → ℝ) (δ : ℝ) : Prop :=
  ∀ J : Finset R, J.card = 4 ∨ J.card = 5 →
    let k : ℝ := J.card
    6*k+(7*k-14)*δ-(6+2*δ)*(∑ j ∈ J, x j)+2*(∑ j ∈ J, (x j)^2)+k*δ^2+
      (7/2-k)*X x+2*(∑ i ∈ univ \ J, w x e i)+pairs univ (light J e)+
      (if J.card = 5 then heavy e else 0) ≤ ∑ j ∈ J, Z j

variable {Z x : R → ℝ} {e : R → R → ℝ} {δ : ℝ}

omit [Fintype R] in
lemma light_nn {J : Finset R} {a b : R} (h : a ∈ J ∨ b ∈ J) :
    0 ≤ light J e a b := by
  unfold light
  apply mul_nonneg _ (le_max_left _ _)
  split_ifs <;> norm_num; tauto

lemma absorb (hx : ∀ i, 0 ≤ x i) (he : ∀ i j, 0 ≤ e i j)
    (hs : ∀ i j, e i j = e j i) {o i : R} (hi : i ≠ o) (ho : 1/2 ≤ x o) :
    let J := (univ.erase o).erase i
    0 ≤ 2*(∑ a ∈ univ \ J, w x e a)+pairs univ (light J e) := by
  intro J
  have hn (a b : R) : 0 ≤ e a b * x b := mul_nonneg (he _ _) (hx _)
  have hw : e i o * x o ≤ w x e i :=
    single_le_sum (f := fun b ↦ e i b * x b) (fun b _ ↦ hn i b)
      (mem_erase.mpr ⟨hi.symm,mem_univ _⟩)
  have hsum : w x e i ≤ ∑ a ∈ univ \ J, w x e a :=
    single_le_sum (f := w x e) (fun a _ ↦ sum_nonneg fun b _ ↦ hn a b) (by simp [J])
  have hl := keep (mem_univ i) (mem_univ o) hi (light J e)
    (by simp [light,J,hs i o]) (by
      intro a b hab hai hao
      apply light_nn
      simp only [J,mem_erase,mem_univ,and_true]
      grind)
  have hl' : -e i o ≤ light J e i o := by
    simp only [light,J,notMem_erase,ite_false,mem_erase,ne_eq,and_false]
    rw [show (0:ℝ)+0-1 = -1 by norm_num, neg_one_mul, neg_le_neg_iff]
    apply max_le (he i o)
    nlinarith [he i o,sq_nonneg (e i o)]
  linarith only [hw,hsum,hl,hl',mul_le_mul_of_nonneg_left ho (he i o)]

lemma bonus (he : ∀ i j, 0 ≤ e i j) (hs : ∀ i j, e i j = e j i)
    {i j : R} (hij : i ≠ j) (cap : e i j ≤ 2) :
    2*(τ (e i j))^2 ≤ heavy e := by
  apply le_trans _ (keep (mem_univ i) (mem_univ j) hij (fun a b ↦ e a b * τ (e a b))
    (by rw [hs i j]) (fun a b _ _ _ ↦ mul_nonneg (he a b) (le_max_left _ _)))
  unfold τ
  rcases le_total (e i j - 1) 0 with h|h
  · rw [max_eq_left h]; norm_num
  rw [max_eq_right h]
  nlinarith [mul_nonneg h (sub_nonneg.mpr cap)]

omit [DecidableEq R] in
lemma variance (J : Finset R) (hc : J.card = 5) (hx : ∀ i, 0 ≤ x i)
    (ht : ∑ i, x i = 2*δ) :
    9*δ+13/5*δ^2 ≤ 21*δ-(6+2*δ)*(∑ j ∈ J, x j)+2*(∑ j ∈ J, (x j)^2)+5*δ^2 := by
  have hb := sum_le_sum_of_subset_of_nonneg (f := x) (subset_univ J) (fun i _ _ ↦ hx i)
  rw [ht] at hb
  have hd : 0 ≤ δ := by linarith [sum_nonneg (s := J) (fun i _ ↦ hx i)]
  have hh : 0 ≤ ∑ j ∈ J, ((x j)^2 - (4*δ/5)*x j + (2*δ/5)^2) := by
    exact sum_nonneg fun j _ ↦ by linarith [sq_nonneg (x j-2*δ/5)]
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,hc,nsmul_eq_mul] at hh
  norm_num at hh
  linarith only [hh,hb,mul_le_mul_of_nonneg_left hb hd]

theorem estimates (hc : Fintype.card R = 6) (hx : ∀ i, 0 ≤ x i)
    (he : ∀ i j, 0 ≤ e i j) (hs : ∀ i j, e i j = e j i)
    (cap : ∀ i j, e i j ≤ 2) (ht : ∑ i, x i = 2*δ)
    (one : Single Z x e δ) (many : Grouped Z x e δ) :
    Estimates Z x e δ := by
  have h5 (r : R) : (univ.erase r).card = 5 := by
    rw [card_erase_of_mem (mem_univ _),card_univ,hc]
  constructor
  · intro r i j hij hi hj
    exact le_trans (add_le_add_right (keep (mem_erase.mpr ⟨hi,mem_univ _⟩)
      (mem_erase.mpr ⟨hj,mem_univ _⟩) hij (fun a b ↦ (τ (e a b))^2)
      (by rw [hs i j]) (fun _ _ _ _ _ ↦ sq_nonneg _)) _) (one r)
  · intro r i j hij
    let J := univ.erase r
    have hl : 0 ≤ pairs univ (light J e) := by
      refine div_nonneg (sum_nonneg fun a _ ↦ sum_nonneg fun b hb ↦ light_nn ?_) (by norm_num)
      have := (mem_erase.mp hb).1
      simp only [J,mem_erase,mem_univ,and_true]
      grind
    have hw : 0 ≤ ∑ a ∈ univ \ J, w x e a :=
      sum_nonneg fun a _ ↦ sum_nonneg fun b _ ↦ mul_nonneg (he _ _) (hx _)
    have hJ : J.card = 5 := h5 r
    have h := many J (.inr hJ)
    simp only [hJ,Nat.cast_ofNat,ite_true] at h
    change _ ≤ ∑ j ∈ J, Z j
    linarith only [h,hl,hw,variance J hJ hx ht,bonus he hs hij (cap i j)]
  · intro o i hi ho J
    have hJ : J.card = 4 := by
      unfold J
      rw [card_erase_of_mem (mem_erase.mpr ⟨hi,mem_univ _⟩),h5]
    have h := many J (.inl hJ)
    simp only [hJ,Nat.cast_ofNat,show (4:ℕ) ≠ 5 by decide,ite_false] at h
    have hl : 0 ≤ 2*(∑ a ∈ univ \ J, w x e a)+pairs univ (light J e) :=
      absorb hx he hs hi ho
    linarith only [h,hl,sum_nonneg (s := J) (fun j _ ↦ sq_nonneg (x j))]


/-- First line of (3), using only the induced links in each five-set. -/
def Induced (Z : R → ℝ) (e : R → R → ℝ) : Prop :=
  ∀ r, let U := univ.erase r
       let E := pairs U e
       32-9*E+E^2-(∑ i ∈ U, (∑ j ∈ U.erase i, e i j)^2)/2+
         pairs U (fun i j ↦ (τ (e i j))^2) ≤ Z r

lemma single_of_induced (hc : Fintype.card R = 6)
    (hs : ∀ i j, e i j = e j i)
    (hd : ∀ i, ∑ j ∈ univ.erase i, e i j = 2-x i)
    (ht : ∑ i, x i = 2*δ) (raw : Induced Z e) : Single Z x e δ := by
  intro r
  let U := univ.erase r
  let f (i : R) := x i + e r i
  have hu : U.card = 5 := by
    unfold U; rw [card_erase_of_mem (mem_univ _),card_univ,hc]
  have deg (i : R) (hi : i ∈ U) : ∑ j ∈ U.erase i, e i j = 2-f i := by
    have hr : r ∈ univ.erase i := mem_erase.mpr ⟨(mem_erase.mp hi).1.symm,mem_univ _⟩
    unfold U f
    rw [erase_right_comm, sum_erase_eq_sub hr, hd,hs i r]; ring
  have hf : ∑ i ∈ U, f i = 2+2*(δ-x r) := by
    unfold f U
    rw [sum_add_distrib,hd,sum_erase_eq_sub (mem_univ _),ht]; ring
  have hE : pairs U e = 4-(δ-x r) := by
    unfold pairs
    rw [sum_congr rfl deg,sum_sub_distrib,hf,sum_const,hu,nsmul_eq_mul]
    norm_num; ring
  have hD : (∑ i ∈ U, (∑ j ∈ U.erase i, e i j)^2) =
      20-4*(2+2*(δ-x r)) + ∑ i ∈ U, (f i)^2 := by
    have he (i : R) (hi : i ∈ U) :
        (∑ j ∈ U.erase i, e i j)^2 = 4-4*f i+(f i)^2 := by rw [deg i hi]; ring
    rw [sum_congr rfl he,sum_add_distrib,sum_sub_distrib,← mul_sum,hf,sum_const,hu,nsmul_eq_mul]
    norm_num
  have h := raw r
  dsimp only at h
  unfold U at hE hD
  rw [hE,hD] at h
  unfold f at h
  linarith only [h]
open TwoInequalities
open scoped Classical
variable {I : Type*} {L : I → Type*} [Fintype I] [∀ i, Fintype (L i)]
    {G : SimpleGraph (Σ i, L i)} {m : (Σ i, L i) → ℝ}

theorem six (sys : IsSystem G m) (hc : Fintype.card I = 6)
    (one : Single (fun r ↦ count G m 0 (univ.erase r))
      (deficit (link G m)) (link G m) ((∑ i, deficit (link G m) i)/2))
    (many : Grouped (fun r ↦ count G m 0 (univ.erase r))
      (deficit (link G m)) (link G m) ((∑ i, deficit (link G m) i)/2)) :
    SecondInequality G m := by
  have he := link_nonneg (G := G) sys.nonneg
  have hd := sum_link_le (G := G) sys.nonneg sys.rows sys.load
  apply six_of_estimates sys hc
  refine estimates hc ?_ he (fun i j ↦ link_symm i j) ?_ (by ring) one many
  · intro i
    exact sub_nonneg.mpr ((sum_le_sum_of_subset_of_nonneg (subset_univ (univ.erase i))
      (fun j _ _ ↦ he i j)).trans (hd i))
  · intro i j
    exact (single_le_sum (f := link G m i) (fun k _ ↦ he i k) (mem_univ j)).trans (hd i)

#check @six
#print axioms estimates
#print axioms six

theorem six_induced (sys : IsSystem G m) (hc : Fintype.card I = 6)
    (one : Induced (fun r ↦ count G m 0 (univ.erase r)) (link G m))
    (many : Grouped (fun r ↦ count G m 0 (univ.erase r))
      (deficit (link G m)) (link G m) ((∑ i, deficit (link G m) i)/2)) :
    SecondInequality G m := by
  apply six sys hc _ many
  exact single_of_induced hc (fun i j ↦ link_symm i j)
    (fun i ↦ by unfold deficit; ring) (by ring) one

#check @six_induced
#print axioms six_induced

namespace Free
abbrev Lab (_ : Fin 6) := Unit
def mass (_ : Σ i, Lab i) : ℝ := 2

lemma system : IsSystem ⊥ mass := by
  refine ⟨fun _ ↦ by norm_num [mass], fun i ↦ ?_, fun v ↦ ?_⟩
  · simp [Lab,mass]
  · simp

lemma allCounts (A : Finset (Fin 6)) : FreeLabel.count ⊥ mass 0 A = 2^A.card := by
  induction A using Finset.induction_on with
  | empty => simp [FreeLabel.count_empty]
  | @insert a A ha ih =>
    rw [count_of_free_row (G := ⊥) system.rows (fun _ _ _ ↦ by simp) (mem_insert_self a A),
      card_insert_of_notMem ha, pow_succ, mul_comm]
    apply congrArg (fun z : ℝ ↦ z * 2)
    refine Eq.trans (congrArg (FreeLabel.count ⊥ mass 0) ?_) ih
    ext b
    simp only [mem_erase,mem_insert]
    grind

lemma deletions (r : Fin 6) : count ⊥ mass 0 (univ.erase r) = 32 := by
  rw [count_eq_count,allCounts,card_erase_of_mem (mem_univ _)]
  norm_num

theorem exampleSix : SecondInequality ⊥ mass := by
  have he : link ⊥ mass = fun _ _ ↦ 0 := by
    funext a b; simp [link,FreeLabel.conflict]
  have hx : deficit (link ⊥ mass) = fun _ ↦ 2 := by
    funext i; simp [deficit,he]
  apply six_induced system (by simp)
  · intro r
    norm_num [he,pairs,τ,count_eq_count,allCounts,card_erase_of_mem]
  · rw [hx,he]
    intro J hJ
    rcases hJ with h|h <;>
      norm_num [count_eq_count,allCounts,card_erase_of_mem,h,X,w,light,heavy,pairs,τ,sum_const,nsmul_eq_mul]

#print axioms exampleSix
end Free
