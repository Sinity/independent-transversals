module
public import Four
public import Budget
@[expose] public section
noncomputable section
namespace Five
open Finset Function TwoInequalities
open FreeLabel hiding count
set_option linter.unusedSectionVars false
open scoped Classical
variable {R : Type*} {L : R → Type*} [Fintype R] [∀ r, Fintype (L r)]
    {G : SimpleGraph (Σ r, L r)} {m : (Σ r, L r) → ℝ} {S : Finset R}

def x (e : R → R → ℝ) (i : R) := 2-d e univ i
def δ (e : R → R → ℝ) := 5-E e univ
def X (e : R → R → ℝ) := ∑ i, (x e i)^2
def w (e : R → R → ℝ) (i : R) := ∑ j, e i j * x e j
def charge (e : R → R → ℝ) (i : R) := ∑ j, c (e i j)

lemma sqs {f : R → ℝ} (hf : ∀ i, 0 ≤ f i) (A : Finset R) :
    ∑ i ∈ A, (f i)^2 ≤ (∑ i ∈ A, f i)^2 := by
  rw [sq (∑ i ∈ A, f i),sum_mul]
  exact sum_le_sum fun i hi ↦ by
    rw [sq]; exact mul_le_mul_of_nonneg_left (single_le_sum (fun j _ ↦ hf j) hi) (hf i)

lemma bounds (sys : IsSystem G m) (hs : #S = 4) :
    let t := E (link G m) S - 3
    t ≤ 1 ∧ 4 - 4*t ≤ count G m 0 S ∧ 4 - 3*t/2 - t^2/2 ≤ count G m 0 S := by
  intro t
  let e := link G m
  have hn (i : R) : 0 ≤ 2 - d e S i := sub_nonneg.mpr (d2 sys S i)
  have he : ∑ i ∈ S, (2 - d e S i) = 2-2*t := by
    rw [sum_sub_distrib,sum_const,hs]; unfold t E e; norm_num; ring
  have ht : t ≤ 1 := by linarith [sum_nonneg (s := S) fun i _ ↦ hn i]
  obtain ⟨hl,hu⟩ := four sys hs
  have h0 := sum_nonneg (s := S) fun i _ ↦ sum_nonneg (s := S) fun j _ ↦ corr0 sys S i j
  refine ⟨ht,by unfold t; linarith only [hl,hu,h0],?_⟩
  have hc := sum_le_sum fun i (hi : i ∈ S) ↦ sum_le_sum fun j (hj : j ∈ S) ↦ credit sys hi hj
  have hb := loss_bound sys S
  have hq := sqs hn S
  rw [he] at hq
  have hd : (∑ i ∈ S, d e S i ^ 2) ≤ 12+4*t^2 := by
    have hh : ∑ i ∈ S, (2 - d e S i)^2 = ∑ i ∈ S, (4 - 4*d e S i + d e S i^2) :=
      sum_congr rfl fun _ _ ↦ by ring
    rw [hh,sum_add_distrib,sum_sub_distrib,sum_const,hs,← mul_sum] at hq
    have hsum : ∑ i ∈ S, d e S i = 2*(3+t) := by unfold t E e; ring
    rw [hsum] at hq; norm_num at hq; linarith
  simp only [c,sum_sub_distrib,sum_add_distrib,← sum_div] at hc hb
  unfold mu at hu
  unfold e at hd
  unfold t E d at hd ⊢
  unfold E d at hu
  unfold d at hb
  linarith only [hd,hc,hb,hu]

variable {e : R → R → ℝ}
lemma sx (hR : Fintype.card R = 5) : ∑ i, x e i = 2*δ e := by
  unfold x δ E; rw [sum_sub_distrib,sum_const,card_univ,hR]; norm_num; ring

lemma sw (sym : ∀ i j, e i j = e j i) (hR : Fintype.card R = 5) :
    ∑ i, w e i = 4*δ e - X e := by
  unfold w X; rw [sum_comm]
  have h (i : R) : ∑ j, e j i * x e i = 2*x e i - (x e i)^2 := by
    rw [← sum_mul, sum_congr rfl (fun j _ ↦ sym j i)]; unfold x d; ring
  simp only [h,sum_sub_distrib,← mul_sum,sx hR]; ring

lemma erase2 (f : R → R → ℝ) (sym : ∀ i j, f i j = f j i) (self : ∀ i, f i i = 0) (k : R) :
    (∑ i ∈ univ.erase k, ∑ j ∈ univ.erase k, f i j) = (∑ i, ∑ j, f i j) - 2*∑ j, f k j := by
  simp only [sum_erase_eq_sub (mem_univ k),sum_sub_distrib,self]
  rw [sum_congr rfl (fun i (_ : i ∈ univ) ↦ sym i k)]
  ring

lemma Edel (sym : ∀ i j, e i j = e j i) (self : ∀ i, e i i = 0) (k : R) :
    E e (univ.erase k) = 3-δ e + x e k := by
  unfold x δ E d; rw [erase2 e sym self]; ring

lemma Dsq (hR : Fintype.card R = 5) :
    (∑ i, d e univ i ^ 2) = 20-8*δ e + X e := by
  have hh (i : R) : d e univ i ^ 2 = 4-4*x e i + x e i^2 := by unfold x; ring
  simp only [hh,sum_add_distrib,sum_sub_distrib,sum_const,card_univ,hR,← mul_sum,sx hR]
  unfold X; norm_num; ring

lemma expand (hR : Fintype.card R = 5) (sym : ∀ i j, e i j = e j i)
    (self : ∀ i, e i i = 0) (k : R) :
    mu e (univ.erase k) =
      5+9*δ e/2 - (4+δ e)*x e k + x e k^2 + (δ e^2-X e)/2 - w e k +
      charge e k - (∑ i, charge e i)/4 := by
  have hk : ∑ j, e k j = 2-x e k := by unfold x d; ring
  have ht : ∑ i, ∑ j, e i j = 10-2*δ e := by unfold δ E d; ring
  have hr : ∑ i ∈ univ.erase k, d e (univ.erase k) i ^ 2 =
      20-8*δ e+X e - 4*(2-x e k) + 2*w e k + (∑ j, e k j^2) - (2-x e k)^2 := by
    have h (i : R) : d e (univ.erase k) i ^ 2 =
        d e univ i ^ 2 - 4*e k i + 2*(e k i*x e i) + e k i^2 := by
      unfold x d; rw [sum_erase_eq_sub (mem_univ k),sym i k]; ring
    rw [sum_erase_eq_sub (mem_univ k),sum_congr rfl fun i _ ↦ h i,
      sum_add_distrib,sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,Dsq hR,hk,h k,self]
    have hkk : d e univ k = 2-x e k := hk
    rw [hkk]; unfold w; ring
  have hsq := erase2 (fun i j ↦ e i j ^ 2) (fun i j ↦ by rw [sym i j])
    (fun i ↦ by simp [self]) k
  unfold mu
  rw [Edel sym self,hsq,hr]
  unfold charge c
  simp only [sum_sub_distrib,hk,ht]
  ring

def Paid (G : SimpleGraph (V L)) (m : V L → ℝ) (p : R → ℝ) (s : R → R → ℝ) :=
  ∀ i j, (1-2*(p i+p j)) * c (link G m i j) - loss G m univ i j / 2 + s i j ≤
      ∑ k ∈ rest univ i j, p k * corr G m (univ.erase k) i j

lemma averagePay (sys : IsSystem G m) (hR : Fintype.card R = 5)
    {p : R → ℝ} {s : R → R → ℝ} (paid : Paid G m p s) :
    let e := link G m
    (∑ i, charge e i) - 4*(∑ i, p i * charge e i) - (2*δ e-X e/2) + (∑ i, ∑ j, s i j) ≤
      ∑ k, p k * ∑ i ∈ univ.erase k, ∑ j ∈ univ.erase k, corr G m (univ.erase k) i j := by
  intro e
  have hh := sum_le_sum (s := univ) fun i _ ↦ sum_le_sum (s := univ) fun j _ ↦ paid i j
  simp only [mul_sum]
  rw [interchange (fun k i j ↦ p k * corr G m (univ.erase k) i j)]
  refine le_trans ?_ hh
  have hl := loss_bound sys univ
  rw [sum_sub_distrib,← sum_div,Dsq hR] at hl
  have hE : ∑ i, d e univ i = 10-2*δ e := by unfold δ E; ring
  change (∑ i, ∑ j, loss G m univ i j) ≤ 2*((∑ i, d e univ i) - (20-8*δ e+X e)/2) at hl
  rw [hE] at hl
  have sym : (∑ i, ∑ j, p j * c (e i j)) = ∑ i, p i * charge e i := by
    rw [sum_comm]
    refine sum_congr rfl fun j _ ↦ ?_
    unfold charge e; rw [mul_sum]
    exact sum_congr rfl fun i _ ↦ by rw [link_symm i j]
  have term (i j : R) : (1-2*(p i+p j)) * c (link G m i j) =
      c (e i j) - 2*(p i*c (e i j)) - 2*(p j*c (e i j)) := by unfold e; ring
  simp only [term,sum_add_distrib,sum_sub_distrib,← sum_div,← mul_sum]
  rw [sym]
  unfold charge at *
  linarith only [hl]

lemma quadratic {D Y a : ℝ} (hd : D ≤ 5) (ha : a ≤ 2*D/3) (hy : Y ≤ 4*D^2) :
    D^2/9 ≤ 8*D/3 - (4+D)*a + a^2 + D^2/2 - Y/24 := by
  have hh := mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ 4+D-a-2*D/3 by linarith)
  linarith only [hh,hy]

lemma weightedNumbers (sys : IsSystem G m) (hR : Fintype.card R = 5)
    {p : R → ℝ} (hp : Balanced p) :
    let e := link G m
    δ e^2/9 ≤ 4*δ e - (4+δ e)*(∑ i, p i*x e i) + (∑ i, p i*x e i^2)
      + δ e^2/2 - 3*X e/8 - (∑ i, p i*w e i) := by
  intro e
  have hn : ∀ i j, 0 ≤ e i j := link_nonneg sys.nonneg
  have hx (i : R) : 0 ≤ x e i := sub_nonneg.mpr (d2 sys univ i)
  have hw (i : R) : 0 ≤ w e i := sum_nonneg fun j _ ↦ mul_nonneg (hn i j) (hx j)
  have avg (f : R → ℝ) (hf : ∀ i, 0 ≤ f i) : ∑ i, p i * f i ≤ (1/3)*∑ i, f i := by
    rw [mul_sum]; exact sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hp.third hR i) (hf i)
  have h1 := avg (x e) hx
  have h2 := avg (w e) hw
  rw [sx hR] at h1
  rw [sw (show ∀ i j, e i j = e j i from link_symm) hR] at h2
  have h3 := sqs hx univ
  rw [sx hR] at h3
  have hd : δ e ≤ 5 := sub_le_self _ (div_nonneg
    (sum_nonneg fun i _ ↦ sum_nonneg fun j _ ↦ hn i j) zero_le_two)
  let a := ∑ i, p i*x e i
  have hj : a^2 ≤ ∑ i, p i*x e i^2 := by
    have hh : ∑ i, (2*a*(p i*x e i) - a^2*p i) ≤ ∑ i, p i*x e i^2 :=
      sum_le_sum fun i _ ↦ by linarith only [mul_nonneg (hp.nn i) (sq_nonneg (x e i-a))]
    rw [sum_sub_distrib,← mul_sum,← mul_sum,hp.norm] at hh
    unfold a at *; linarith only [hh]
  refine (quadratic hd (a := a) (Y := X e) (by unfold a; linarith)
    (by unfold X; linarith)).trans ?_
  unfold a at *; linarith only [hj,h2]

lemma card4 (hR : Fintype.card R = 5) (k : R) : #(univ.erase k) = 4 := by
  rw [card_erase_of_mem (mem_univ k),card_univ,hR]

theorem withSlack (sys : IsSystem G m) (hR : Fintype.card R = 5)
    {p : R → ℝ} (hp : Balanced p) {s : R → R → ℝ} (paid : Paid G m p s) :
    5 + δ (linkMass G m)^2/9 + (∑ i, ∑ j, s i j)/4 ≤ ∑ k, p k * count G m 0 (univ.erase k) := by
  rw [linkMass_eq]
  let e := link G m
  let B := 5+9*δ e/2+(δ e^2-X e)/2 - (∑ i, charge e i)/4
  let F (k : R) := ∑ i ∈ univ.erase k, ∑ j ∈ univ.erase k, corr G m (univ.erase k) i j
  have hh (k : R) :
      p k * B - (4+δ e)*(p k * x e k) + p k*x e k^2 - p k*w e k +
      p k*charge e k + p k*F k / 4 ≤ p k * count G m 0 (univ.erase k) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (four sys (card4 hR k)).2 (hp.nn k))
    rw [expand hR link_symm link_self]
    unfold F B e; exact le_of_eq (by ring)
  refine le_trans ?_ (sum_le_sum fun k _ ↦ hh k)
  simp only [sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum,← sum_div,hp.norm]
  have h1 := averagePay sys hR paid
  have h2 := weightedNumbers sys hR hp
  unfold B F e
  linarith only [h1,h2]
/-- Equation (1) of Five.md, with the original v2 counts and link masses. -/
theorem weighted (sys : IsSystem G m) (hR : Fintype.card R = 5)
    {p : R → ℝ} (hp : Balanced p) :
    5 + δ (linkMass G m)^2/9 ≤ ∑ k, p k * count G m 0 (univ.erase k) := by
  have hh := withSlack sys hR hp (s := fun _ _ ↦ 0) (fun i j ↦ by
    rw [add_zero]; exact pay sys hR hp i j)
  simpa using hh
end Five
