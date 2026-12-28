import CacEnum

/-!
# One step of the enumeration, and closing a run to a cycle
-/

namespace Cactus
open Finset

/-- what the enumeration uses about the links `0,…,n` between `n+2` successive rows -/
structure Run (n : ℕ) (H : ℕ → Lk) : Prop where
  ne : ∀ i ≤ n, ∃ a b, H i a b = true
  o : ∀ i ≤ n, ∀ a, dout (H i) a ≤ 2
  i : ∀ i ≤ n, ∀ a, din (H i) a ≤ 2
  deg : ∀ i < n, ∀ x, din (H i) x + dout (H (i + 1)) x ≤ 2
  nok : NoK n H
  sat : ∀ i, 1 ≤ i → i < n → ∀ a b, H i a b = false → din (H (i - 1)) a + dout (H i) a = 1 →
    din (H i) b + dout (H (i + 1)) b ≠ 1

lemma Run.le {n m : ℕ} {H : ℕ → Lk} (h : Run n H) (hm : m ≤ n) : Run m H :=
  ⟨fun i hi => h.ne i (by omega), fun i hi => h.o i (by omega), fun i hi => h.i i (by omega),
    fun i hi => h.deg i (by omega), fun i hi => h.nok i (by omega),
    fun i h1 h2 => h.sat i h1 (by omega)⟩

lemma app_inv (π : Equiv.Perm L) (a : L) : π (π⁻¹ a) = a := π.apply_symm_apply a

/-- a removable window with at most `m` rows -/
def Win (n m : ℕ) (H : ℕ → Lk) : Prop :=
  ∃ i k M, 1 ≤ k ∧ k ≤ m ∧ i + k ≤ n ∧ Rem k (fun t => H (i + t)) M

lemma Win.mono {n m n' m' : ℕ} {H : ℕ → Lk} (h : Win n m H) (hn : n ≤ n') (hm : m ≤ m') :
    Win n' m' H := by
  obtain ⟨i, k, M, h1, h2, h3, h4⟩ := h
  exact ⟨i, k, M, h1, h2.trans hm, h3.trans hn, h4⟩

/-- the run is `l` after renaming -/
def Iso (n : ℕ) (H : ℕ → Lk) (l : List ℕ) : Prop :=
  l.length = n + 1 ∧ ∃ π : ℕ → Equiv.Perm L, ∀ i ≤ n, H i = rn π (dec l) i

/-- the list has all runs without a removable window -/
def Cov (n : ℕ) (T : List (List ℕ)) : Prop :=
  ∀ H, Run n H → Win n n H ∨ ∃ l ∈ T, Iso n H l

/-- the list has all runs without a removable window with fewer rows -/
def Cov' (n : ℕ) (T : List (List ℕ)) : Prop :=
  ∀ H, Run n H → Win n (n - 1) H ∨ ∃ l ∈ T, Iso n H l

lemma rn_congr_at {π π' : ℕ → Equiv.Perm L} {H H' : ℕ → Lk} {i : ℕ} (h1 : π i = π' i)
    (h2 : π (i + 1) = π' (i + 1)) (h : H i = H' i) : rn π H i = rn π' H' i := by
  unfold rn; rw [h1, h2, h]

lemma dec_drop (X : List ℕ) (j t : ℕ) : dec (X.drop j) t = dec X (j + t) := by
  unfold dec; congr 1; simp [List.getD_eq_getElem?_getD]

/-- a window of the run from an entry of the table -/
lemma win_of_iso {n j e : ℕ} {H : ℕ → Lk} {X Y : List ℕ} (hX : X.length = n + 1)
    {π : ℕ → Equiv.Perm L} (hH : ∀ i ≤ n, H i = rn π (dec X) i) (hY : WRem Y)
    (h : isoB (X.drop j) Y e = true) : Win n (n - j) H := by
  obtain ⟨h1, h2⟩ := isoB_spec h
  obtain ⟨y2, M, R⟩ := hY
  rw [List.length_drop, hX] at h1 h2
  refine ⟨j, Y.length - 1, _, by omega, by omega, by omega,
    ((R.rn (prm e)).rn fun i => π (j + i)).congr fun t ht => ?_⟩
  have e1 : (Cactus.rn (prm e) (dec Y)) t = dec X (j + t) := by
    rw [← h2 t (by omega), dec_drop]
  rw [hH (j + t) (by omega)]
  unfold rn at e1 ⊢
  rw [← e1]
  rfl

/-! ### A step -/

/-- the check of the extension of the run `B` by the link `f` with the hint `h` -/
def stepOk (W R : Tb) (B : List ℕ) (f h : ℕ) : Bool :=
  match h % 3 with
  | 0 => Nat.ble 2 B.length && !Nat.testBit (nib (B.getD (B.length - 1) 0) (h / 3 % 4)) (h / 12 % 4) &&
      Nat.beq (pc (col (B.getD (B.length - 2) 0) (h / 3 % 4))
        + pc (nib (B.getD (B.length - 1) 0) (h / 3 % 4))) 1 &&
      Nat.beq (pc (col (B.getD (B.length - 1) 0) (h / 12 % 4)) + pc (nib f (h / 12 % 4))) 1
  | 1 => Nat.ble 1 (h / 3 % 8) && Nat.ble (h / 3 % 8 + 1) B.length &&
      isoB ((B ++ [f]).drop (h / 3 % 8)) (gt2 W (h / 24 % 4096)) (h / 98304)
  | _ => isoB (B ++ [f]) (gt2 R (h / 24 % 4096)) (h / 98304)

def chk (W R : Tb) (B : List ℕ) : List ℕ → List ℕ → Bool
  | [], _ => true
  | _ :: _, [] => false
  | f :: fs, h :: hs => stepOk W R B f h && chk W R B fs hs

lemma chk_spec {W R : Tb} {B fs hs : List ℕ} (h : chk W R B fs hs = true) :
    ∀ f ∈ fs, ∃ h, stepOk W R B f h = true := by
  induction fs generalizing hs with
  | nil => simp
  | cons f fs ih => cases hs with
    | nil => cases h
    | cons x hs =>
      rw [chk, Bool.and_eq_true] at h
      intro f' hf'
      rcases List.mem_cons.1 hf' with rfl | hf'
      · exact ⟨x, h.1⟩
      · exact ih h.2 f' hf'

/-- the first row of the new link can have the given numbers of conflicts -/
def cmp (c : ℕ) (e : Q4) : Bool :=
  Nat.ble (pc (col c 0) + e.1) 2 && Nat.ble (pc (col c 1) + e.2.1) 2 &&
    Nat.ble (pc (col c 2) + e.2.2.1) 2 && Nat.ble (pc (col c 3) + e.2.2.2) 2

/-- the links that can follow the link `c` -/
def nx (F : Fr) (c : ℕ) : List ℕ := F.flatMap fun g => if cmp c g.1 then g.2 else []

/-- all extensions of a run -/
def extOk (F : Fr) (W R : Tb) (B : List ℕ × List ℕ) : Bool :=
  chk W R B.1 (nx F (B.1.getD (B.1.length - 1) 0)) B.2

lemma isoB_ne {X Y : List ℕ} {e : ℕ} (hX : X ≠ []) (h : isoB X Y e = true) : Y ≠ [] := by
  rintro rfl
  cases X with
  | nil => exact hX rfl
  | cons x X => cases h

theorem ext_spec {F : Fr} {W R : Tb} {n : ℕ} {B : List ℕ × List ℕ} (hF : frOk false F = true)
    (hW : TbAll W WRem) (h : extOk F W R B = true) {H : ℕ → Lk} (hR : Run (n + 1) H)
    (hI : Iso n H B.1) : Win (n + 1) n H ∨ ∃ l ∈ R.flatten, Iso (n + 1) H l := by
  obtain ⟨hl, π, hπ⟩ := hI
  -- the new link
  set K : Lk := fun a b => H (n + 1) ((π (n + 1))⁻¹ a) b with hK
  have dK : ∀ a, dout K (π (n + 1) a) = dout (H (n + 1)) a := fun a => by
    unfold dout; simp [hK]
  have iK : ∀ b, din K b = din (H (n + 1)) b := fun b => by
    have := din_rn (fun i => if i = 0 then (π (n + 1))⁻¹ else 1) (fun _ => H (n + 1)) 0 b
    exact this
  obtain ⟨g, hg, f, hf, hd, γ, hγ⟩ := free_cover hF (K := K)
    (fun a => by
      obtain ⟨a, rfl⟩ := (π (n + 1)).surjective a
      rw [dK]; exact hR.o _ le_rfl a)
    (fun b => by rw [iK]; exact hR.i _ le_rfl b)
    (by obtain ⟨a, b, h⟩ := hR.ne (n + 1) le_rfl
        exact ⟨π (n + 1) a, b, by simp only [hK]; simpa using h⟩)
    (fun _ a a' b b' ha hb => hR.nok (n + 1) le_rfl _ _ b b' (fun h => ha ((π (n + 1))⁻¹.injective h)) hb)
  set X := B.1 ++ [f] with hX
  have hXl : X.length = n + 2 := by simp [hX, hl]
  have dX : ∀ i ≤ n, dec X i = dec B.1 i := fun i hi => by
    unfold dec
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
    simp only [hX]
    rw [List.getElem_append_left]
  have dX' : dec X (n + 1) = lk f := by
    unfold dec
    rw [List.getD_eq_getElem _ _ (by omega)]
    simp only [hX]
    rw [List.getElem_append_right (by omega)]
    simp
  set π' : ℕ → Equiv.Perm L := fun i => if i ≤ n + 1 then π i else γ with hπ'
  have p1 : ∀ i ≤ n + 1, π' i = π i := fun i hi => ite_eq_left hi
  have p2 : π' (n + 1 + 1) = γ := ite_eq_right (by omega)
  have hH : ∀ i ≤ n + 1, H i = rn π' (dec X) i := by
    intro i hi
    rcases hi.lt_or_eq with hi | rfl
    · rw [hπ i (by omega)]
      exact rn_congr_at (p1 i (by omega)).symm (p1 _ (by omega)).symm (dX i (by omega)).symm
    · funext a b
      unfold rn
      rw [dX', p1 _ le_rfl, p2, ← hγ]
      simp [hK]
  have last : dec B.1 n = lk (B.1.getD (B.1.length - 1) 0) := by unfold dec; rw [hl]; rfl
  -- it is one of the tested links
  have hc : cmp (B.1.getD (B.1.length - 1) 0) g.1 = true := by
    have : ∀ x : L, pc (col (B.1.getD (B.1.length - 1) 0) x) + ev g.1 x ≤ 2 := fun x => by
      obtain ⟨x, rfl⟩ := (π (n + 1)).surjective x
      rw [← din_lk, ← last, ← hd, dK, ← din_rn, ← hπ n le_rfl]
      exact hR.deg n (by omega) x
    unfold cmp
    simp only [Bool.and_eq_true, Nat.ble_eq]
    exact ⟨⟨⟨this 0, this 1⟩, this 2⟩, this 3⟩
  obtain ⟨h, hh⟩ := chk_spec h f (List.mem_flatMap.2 ⟨g, hg, by rw [ite_eq_left hc]; exact hf⟩)
  unfold stepOk at hh
  split at hh
  · -- the run is not saturated
    exfalso
    simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, Bool.not_eq_true'] at hh
    obtain ⟨⟨⟨b2, h1⟩, h2⟩, h3⟩ := hh
    have n1 : 1 ≤ n := by omega
    set a : L := ⟨h / 3 % 4, Nat.mod_lt _ (by decide)⟩ with ha
    set b : L := ⟨h / 12 % 4, Nat.mod_lt _ (by decide)⟩ with hb
    have prev : dec B.1 (n - 1) = lk (B.1.getD (B.1.length - 2) 0) := by
      unfold dec; rw [hl]; rfl
    refine hR.sat n n1 (by omega) ((π n)⁻¹ a) ((π (n + 1))⁻¹ b) ?_ ?_ ?_
    · rw [hπ n le_rfl]; unfold rn; rw [last, app_inv, app_inv]; exact h1
    · have e : π (n - 1 + 1) = π n := by rw [Nat.sub_add_cancel n1]
      rw [hπ n le_rfl, hπ (n - 1) (by omega), din_rn, dout_rn, e, last, prev, din_lk, dout_lk]
      simpa using h2
    · rw [hH (n + 1) le_rfl, hπ n le_rfl, din_rn, dout_rn, p1 _ le_rfl, last, dX', din_lk, dout_lk]
      simpa using h3
  · -- a window
    simp only [Bool.and_eq_true, Nat.ble_eq] at hh
    have hne : X.drop (h / 3 % 8) ≠ [] := by
      rw [← List.length_pos_iff_ne_nil, List.length_drop]; omega
    have hY := gt2_spec hW (isoB_ne hne hh.2)
    exact Or.inl ((win_of_iso hXl hH hY hh.2).mono le_rfl (by omega))
  · -- a run of the list
    right
    have hne : X ≠ [] := by rw [← List.length_pos_iff_ne_nil]; omega
    have hmem := gt2_spec (P := fun l => l ∈ R.flatten)
      (fun c hc l hl => List.mem_flatten.2 ⟨c, hc, hl⟩) (isoB_ne hne hh)
    obtain ⟨h1, h2⟩ := isoB_spec hh
    refine ⟨_, hmem, by rw [← h1, hXl], fun i => prm (h / 98304) i * π' i, fun i hi => ?_⟩
    rw [hH i hi]
    have := h2 i (by rw [← hX, hXl]; omega)
    funext x y
    unfold rn at this ⊢
    rw [this]
    rfl


/-- the runs of a level together with the hints for their extensions -/
abbrev Lv := List (List ℕ × List ℕ)

lemma cov_step {F : Fr} {W R : Tb} {n : ℕ} {T : List (List ℕ)} {S : Lv} (hF : frOk false F = true)
    (hW : TbAll W WRem) (hS : S.map Prod.fst = T) (h : ∀ B ∈ S, extOk F W R B = true) (hT : Cov n T) :
    Cov' (n + 1) R.flatten := by
  intro H hH
  rcases hT H (hH.le (by omega)) with h1 | ⟨l, hl, h1⟩
  · exact Or.inl (h1.mono (by omega) (by omega))
  · subst hS
    obtain ⟨B, hB, rfl⟩ := List.mem_map.1 hl
    exact ext_spec hF hW (h B hB) hH h1

/-- entries of the list that are windows themselves -/
def selfOk (W : Tb) (l : List ℕ × ℕ) : Bool :=
  Nat.ble 2 l.1.length && isoB l.1 (gt2 W (l.2 % 4096)) (l.2 / 4096)

lemma cov_split {W R : Tb} {n : ℕ} {T : List (List ℕ)} {U : List (List ℕ × ℕ)}
    (hW : TbAll W WRem) (hU : U.all (selfOk W) = true) (hR : R.flatten = T ++ U.map Prod.fst)
    (h : Cov' n R.flatten) : Cov n T := by
  intro H hH
  rcases h H hH with h1 | ⟨l, hl, h1⟩
  · exact Or.inl (h1.mono le_rfl (by omega))
  · rw [hR, List.mem_append] at hl
    rcases hl with hl | hl
    · exact Or.inr ⟨l, hl, h1⟩
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hl
      have := List.all_eq_true.1 hU u hu
      unfold selfOk at this
      rw [Bool.and_eq_true, Nat.ble_eq] at this
      obtain ⟨π, hπ⟩ := h1.2
      have hY := gt2_spec hW (isoB_ne (by rw [← List.length_pos_iff_ne_nil]; omega) this.2)
      refine Or.inl ((win_of_iso (j := 0) h1.1 hπ hY this.2).mono le_rfl (by omega))

/-- the start: single links -/
lemma cov_zero {F : Fr} {R : Tb} {hs : List ℕ} (hF : frOk false F = true)
    (h : chk [] R [] (F.flatMap fun g => g.2) hs = true) : Cov 0 R.flatten := by
  intro H hH
  right
  obtain ⟨g, hg, f, hf, -, γ, hγ⟩ := free_cover hF (K := H 0) (hH.o 0 le_rfl) (hH.i 0 le_rfl)
    (hH.ne 0 le_rfl) (fun _ => hH.nok 0 le_rfl)
  obtain ⟨h, hh⟩ := chk_spec h f (List.mem_flatMap.2 ⟨g, hg, hf⟩)
  unfold stepOk at hh
  split at hh
  · simp at hh
  · simp at hh
  · rw [List.nil_append] at hh
    have hmem := gt2_spec (P := fun l => l ∈ R.flatten)
      (fun c hc l hl => List.mem_flatten.2 ⟨c, hc, hl⟩) (isoB_ne (by simp) hh)
    obtain ⟨h1, h2⟩ := isoB_spec hh
    refine ⟨_, hmem, by rw [← h1]; rfl,
      fun i => prm (h / 98304) i * if i = 0 then 1 else γ, fun i hi => ?_⟩
    obtain rfl : i = 0 := by omega
    have := h2 0 (by simp)
    have e : dec [f] 0 = lk f := rfl
    rw [e] at this
    funext a b
    rw [hγ, this]
    rfl

/-! ### Links -/

/-- the system of the root and one row -/
def lnk (K : Lk) (i : ℕ) : Lk := if i = 0 then K else fun _ _ => false

/-- the check of the link `f` with the hint `h` -/
def linkOk (C : Tb) (f h : ℕ) : Bool :=
  match gt2 C (h % 4096) with
  | [y, 0] => isoB [f] [y] (h / 4096)
  | _ => false

def linksOk (C : Tb) : List ℕ → List ℕ → Bool
  | [], _ => true
  | _ :: _, [] => false
  | f :: fs, h :: hs => linkOk C f h && linksOk C fs hs

lemma linksOk_spec {C : Tb} {fs hs : List ℕ} (h : linksOk C fs hs = true) :
    ∀ f ∈ fs, ∃ h, linkOk C f h = true := by
  induction fs generalizing hs with
  | nil => simp
  | cons f fs ih => cases hs with
    | nil => cases h
    | cons x hs =>
      rw [linksOk, Bool.and_eq_true] at h
      intro f' hf'
      rcases List.mem_cons.1 hf' with rfl | hf'
      · exact ⟨x, h.1⟩
      · exact ih h.2 f' hf'

/-- every link has a rooted law -/
theorem link_rooted {F : Fr} {C : Tb} {hs : List ℕ} (hF : frOk true F = true) (hC : TbAll C CRC)
    (h : linksOk C (F.flatMap fun g => g.2) hs = true) {K : Lk} (h1 : ∀ a, dout K a ≤ 2)
    (h2 : ∀ b, din K b ≤ 2) (h3 : ∃ a b, K a b = true) : RC 1 (lnk K) := by
  obtain ⟨g, hg, f, hf, -, γ, hγ⟩ := free_cover hF h1 h2 h3 (fun h => by cases h)
  obtain ⟨h, hh⟩ := linksOk_spec h f (List.mem_flatMap.2 ⟨g, hg, hf⟩)
  unfold linkOk at hh
  split at hh
  · rename_i y hy
    have hY := gt2_spec hC (i := h % 4096) (by rw [hy]; simp)
    rw [hy] at hY
    obtain ⟨-, e⟩ := isoB_spec hh
    have e := e 0 (by simp)
    have R : RC 1 (dec [y, 0]) := hY.2
    refine (R.rn (fun i => if i = 1 then prm (h / 4096) 1 * γ else prm (h / 4096) 0) (by simp)).congr
      fun i hi => ?_
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl
    · funext a b
      have e' := congrFun (congrFun e a) (γ b)
      simp only [lnk, ite_true]
      rw [hγ]
      exact e'
    · funext a b
      have h0 : ∀ a b, lk 0 a b = false := by decide
      have : ∀ a b, dec [y, 0] 1 a b = false := h0
      simp only [lnk, rn, this]
      simp
  · cases hh

/-- the case of two rows -/
theorem fin1_of_links (h : ∀ K : Lk, (∀ a, dout K a ≤ 2) → (∀ b, din K b ≤ 2) →
    (∃ a b, K a b = true) → RC 1 (lnk K)) : Fin1 := by
  intro H hV
  set K : Lk := fun a b => H 0 a b || H 1 b a with hK
  have o : ∀ a, dout K a ≤ dout (H 0) a + din (H 1) a := fun a => by
    unfold dout din
    refine (card_le_card fun y hy => ?_).trans (card_union_le _ _)
    simpa [hK] using hy
  have i : ∀ b, din K b ≤ din (H 0) b + dout (H 1) b := fun b => by
    unfold dout din
    refine (card_le_card fun y hy => ?_).trans (card_union_le _ _)
    simpa [hK] using hy
  obtain ⟨κ, k1, k2, k3⟩ := h K (fun a => (o a).trans (hV.root a))
    (fun b => (i b).trans (hV.deg 0 (by omega) b))
    (by obtain ⟨a, b, h⟩ := hV.ne 0 (by omega); exact ⟨a, b, by simp [hK, h]⟩)
  refine ⟨κ, k1, fun a z hz => ?_, k3.mono (fun j x hx => ?_) fun a ha => ?_⟩
  · have l := k2 a z hz
    have h0 : H 0 a (z 0) = false ∧ H 1 (z 0) a = false := by
      have : K a (z 0) = false := l.first 0 rfl
      simpa [hK] using this
    refine ⟨fun j _ => ?_, fun j j' hj => ?_, fun j _ => ?_⟩
    · rw [Subsingleton.elim j 0]; exact h0.1
    · unfold ps at hj; omega
    · rw [Subsingleton.elim j 0]; exact h0.2
  · have hj : ps 1 j = 1 := by unfold ps; omega
    rw [hj, mem_hst_iff] at hx ⊢
    refine ⟨?_, by simp [lnk, dout]⟩
    have := i x
    simp only [Nat.sub_self] at hx ⊢
    change din K x = 0
    omega
  · rw [mem_Dr] at ha ⊢
    refine ha.trans ?_
    have e : din (lnk K 1) a = 0 := by simp [lnk, din]
    rw [e, add_zero]
    exact o a

/-! ### Closing a run -/

/-- the check of the cycle that arises from the run `l` when the label `a` of the first row is the
label `pv s a` of the last row -/
def closeOk (C : Tb) (l : List ℕ) (s h : ℕ) : Bool :=
  match h % 3 with
  | 0 => Nat.ble 3 (pc (nib (l.getD 0 0) (h / 3 % 4))
      + pc (col (l.getD (l.length - 1) 0) (pv s (h / 3 % 4))))
  | 1 => Nat.beq (pc (nib (l.getD 0 0) (h / 3 % 4))
      + pc (col (l.getD (l.length - 1) 0) (pv s (h / 3 % 4)))) 0 &&
      (Nat.beq (pc (col (l.getD 0 0) (h / 12 % 4)) + pc (nib (l.getD 1 0) (h / 12 % 4))) 1 ||
        Nat.beq (pc (col (l.getD (l.length - 2) 0) (h / 12 % 4))
          + pc (nib (l.getD (l.length - 1) 0) (h / 12 % 4))) 1)
  | _ => isoB l (gt2 C (h / 24 % 4096)) (h / 98304) &&
      Nat.ble (h / 98304 % 32 + 1) 24 && Nat.ble (h / 98304 / 32 ^ l.length % 32 + 1) 24 &&
      Nat.beq (pv (h / 98304 / 32 ^ l.length % 32) (pv s 0)) (pv (h / 98304 % 32) 0) &&
      Nat.beq (pv (h / 98304 / 32 ^ l.length % 32) (pv s 1)) (pv (h / 98304 % 32) 1) &&
      Nat.beq (pv (h / 98304 / 32 ^ l.length % 32) (pv s 2)) (pv (h / 98304 % 32) 2) &&
      Nat.beq (pv (h / 98304 / 32 ^ l.length % 32) (pv s 3)) (pv (h / 98304 % 32) 3)

/-- all 24 ways to close the run -/
def closeAll (C : Tb) : ℕ → List ℕ × List ℕ → Bool
  | s, (l, h :: hs) => closeOk C l s h && closeAll C (s + 1) (l, hs)
  | s, (_, []) => Nat.beq s 24

lemma closeAll_spec {C : Tb} {l hs : List ℕ} {s : ℕ} (h : closeAll C s (l, hs) = true) :
    ∀ i, s ≤ i → i < 24 → ∃ h, closeOk C l i h = true := by
  induction hs generalizing s with
  | nil => intro i h1 h2; rw [closeAll, Nat.beq_eq] at h; omega
  | cons x hs ih =>
    rw [closeAll, Bool.and_eq_true] at h
    intro i h1 h2
    rcases h1.eq_or_lt with rfl | h1
    · exact ⟨x, h.1⟩
    · exact ih h.2 i h1 h2

lemma all_perms : ∀ a b c d : L, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    ∃ i : Fin 24, pf i 0 = a ∧ pf i 1 = b ∧ pf i 2 = c ∧ pf i 3 = d := by decide +kernel

lemma perm_code (σ : Equiv.Perm L) : ∃ i < 24, ∀ a : L, (σ a : ℕ) = pv i a := by
  have ne : ∀ a b : L, a ≠ b → σ a ≠ σ b := fun a b h h' => h (σ.injective h')
  obtain ⟨i, h0, h1, h2, h3⟩ := all_perms (σ 0) (σ 1) (σ 2) (σ 3) (ne _ _ (by decide))
    (ne _ _ (by decide)) (ne _ _ (by decide)) (ne _ _ (by decide)) (ne _ _ (by decide))
    (ne _ _ (by decide))
  refine ⟨i, i.2, forall4.2 ⟨?_, ?_, ?_, ?_⟩⟩
  exacts [congrArg Fin.val h0.symm, congrArg Fin.val h1.symm, congrArg Fin.val h2.symm,
    congrArg Fin.val h3.symm]

theorem close_spec {C : Tb} {n : ℕ} {l : List ℕ × List ℕ} (hC : TbAll C CRC)
    (h : closeAll C 0 l = true) (hn : 2 ≤ n) {H : ℕ → Lk} (hV : V n H) (hS : Sat n H)
    (hI : Iso n H l.1) : RC n H := by
  obtain ⟨hl, π, hπ⟩ := hI
  obtain ⟨s, hs, hsσ⟩ := perm_code (π (n + 1) * (π 0)⁻¹)
  have hsσ : ∀ x : L, ((π (n + 1) x : L) : ℕ) = pv s (π 0 x) := fun x => by
    rw [← hsσ]; simp
  obtain ⟨h, hh⟩ := closeAll_spec h s (Nat.zero_le _) hs
  have d0 : dec l.1 0 = lk (l.1.getD 0 0) := rfl
  have d1 : dec l.1 1 = lk (l.1.getD 1 0) := rfl
  have dn : dec l.1 n = lk (l.1.getD (l.1.length - 1) 0) := by unfold dec; rw [hl]; rfl
  have dn' : dec l.1 (n - 1) = lk (l.1.getD (l.1.length - 2) 0) := by unfold dec; rw [hl]; rfl
  have root : ∀ x, dout (H 0) x + din (H n) x = pc (nib (l.1.getD 0 0) (π 0 x))
      + pc (col (l.1.getD (l.1.length - 1) 0) (pv s (π 0 x))) := fun x => by
    rw [hπ 0 (by omega), hπ n le_rfl, dout_rn, din_rn, d0, dn, dout_lk, din_lk, hsσ]
  unfold closeOk at hh
  split at hh
  · exfalso
    rw [Nat.ble_eq] at hh
    set a : L := ⟨h / 3 % 4, Nat.mod_lt _ (by decide)⟩ with ha
    have := hV.root ((π 0)⁻¹ a)
    rw [root, app_inv] at this
    change 3 ≤ pc (nib _ (a : ℕ)) + pc (col _ (pv s (a : ℕ))) at hh
    omega
  · exfalso
    simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq] at hh
    obtain ⟨h1, h2⟩ := hh
    set a : L := ⟨h / 3 % 4, Nat.mod_lt _ (by decide)⟩ with ha
    set b : L := ⟨h / 12 % 4, Nat.mod_lt _ (by decide)⟩ with hb
    obtain ⟨s1, s2⟩ := hS.2 ((π 0)⁻¹ a) (by rw [root, app_inv]; exact h1)
    rcases h2 with h2 | h2
    · refine s1 ((π 1)⁻¹ b) ?_
      rw [hπ 0 (by omega), hπ 1 (by omega), dout_rn, din_rn, d0, d1, dout_lk, din_lk, zero_add,
        app_inv]
      exact h2
    · refine s2 ((π n)⁻¹ b) ?_
      rw [hπ n le_rfl, hπ (n - 1) (by omega), dout_rn, din_rn, dn, dn', dout_lk, din_lk,
        Nat.sub_add_cancel (by omega), app_inv]
      exact h2
  · simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at hh
    obtain ⟨⟨⟨⟨⟨⟨h1, p1⟩, p2⟩, q0⟩, q1⟩, q2⟩, q3⟩ := hh
    have hY := gt2_spec hC (isoB_ne (by rw [← List.length_pos_iff_ne_nil]; omega) h1)
    obtain ⟨e1, e2⟩ := isoB_spec h1
    set Y := gt2 C (h / 24 % 4096)
    set e := h / 98304
    have hYn : Y.length - 1 = n := by omega
    have R := hY.2
    rw [hYn] at R
    have p0 : prm e 0 = pm (e % 32) := by unfold prm; rw [pow_zero, Nat.div_one]
    have pn : prm e (n + 1) = pm (e / 32 ^ l.1.length % 32) := by unfold prm; rw [hl]
    have q : ∀ x : L, pv (e / 32 ^ l.1.length % 32) (pv s x) = pv (e % 32) x :=
      forall4.2 ⟨q0, q1, q2, q3⟩
    refine (R.rn (fun i => prm e i * π i) ?_).congr fun i hi => ?_
    · ext x
      change ((prm e (n + 1) (π (n + 1) x) : L) : ℕ) = (prm e 0 (π 0 x) : L)
      rw [p0, pn, pm_apply p1, pm_apply p2, hsσ, q]
    · rw [hπ i hi]
      have := e2 i (by omega)
      funext x y
      unfold rn at this ⊢
      rw [this]
      rfl

end Cactus
