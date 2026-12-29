import Std

/-! Finite perturbation blocks for exact adaptive prediction.
The sample indexes coefficient choices. Different indices may give the same table.
All information supplied before querying is fixed over this sample. -/

namespace Adaptive

variable {Q A V X Y : Type} {k r M B : Nat}

/-- A hard cap on the number of calls. Each node may stop, even at positive
budget. The continuation can depend arbitrarily on the reply. -/
inductive Plan (Q A V : Type) : Nat → Type where
  | stop {n} (v : V) : Plan Q A V n
  | ask {n} (q : Q) (next : A → Plan Q A V n) : Plan Q A V (n+1)

namespace Plan

def run (a : Q → A) {k : Nat} (p : Plan Q A V k) : List (Q × A) × V := match p with
  | .stop v => ([], v)
  | .ask q next =>
    let t := (next (a q)).run a
    ((q, a q) :: t.1, t.2)

def path (a : Q → A) (p : Plan Q A V k) := ((p.run a).1.map Prod.fst)

theorem budget (p : Plan Q A V k) (a : Q → A) : (p.path a).length ≤ k := by
  induction p with
  | stop => simp [path, run]
  | ask q next ih => simpa [path, run] using Nat.succ_le_succ (ih (a q))

/-- Agreement only along the first run forces the entire second transcript
and the returned value. There is no separate independence assumption. -/
theorem replay (p : Plan Q A V k) {a b : Q → A}
    (h : ∀ q ∈ p.path a, a q = b q) : p.run a = p.run b := by
  induction p with
  | stop => rfl
  | ask q next ih =>
    change ∀ i ∈ q :: (next (a q)).path a, a i = b i at h
    have e := h q (by simp)
    have t := ih (a q) (fun i hi => h i (List.mem_cons_of_mem _ hi))
    simp only [run, ← e, t]

end Plan

/-- Finite sums with multiplicities. -/
def total (xs : List X) (f : X → Nat) : Nat := (xs.map f).sum

@[simp] theorem total_nil (f : X → Nat) : total [] f = 0 := rfl
@[simp] theorem total_cons (x : X) (xs : List X) (f : X → Nat) :
    total (x :: xs) f = f x + total xs f := by simp [total]

theorem mono {xs : List X} {f g : X → Nat} (h : ∀ x ∈ xs, f x ≤ g x) :
    total xs f ≤ total xs g := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.forall_mem_cons] at h
    simp only [total_cons]
    exact Nat.add_le_add h.1 (ih h.2)

theorem add (xs : List X) (f g : X → Nat) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs <;> simp [*, Nat.add_comm, Nat.add_left_comm]

theorem scale (xs : List X) (c : Nat) (f : X → Nat) :
    total xs (fun x => c * f x) = c * total xs f := by
  induction xs <;> simp [*, Nat.mul_add]

@[simp] theorem const (xs : List X) (c : Nat) :
    total xs (fun _ => c) = c * xs.length := by
  induction xs <;> simp [*, Nat.mul_succ, Nat.add_comm]

theorem swap (xs : List X) (ys : List Y) (f : X → Y → Nat) :
    total xs (fun x => total ys (f x)) =
    total ys (fun y => total xs (fun x => f x y)) := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [total_cons, ih, add]

open Classical in
noncomputable def bit (P : Prop) : Nat := if P then 1 else 0

@[simp] theorem yes {P : Prop} (h : P) : bit P = 1 := by simp [bit, h]
@[simp] theorem no {P : Prop} (h : ¬P) : bit P = 0 := by simp [bit, h]

theorem unique {xs : List X} (nd : xs.Nodup) {P : X → Prop}
    (one : ∀ x ∈ xs, P x → ∀ y ∈ xs, P y → x = y) :
    total xs (fun x => bit (P x)) ≤ 1 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx, hd⟩ := List.nodup_cons.mp nd
    simp only [total_cons]
    by_cases h : P x
    · have z : total xs (fun y => bit (P y)) ≤ total xs (fun _ => 0) := by
        apply mono
        intro y hy
        have hn : ¬ P y := fun py => hx ((one x (by simp) h y (by simp [hy]) py) ▸ hy)
        simp [no hn]
      simp at z
      simp [yes h, z]
    · rw [no h, Nat.zero_add]
      exact ih hd (fun y hy py z hz => one y (by simp [hy]) py z (by simp [hz]))

/-- For each possible list of queries, varying a block keeps those answers
fixed. Each fibre has at least n points and separates the target. -/
structure Block (xs : List X) (a : X → Q → A) (qs : List Q)
    (target : X → Y) (n : Nat) where
  fiber : X → List X
  size : ∀ x ∈ xs, n ≤ (fiber x).length
  distinct : ∀ x ∈ xs, (fiber x).Nodup
  inside : ∀ x ∈ xs, ∀ y ∈ fiber x, y ∈ xs
  self : ∀ x ∈ xs, x ∈ fiber x
  same : ∀ x ∈ xs, ∀ y ∈ fiber x, fiber y = fiber x
  quiet : ∀ x ∈ xs, ∀ y ∈ fiber x, ∀ q ∈ qs, a x q = a y q
  separate : ∀ x ∈ xs, ∀ y ∈ fiber x, target x = target y → x = y


/-- Count by charging every win to all points in its fibre. -/
theorem pack {xs : List X} (nd : xs.Nodup) (P active : X → Prop) (f : X → List X)
    (n : Nat)
    (large : ∀ x ∈ xs, P x → n ≤ (f x).length)
    (distinct : ∀ x ∈ xs, P x → (f x).Nodup)
    (inside : ∀ x ∈ xs, P x → ∀ y ∈ f x, y ∈ xs ∧ active y)
    (disjoint : ∀ x ∈ xs, P x → ∀ z ∈ xs, P z → ∀ y ∈ f x, y ∈ f z → x = z) :
    n * total xs (fun x => bit (P x)) ≤ total xs (fun x => bit (active x)) := by
  let charge := fun x y => bit (P x ∧ y ∈ f x)
  rw [← scale]
  calc
    _ ≤ total xs (fun x => total xs (charge x)) := by
      apply mono
      intro x hx
      by_cases h : P x
      · rw [yes h, Nat.mul_one]
        apply Nat.le_trans (large x hx h)
        have count : ∀ ys : List X, ys.Nodup → (∀ y ∈ ys, y ∈ xs) →
            (∀ y ∈ ys, charge x y = 1) → ys.length ≤ total xs (charge x) := by
          intro ys nod sub hit
          classical
          have ss : ys ⊆ xs.filter (fun y => decide (charge x y = 1)) := by
            intro y hy
            simp [sub y hy, hit y hy]
          apply Nat.le_trans (List.Nodup.length_le_of_subset nod ss)
          clear ss sub hx nd large distinct inside disjoint
          generalize xs = ws
          induction ws with
          | nil => simp
          | cons w ws ih =>
            by_cases e : charge x w = 1 <;> simp [e] <;> omega
        exact count _ (distinct x hx h) (fun y hy => (inside x hx h y hy).1) (fun y hy => yes ⟨h, hy⟩)
      · simp [no h]
    _ = _ := swap xs xs charge
    _ ≤ total xs (fun y => bit (active y)) := by
      apply mono
      intro y _
      by_cases ha : active y
      · rw [yes ha]
        exact unique nd (P := fun x => P x ∧ y ∈ f x)
          (fun x hx px z hz pz => disjoint x hx px.1 z hz pz.1 y px.2 pz.2)
      · rw [no ha]
        suffices total xs (fun x => charge x y) ≤ total xs (fun _ => 0) by simpa
        apply mono
        intro x hx
        exact Nat.le_of_eq (no (fun h => ha (inside x hx h.1 y h.2).2))

/-- Only count successes on selected paths, for example those on which a
particular entry lies outside the span. Blocks need only exist there. -/
theorem selected {xs : List X} (nd : xs.Nodup) (a : X → Q → A)
    (p : Plan Q A V k) (guess : V → Y) (target : X → Y)
    (take : List Q → Prop) (n : Nat)
    (blocks : ∀ qs : List Q, qs.length ≤ k → take qs → Nonempty (Block xs a qs target n)) :
    n * total xs (fun x => bit (take (p.path (a x)) ∧
        guess (p.run (a x)).2 = target x)) ≤
      total xs (fun x => bit (take (p.path (a x)))) := by
  classical
  let active := fun x => take (p.path (a x))
  let F := fun (qs : List Q) =>
    if h : qs.length ≤ k ∧ take qs then
      (Classical.choice (blocks qs h.1 h.2)).fiber
    else fun _ => []
  have spec (x : X) (hx : active x) :
      ∃ b : Block xs a (p.path (a x)) target n, F (p.path (a x)) = b.fiber := by
    have hh : (p.path (a x)).length ≤ k ∧ take (p.path (a x)) := ⟨p.budget _, hx⟩
    exact ⟨Classical.choice (blocks _ hh.1 hh.2), dite_eq_left hh⟩
  apply pack nd _ active (fun x => F (p.path (a x)) x)
  · intro x hx wx
    obtain ⟨b, e⟩ := spec x wx.1
    rw [e]
    exact b.size x hx
  · intro x hx wx
    obtain ⟨b, e⟩ := spec x wx.1
    rw [e]
    exact b.distinct x hx
  · intro x hx wx y hy
    obtain ⟨b, e⟩ := spec x wx.1
    rw [e] at hy
    have h := hx
    have t : active x := wx.1
    have run := p.replay (b.quiet x h y hy)
    exact ⟨b.inside x h y hy, by unfold active Plan.path at t ⊢; rwa [← run]⟩
  · intro x hx wx z hz wz y hy gy
    obtain ⟨b, e⟩ := spec x wx.1
    obtain ⟨c, d⟩ := spec z wz.1
    have h := hx
    have g := hz
    rw [e] at hy
    have run := (p.replay (b.quiet x h y hy)).trans
      (p.replay (c.quiet z g y (d ▸ gy))).symm
    have paths : p.path (a z) = p.path (a x) := by unfold Plan.path; rw [run]
    rw [paths, e] at gy
    have same := (b.same x h y hy).symm.trans (b.same z g y gy)
    apply b.separate x h z (by rw [same]; exact b.self z g)
    exact wx.2.symm.trans ((congrArg (fun t => guess t.2) run).trans wz.2)


/-- For M positive the success fraction is at most 1 / M^(r-k).
The decoder can be completely arbitrary, including predictions outside
the sample. For tables take target = a and guess = id. -/
theorem success {xs : List X} (nd : xs.Nodup) (a : X → Q → A)
    (p : Plan Q A V k) (guess : V → Y) (target : X → Y)
    (blocks : ∀ qs : List Q, qs.length ≤ k →
      Nonempty (Block xs a qs target (M^(r-k)))) :
    M^(r-k) * total xs (fun x => bit (guess (p.run (a x)).2 = target x)) ≤
      xs.length := by
  simpa using selected nd a p guess target (fun _ => True) (M^(r-k))
    (fun qs h _ => blocks qs h)

#print axioms Plan.replay
#print axioms Plan.budget
#print axioms selected
#print axioms success

/-- Convert the selected-path bound into a bound for one entry, charging
one unit (after scaling by M) outside the closure and M units inside. -/
theorem entry (xs : List X) (hit known : X → Prop) (pos : 0 < M)
    (miss : M * total xs (fun x => bit (¬ known x ∧ hit x)) ≤
      total xs (fun x => bit (¬ known x))) :
    total xs (fun x => M * bit (hit x)) ≤
      total xs (fun x => 1 + (M-1) * bit (known x)) := by
  calc
    _ ≤ total xs (fun x => M * bit (¬ known x ∧ hit x) + M * bit (known x)) := by
      apply mono
      intro x _
      by_cases h : known x <;> by_cases e : hit x <;> simp [h, e]
    _ ≤ total xs (fun x => bit (¬ known x) + M * bit (known x)) := by
      rw [add, add, scale]
      exact Nat.add_le_add_right miss _
    _ ≤ _ := by
      apply mono
      intro x _
      by_cases h : known x <;> simp [h] <;> omega

/-- Count predictions, including free and queried entries if listed.
Use target x q = some (a x q) for an option-valued predictor. -/
noncomputable def points (rows : List Q) (guess : V → Q → Y)
    (target : X → Q → Y) (x : X) (v : V) :=
  total rows (fun q => bit (guess v q = target x q))

/-- For N listed entries, the expected score on the uniform sample is at
most B + (N-B)/M when B ≤ N. No independence across entries is needed. -/
theorem score {xs : List X} (nd : xs.Nodup) (a : X → Q → A)
    (p : Plan Q A V k) (rows : List Q) (guess : V → Q → Y) (target : X → Q → Y)
    (known : List Q → Q → Prop) (pos : 0 < M)
    (cap : ∀ qs : List Q, qs.length ≤ k → total rows (fun q => bit (known qs q)) ≤ B)
    (blocks : ∀ qs : List Q, qs.length ≤ k → ∀ q ∈ rows, ¬ known qs q →
      Nonempty (Block xs a qs (fun x => target x q) M)) :
    M * total xs (fun x => points rows guess target x (p.run (a x)).2) ≤
      (rows.length + (M-1) * B) * xs.length := by
  let hit := fun x q => guess (p.run (a x)).2 q = target x q
  let seen := fun x q => known (p.path (a x)) q
  calc
    _ = total rows (fun q => total xs (fun x => M * bit (hit x q))) := by
      rw [swap rows xs]
      simp only [scale, points, hit]
    _ ≤ total rows (fun q => total xs (fun x => 1 + (M-1) * bit (seen x q))) := by
      apply mono
      intro q hq
      exact entry xs (fun x => hit x q) (fun x => seen x q) pos
        (selected nd a p (fun v => guess v q) (fun x => target x q)
          (fun qs => ¬ known qs q) M (fun qs h => blocks qs h q hq))
    _ = total xs (fun x => total rows (fun q => 1 + (M-1) * bit (seen x q))) :=
      swap rows xs _
    _ ≤ total xs (fun _ => rows.length + (M-1) * B) := by
      apply mono
      intro x _
      rw [add, const, Nat.one_mul, scale]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (cap _ (p.budget _))) _
    _ = _ := const _ _

#print axioms score

variable {C R : Type}

/-- An unnormalized coin integral on a domain of admissible natural-valued
functions. For infinite coins the domain can be bounded measurable functions.
Only finite sums are used. -/
structure Mean (C R : Type) [Add R] [LE R] where
  ok : (C → Nat) → Prop
  eval : (C → Nat) → R
  constant : ∀ n, ok (fun _ => n)
  plus : ∀ {f g}, ok f → ok g → ok (fun c => f c + g c)
  linear : ∀ {f g}, ok f → ok g → eval (fun c => f c + g c) = eval f + eval g
  mono : ∀ {f g}, ok f → ok g → (∀ c, f c ≤ g c) → eval f ≤ eval g
  strict : ∀ {u v w z : R}, ¬ u ≤ v → ¬ w ≤ z → ¬ u + w ≤ v + z

def coins (cs : List C) : Mean C Nat where
  ok _ := True
  eval := total cs
  constant _ := trivial
  plus _ _ := trivial
  linear _ _ := add cs _ _
  mono _ _ h := mono (fun c _ => h c)
  strict h g := Nat.not_le.mpr (Nat.add_lt_add (Nat.not_le.mp h) (Nat.not_le.mp g))

/-- If every fixing of the coins meets the aggregate bound, one input
meets it in expectation. Use the scaled score to avoid division. -/
theorem average [Add R] [LE R] (μ : Mean C R) {xs : List X} (ne : xs ≠ [])
    (cost : X → C → Nat) (bound : Nat)
    (ok : ∀ x ∈ xs, μ.ok (cost x))
    (each : ∀ c, total xs (fun x => cost x c) ≤ bound * xs.length) :
    ∃ x ∈ xs, μ.eval (cost x) ≤ μ.eval (fun _ => bound) := by
  let sum := fun (ys : List X) c => total ys (fun x => cost x c)
  have closed (ys : List X) (h : ∀ x ∈ ys, μ.ok (cost x)) : μ.ok (sum ys) := by
    induction ys with
    | nil => exact μ.constant 0
    | cons x ys ih =>
      simp only [List.forall_mem_cons] at h
      simpa only [sum, total_cons] using μ.plus h.1 (ih h.2)
  apply Classical.byContradiction
  intro hn
  have bad : ∀ x ∈ xs, ¬ μ.eval (cost x) ≤ μ.eval (fun _ => bound) :=
    fun x hx e => hn ⟨x, hx, e⟩
  have le := μ.mono (closed xs ok) (μ.constant (bound * xs.length)) each
  clear each hn
  suffices ¬ μ.eval (sum xs) ≤ μ.eval (fun _ => bound * xs.length) from this le
  clear le
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    simp only [List.forall_mem_cons] at ok bad
    by_cases h : xs = []
    · subst xs
      simpa [sum] using bad.1
    · have step := μ.strict bad.1 (ih h ok.2 bad.2)
      rw [← μ.linear ok.1 (closed xs ok.2), ← μ.linear (μ.constant bound)
        (μ.constant (bound * xs.length))] at step
      simpa only [sum, total_cons, List.length_cons, Nat.mul_succ,
        Nat.add_comm bound] using step

/-- Finite coin tapes with repetitions represent rational probabilities.
A nonempty tape list is needed only for the probability interpretation. -/
theorem finiteAverage {xs : List X} (ne : xs ≠ []) (cs : List C)
    (cost : X → C → Nat) (factor bound : Nat)
    (each : ∀ c, factor * total xs (fun x => cost x c) ≤ bound * xs.length) :
    ∃ x ∈ xs, factor * total cs (cost x) ≤ bound * cs.length := by
  obtain ⟨x, hx, h⟩ := average (coins cs) ne (fun x c => factor * cost x c)
    bound (fun _ _ => trivial) (fun c => by rw [scale]; exact each c)
  exact ⟨x, hx, by simpa only [coins, scale, const] using h⟩

theorem randomSuccess {xs : List X} (nd : xs.Nodup) (ne : xs ≠ [])
    (a : X → Q → A) (cs : List C) (p : C → Plan Q A V k)
    (guess : V → Y) (target : X → Y)
    (blocks : ∀ qs : List Q, qs.length ≤ k →
      Nonempty (Block xs a qs target (M^(r-k)))) :
    ∃ x ∈ xs, M^(r-k) * total cs (fun c =>
      bit (guess ((p c).run (a x)).2 = target x)) ≤ cs.length := by
  simpa only [Nat.one_mul] using finiteAverage ne cs
    (fun x c => bit (guess ((p c).run (a x)).2 = target x)) (M^(r-k)) 1
    (fun c => by rw [Nat.one_mul]; exact success nd a (p c) guess target blocks)

theorem randomScore {xs : List X} (nd : xs.Nodup) (ne : xs ≠ [])
    (a : X → Q → A) (cs : List C) (p : C → Plan Q A V k)
    (rows : List Q) (guess : V → Q → Y) (target : X → Q → Y)
    (known : List Q → Q → Prop) (pos : 0 < M)
    (cap : ∀ qs : List Q, qs.length ≤ k → total rows (fun q => bit (known qs q)) ≤ B)
    (blocks : ∀ qs : List Q, qs.length ≤ k → ∀ q ∈ rows, ¬ known qs q →
      Nonempty (Block xs a qs (fun x => target x q) M)) :
    ∃ x ∈ xs, M * total cs (fun c =>
      points rows guess target x ((p c).run (a x)).2) ≤
      (rows.length + (M-1) * B) * cs.length :=
  finiteAverage ne cs _ M _ (fun c => score nd a (p c) rows guess target known pos cap blocks)

#print axioms average
#print axioms finiteAverage
#print axioms randomSuccess
#print axioms randomScore

/-- Construct the partition by overwriting a coefficient block with all
levels (possibly tuples). Only the last write matters. Separation is checked
on two settings with the same background, before choosing a strategy. -/
def Block.replace {D : Type} {xs : List X} {a : X → Q → A} {qs : List Q}
    {target : X → Y} {n : Nat} (levels : List D) (put : X → D → X)
    (nd : levels.Nodup) (enough : n ≤ levels.length)
    (closed : ∀ x ∈ xs, ∀ i ∈ levels, put x i ∈ xs)
    (restore : ∀ x ∈ xs, ∃ i ∈ levels, put x i = x)
    (last : ∀ x ∈ xs, ∀ i ∈ levels, ∀ j ∈ levels, put (put x i) j = put x j)
    (quiet : ∀ x ∈ xs, ∀ i ∈ levels, ∀ q ∈ qs, a x q = a (put x i) q)
    (inj : ∀ x ∈ xs, ∀ i ∈ levels, ∀ j ∈ levels,
      target (put x i) = target (put x j) → i = j) :
    Block xs a qs target n where
  fiber x := levels.map (put x)
  size _ _ := by simpa using enough
  distinct x hx := by
    apply List.pairwise_map.mpr
    exact List.Pairwise.imp_of_mem (fun {i j} hi hj ne eq =>
      ne (inj x hx i hi j hj (congrArg target eq))) nd
  inside x hx y hy := by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy
    exact closed x hx i hi
  self x hx := List.mem_map.mpr (restore x hx)
  same x hx y hy := by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy
    exact List.map_congr_left (last x hx i hi)
  quiet x hx y hy := by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy
    exact quiet x hx i hi
  separate x hx y hy e := by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy
    obtain ⟨j, hj, hjx⟩ := restore x hx
    have eq := inj x hx j hj i hi ((congrArg target hjx).trans e)
    rw [← eq, hjx]

#print axioms Block.replace

namespace Checks

abbrev Pair := Bool × Bool
def grid : List Pair := [(false,false), (false,true), (true,false), (true,true)]
theorem nd : grid.Nodup := by decide

def table (x : Pair) : Bool → Bool
  | false => x.1
  | true => x.2

def write (q : Bool) (x : Pair) (b : Bool) :=
  if q then (x.1,b) else (b,x.2)

def cylinder (qs : List Bool) (q : Bool) (h : q ∉ qs)
    (t : Pair → Y) (read : ∀ x y, t x = t y → table x q = table y q) :
    Block grid table qs t 2 := by
  refine Block.replace [false,true] (write q) (by decide) (by decide) ?_ ?_ ?_ ?_ ?_
  · cases q <;> decide
  · intro x _
    exact ⟨table x q, by cases q <;> simp [table] <;> grind, by cases q <;> rfl⟩
  · intro x _ i _ j _
    cases q <;> rfl
  · intro x _ i _ u hu
    have ne : q ≠ u := fun e => h (e ▸ hu)
    cases q <;> cases u <;> first | rfl | contradiction
  · intro x _ i _ j _ e
    have r := read _ _ e
    cases q <;> exact r

theorem pairBlocks (qs : List Bool) (h : qs.length ≤ 1) :
    Nonempty (Block grid table qs id (2^(2-1))) := by
  have missing : ∃ q, q ∉ qs := by
    match qs with
    | [] => exact ⟨false, by simp⟩
    | [b] => exact ⟨!b, by cases b <;> simp⟩
    | _ :: _ :: _ => simp at h
  obtain ⟨q, hn⟩ := missing
  exact ⟨cylinder qs q hn id (fun _ _ e => congrArg (fun x => table x q) e)⟩

/-- All one-call algorithms, including repeated coin tapes. -/
theorem oneCall (cs : List C) (p : C → Plan Bool Bool Pair 1) :
    ∃ x ∈ grid, 2 * total cs (fun c => bit (((p c).run (table x)).2 = x)) ≤ cs.length :=
  randomSuccess (r := 2) (M := 2) nd (by decide) table cs p id id pairBlocks

theorem threeHalves (p : Plan Bool Bool Pair 1) :
    2 * total grid (fun x => points [false,true] table table x (p.run (table x)).2) ≤ 12 := by
  refine score (M := 2) (B := 1) nd table p [false,true] table table
    (fun qs q => q ∈ qs) (by decide) ?_ ?_
  · intro qs h
    match qs with
    | [] => simp
    | [b] => cases b <;> simp
    | _ :: _ :: _ => simp at h
  · intro qs _ q _ h
    exact ⟨cylinder qs q h _ (fun _ _ e => e)⟩

/-- Read the first entry and guess the second by a fair bit. -/
def fair (b : Bool) : Plan Bool Bool Pair 1 := .ask false (fun a => .stop (a,b))

theorem tight (x : Pair) :
    total [false,true] (fun b => bit (((fair b).run (table x)).2 = x)) = 1 ∧
    total [false,true] (fun b =>
      points [false,true] table table x ((fair b).run (table x)).2) = 3 := by
  obtain ⟨a,b⟩ := x
  cases a <;> cases b <;> simp [fair, Plan.run, table, points]

theorem noCalls (p : Plan Bool Bool Pair 0) :
    4 * total grid (fun x => bit ((p.run (table x)).2 = x)) ≤ 4 := by
  apply success (M := 2) (r := 2) nd table p id id
  intro qs h
  simp at h
  subst qs
  exact ⟨Block.replace grid (fun _ i => i) nd (by decide)
    (fun _ _ _ e => e) (fun x hx => ⟨x, hx, rfl⟩)
    (by intros; rfl) (by simp) (by simp)⟩

def branch : Plan Bool Bool Pair 2 :=
  .ask false fun a => if a then .stop (true,true) else .ask true fun b => .stop (false,b)

example : branch.run (table (true,false)) = ([(false,true)], (true,true)) := rfl
example : branch.run (table (false,true)) =
    ([(false,false),(true,true)], (false,true)) := rfl

#print axioms oneCall
#print axioms threeHalves
#print axioms tight
#print axioms noCalls

end Checks

end Adaptive
