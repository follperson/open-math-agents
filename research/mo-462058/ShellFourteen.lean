import OMAStatements.S_mo_462058

/-!
# A one-site and a three-site lattice configuration first distinguishable at length 30

Place the measuring device at (0,0) in the nonnegative quadrant. Compare the
one marked point (6,8) with the three marked points (4,10), (5,9), and (9,5).
Every marked point lies at distance 14. No reflection identifies these sets.

All closed walks of length below 28 miss the marks. At length 28 a walk can
hit a mark only halfway through. A mark (x,14−x) contributes binom(14,x)²
such readings, since each half is a shortest path. The equality
3003² = 1001² + 2002² + 2002² gives 9,018,009 positive readings in each
configuration. At length 30, a reading of two occurs 36,072,036 times for
the singleton and 44,088,044 times for the triple. Two of the three marked
sites are two steps apart, and a closed walk can now visit both.

The proof certifies full multisets from the registered walk recursion. The
tables store the multiplicities of scores zero, one and two. Each local
recurrence check verifies that stepping onto a mark produces no larger
score. Only rows and vertices reachable within the 30-step budget are needed.
A universal induction decodes the tables into the multisets seen by the
device. The unrestricted reconstruction problem allows longer walks.

## Credits

GSofer posed the reconstruction problem. In MathOverflow comments 1198893
and 1199292, domotorp proposed the squared-binomial test for configurations
supported on a single shell. Timothy Chow suggested studying labelings supported
on a known shell. Brean0 formalized the quadrant and its walk
measurements. The project notes by bhcir include finite reconstruction results
for at most three sites through radius 12 and different two-site examples.
Andrew Follmann (GitHub follperson), with OpenAI Codex (gpt-6.2-astra),
found this radius-14 collision between different numbers of marks and
formalized the first measurement that distinguishes them. The proof uses
Mathlib and the registered quarter-plane walk.

Original question and comments:
https://mathoverflow.net/questions/462058#comment1199292_462058
Project statement and prior work: https://lefttosolve.com/p/mo-462058/agent.txt
-/

namespace DiagonalHistogram

open OMA.S_mo_462058

abbrev Vertex := OMA.S_mo_462058.Vertex

/-- Counts of walk sums 0, 1, and 2.  The concrete diagonal checks only need
scores through 2, and the safety hypothesis below excludes overflow on red steps. -/
structure Hist where
  z : ℕ
  o : ℕ
  t : ℕ
  deriving DecidableEq, Repr

def Hist.zero : Hist := ⟨0, 0, 0⟩

def Hist.add (a b : Hist) : Hist := ⟨a.z + b.z, a.o + b.o, a.t + b.t⟩

def Hist.decode (h : Hist) : Multiset ℕ :=
  Multiset.replicate h.z 0 + Multiset.replicate h.o 1 + Multiset.replicate h.t 2

def Hist.shift (red : Bool) (h : Hist) : Hist :=
  if red then ⟨0, h.z, h.o⟩ else h

def sumHist (xs : List Vertex) (r : Vertex → Hist) : Hist :=
  xs.foldl (fun h u => Hist.add h (r u)) Hist.zero

def stepHist (red : Bool) (v : Vertex) (r : Vertex → Hist) : Hist :=
  Hist.shift red (sumHist (neighbors v) r)

theorem Hist.decode_add (a b : Hist) :
    Hist.decode (Hist.add a b) = Hist.decode a + Hist.decode b := by
  simp [Hist.decode, Hist.add, Multiset.replicate_add, add_assoc, add_left_comm]

theorem Hist.decode_shift (red : Bool) (h : Hist) (hsafe : red = true → h.t = 0) :
    Hist.decode (Hist.shift red h) =
      (Hist.decode h).map (fun s => red.toNat + s) := by
  cases red <;> simp [Hist.shift, Hist.decode, hsafe, Multiset.map_add]

theorem decode_foldl (xs : List Vertex) (r : Vertex → Hist) (h : Hist) :
    Hist.decode (xs.foldl (fun a u => Hist.add a (r u)) h) =
      Hist.decode h + (Multiset.ofList xs).bind (fun u => Hist.decode (r u)) := by
  induction xs generalizing h with
  | nil => change Hist.decode h = Hist.decode h + 0; simp
  | cons u xs ih =>
      rw [List.foldl_cons, ih, Hist.decode_add]
      rw [show Multiset.ofList (u :: xs) = u ::ₘ Multiset.ofList xs by rfl,
        Multiset.cons_bind]
      simp [add_assoc]

theorem decode_sumHist (xs : List Vertex) (r : Vertex → Hist) :
    Hist.decode (sumHist xs r) = (Multiset.ofList xs).bind (fun u => Hist.decode (r u)) := by
  rw [sumHist, decode_foldl]
  simp [Hist.zero, Hist.decode]

theorem fold_t_zero (xs : List Vertex) (r : Vertex → Hist) (h : Hist)
    (hh : h.t = 0) (hsafe : ∀ u ∈ xs, (r u).t = 0) :
    (xs.foldl (fun a u => Hist.add a (r u)) h).t = 0 := by
  induction xs generalizing h with
  | nil => simpa
  | cons u xs ih =>
      have hu := hsafe u (by simp)
      have hxs : ∀ w ∈ xs, (r w).t = 0 := by
        intro w hw
        exact hsafe w (by simp [hw])
      apply ih (Hist.add h (r u))
      · simp [Hist.add, hh, hu]
      · exact hxs

theorem sumHist_t_zero (xs : List Vertex) (r : Vertex → Hist)
    (hsafe : ∀ u ∈ xs, (r u).t = 0) : (sumHist xs r).t = 0 := by
  unfold sumHist
  exact fold_t_zero xs r Hist.zero rfl hsafe

theorem decode_stepHist (red : Bool) (v : Vertex) (r : Vertex → Hist)
    (hsafe : red = true → ∀ u ∈ neighbors v, (r u).t = 0) :
    Hist.decode (stepHist red v r) =
      (((Multiset.ofList (neighbors v)).bind (fun u => Hist.decode (r u))).map
        (fun s => red.toNat + s)) := by
  rw [stepHist, Hist.decode_shift]
  · rw [decode_sumHist]
  · intro hr
    exact sumHist_t_zero (neighbors v) r (hsafe hr)

end DiagonalHistogram

open OMA.S_mo_462058
open DiagonalHistogram (Hist stepHist)

namespace ShellCollision

def oneSite (v : Vertex) : Bool := v == (6,8)
def threeSites (v : Vertex) : Bool := v == (4,10) || v == (5,9) || v == (9,5)

/-- A row stores score counts in unsigned 56-bit slots. The recurrence certificate
checks every extracted count, including every unreachable cell. -/
structure PackedRow where
  zeroScores : ℕ
  oneScores : ℕ
  twoScores : ℕ

def atVertex (tab : ℕ → PackedRow) (n : ℕ) (v : Vertex) : Hist :=
  let s := v.1 + v.2
  let offset := 56*(s*(s+1)/2+v.1)
  let get := fun a : ℕ => (a >>> offset) % (2^56)
  let row := tab n
  ⟨get row.zeroScores, get row.oneScores, get row.twoScores⟩

def initial (f : Vertex → Bool) (v : Vertex) : Hist :=
  if v == (0,0) then
    if f v then ⟨0,1,0⟩ else ⟨1,0,0⟩
  else ⟨0,0,0⟩

def allVertices (radius : ℕ) (p : Vertex → Bool) : Bool :=
  (List.range (radius+1)).all fun x =>
    (List.range (radius+1-x)).all fun y => p (x,y)

theorem allVertices_sound {radius : ℕ} {p : Vertex → Bool}
    (h : allVertices radius p = true) {v : Vertex}
    (hv : v.1 + v.2 ≤ radius) : p v = true := by
  rcases v with ⟨x,y⟩
  simp only [allVertices, List.all_eq_true, List.mem_range] at h
  exact h x (by omega) y (by omega)

def checkCell (f : Vertex → Bool) (tab : ℕ → PackedRow) (n : ℕ) (v : Vertex) : Bool :=
  let prev := atVertex tab n
  let got := atVertex tab (n+1) v
  let want := stepHist (f v) v prev
  (got.z == want.z && got.o == want.o && got.t == want.t) &&
    (!(f v) || (neighbors v).all fun u => (prev u).t == 0)

def checkRow (f : Vertex → Bool) (tab : ℕ → PackedRow) (n : ℕ) : Bool :=
  allVertices (29-n) (checkCell f tab n)

def checkInitial (f : Vertex → Bool) (tab : ℕ → PackedRow) : Bool :=
  allVertices 30 fun v =>
    let h := atVertex tab 0 v
    let i := initial f v
    h.z == i.z && h.o == i.o && h.t == i.t

def vertices (r : ℕ) : List Vertex :=
  (List.range (r+1)).flatMap fun x =>
    (List.range (r+1-x)).map fun y => (x,y)

def writeSlot (a : ℕ) (v : Vertex) (n : ℕ) : ℕ :=
  a + (n <<< (56 * ((v.1+v.2) * (v.1+v.2+1) / 2 + v.1)))

def pack (r : ℕ) (h : Vertex → Hist) : PackedRow :=
  ⟨(vertices r).foldl (fun a v => writeSlot a v (h v).z) 0,
   (vertices r).foldl (fun a v => writeSlot a v (h v).o) 0,
   (vertices r).foldl (fun a v => writeSlot a v (h v).t) 0⟩

def generated (f : Vertex → Bool) : ℕ → PackedRow
  | 0 => pack 0 (initial f)
  | n+1 => if n < 30 then
      let prev := generated f n
      pack (min (n+1) (29-n)) (fun v => stepHist (f v) v (atVertex (fun _ => prev) n))
    else ⟨0,0,0⟩
theorem initA : checkInitial oneSite (generated oneSite) = true := by decide +kernel
theorem initB : checkInitial threeSites (generated threeSites) = true := by decide +kernel

theorem stepsA (n : ℕ) (hn : n < 30) : checkRow oneSite (generated oneSite) n = true := by
  have h : (List.range 30).all (fun i => checkRow oneSite (generated oneSite) i) = true := by decide +kernel
  exact List.all_eq_true.mp h n (List.mem_range.mpr hn)

theorem stepsB (n : ℕ) (hn : n < 30) : checkRow threeSites (generated threeSites) n = true := by
  have h : (List.range 30).all (fun i => checkRow threeSites (generated threeSites) i) = true := by decide +kernel
  exact List.all_eq_true.mp h n (List.mem_range.mpr hn)

end ShellCollision

open OMA.S_mo_462058
open DiagonalHistogram (Hist stepHist decode_stepHist)

namespace ShellCollision

theorem neighbor_depth {u v : Vertex} (hu : u ∈ neighbors v) :
    u.1 + u.2 ≤ v.1 + v.2 + 1 := by
  rcases v with ⟨x,y⟩
  rcases u with ⟨a,b⟩
  cases x <;> cases y <;> simp [neighbors] at hu ⊢ <;> omega

theorem initial_sound (f : Vertex → Bool) (v : Vertex) :
    (initial f v).decode = walkSums f 0 v := by
  by_cases h : v = (0,0)
  · subst v
    cases hr : f (0,0) <;> simp [initial, Hist.decode, walkSums, hr]
  · simp [initial, Hist.decode, walkSums, h]

theorem checked_init {f : Vertex → Bool} {tab : ℕ → PackedRow} (h : checkInitial f tab = true)
    {v : Vertex} (hv : v.1+v.2 ≤ 30) : atVertex tab 0 v = initial f v := by
  have e := allVertices_sound h hv
  change ((_ && _ && _) = true) at e
  simp only [Bool.and_eq_true, beq_iff_eq] at e
  obtain ⟨⟨ez,eo⟩,et⟩ := e
  cases h1 : atVertex tab 0 v
  cases h2 : initial f v
  simp_all

theorem checked_cell {f : Vertex → Bool} {tab : ℕ → PackedRow} {n : ℕ}
    (h : checkRow f tab n = true) {v : Vertex} (hv : v.1+v.2 ≤ 29-n) :
    atVertex tab (n+1) v = stepHist (f v) v (atVertex tab n) ∧
    (f v = true → ∀ u ∈ neighbors v, (atVertex tab n u).t = 0) := by
  have e := allVertices_sound h hv
  simp only [checkCell, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true,
    Bool.not_eq_true', List.all_eq_true] at e
  obtain ⟨⟨⟨ez,eo⟩,et⟩,hs⟩ := e
  constructor
  · cases h1 : atVertex tab (n+1) v
    cases h2 : stepHist (f v) v (atVertex tab n)
    simp_all
  · intro hr
    simpa [hr] using hs

theorem rows_sound (f : Vertex → Bool) (tab : ℕ → PackedRow)
    (h0 : checkInitial f tab = true) (hs : ∀ n < 30, checkRow f tab n = true)
    {n : ℕ} (hn : n ≤ 30) {v : Vertex} (hv : v.1 + v.2 ≤ 30-n) :
    walkSums f n v = (atVertex tab n v).decode := by
  induction n generalizing v with
  | zero =>
    rw [checked_init h0 (by simpa using hv), initial_sound]
  | succ n ih =>
    have ⟨eq,safe⟩ := checked_cell (hs n (by omega)) (v := v) (by omega)
    rw [eq, decode_stepHist _ _ _ safe, walkSums]
    congr 1
    exact Multiset.bind_congr (fun u hu =>
      ih (by omega) (by have hd := neighbor_depth (v := v) (u := u) (by simpa using hu); omega))

end ShellCollision

open OMA.S_mo_462058
open DiagonalHistogram (Hist)

namespace ShellCollision

theorem different_configurations :
    oneSite ≠ threeSites ∧ ¬ (∀ v : Vertex, oneSite v = threeSites (v.2,v.1)) := by
  constructor
  · intro hf
    have h := congrFun hf (6,8)
    change true = false at h
    contradiction
  · intro hf
    have h := hf (6,8)
    change true = false at h
    contradiction

theorem same_through_twenty_nine (n : ℕ) (hn : n ≤ 29) :
    walkSums oneSite n (0,0) = walkSums threeSites n (0,0) := by
  rw [rows_sound oneSite (generated oneSite) initA stepsA (by omega) (by simp),
      rows_sound threeSites (generated threeSites) initB stepsB (by omega) (by simp)]
  congr 1
  have h : (List.range 30).all (fun i => decide
      (atVertex (generated oneSite) i (0,0) = atVertex (generated threeSites) i (0,0))) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h n (List.mem_range.mpr (by omega)))

theorem two_histograms_at_thirty :
    walkSums oneSite 30 (0,0) = (⟨342786192338214,901800900,36072036⟩ : Hist).decode ∧
    walkSums threeSites 30 (0,0) = (⟨342786154600514,931522592,44088044⟩ : Hist).decode := by
  constructor
  · rw [rows_sound oneSite (generated oneSite) initA stepsA (by decide) (by simp)]
    exact congrArg Hist.decode (by decide +kernel)
  · rw [rows_sound threeSites (generated threeSites) initB stepsB (by decide) (by simp)]
    exact congrArg Hist.decode (by decide +kernel)

theorem count_two (h : Hist) : (h.decode).count 2 = h.t := by
  simp [Hist.decode, Multiset.count_replicate]

/-- Length 30 is the first measurement distinguishing the two configurations. -/
theorem first_distinguishing_length (n : ℕ) (hn : n ≤ 30) :
    walkSums oneSite n (0,0) ≠ walkSums threeSites n (0,0) ↔ n = 30 := by
  constructor
  · intro h
    by_contra he
    exact h (same_through_twenty_nine n (by omega))
  · rintro rfl h
    rw [two_histograms_at_thirty.1, two_histograms_at_thirty.2] at h
    have hc := congrArg (fun s : Multiset ℕ => s.count 2) h
    simp only [count_two] at hc
    norm_num at hc

end ShellCollision
