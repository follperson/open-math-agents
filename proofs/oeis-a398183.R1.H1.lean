import OMAReductions.R_oeis_a398183_R1

/-!
# Two Goldbach partitions and their distance from the center

Soroosh Hemmati introduced OEIS A398183. The entry reports numerical counts
through 2n = 10⁷. @sturdy4days formalized the statement and @gblacher2 split
off the finite range. @LordMike wrote the prime sieve used in PR #120807.
@follperson and OpenAI Codex developed the two-witness sieve, proved the
simultaneous radius bound 1800 through n = 1,000,000, and certified both
its optimality and the sharp lower endpoint for balanced pairs.
-/

namespace R2W

/-! The prime sieve on one big `Nat` is the project kernel toolkit (`KT_Tools`, @LordMike). -/

def allBelow (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n + 1 => p n && allBelow p n

theorem allBelow_spec (p : ℕ → Bool) (n : ℕ) :
    allBelow p n = true ↔ ∀ x < n, p x = true := by
  induction n with
  | zero => simp [allBelow]
  | succ n ih =>
    simp only [allBelow, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ x hx
      rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | h
      · exact h2 x h
      · exact h ▸ h1
    · intro h
      exact ⟨h n (Nat.lt_succ_self n), fun x hx => h x (Nat.lt_succ_of_lt hx)⟩

/-- Bits at the multiples of `p` below `p * 2 ^ j`. -/
def dbl (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | j + 1 => dbl p j ||| (dbl p j <<< (p * 2 ^ j))

theorem dbl_testBit (p : ℕ) (hp : 0 < p) (j i : ℕ) :
    (dbl p j).testBit i = decide (p ∣ i ∧ i < p * 2 ^ j) := by
  induction j generalizing i with
  | zero =>
    show (2 ^ 0).testBit i = _
    rw [Nat.testBit_two_pow, decide_eq_decide]
    constructor
    · rintro rfl
      exact ⟨dvd_zero p, by simpa using hp⟩
    · rintro ⟨⟨k, rfl⟩, h⟩
      have : k = 0 := by
        by_contra hk
        have : p * 1 ≤ p * k := Nat.mul_le_mul_left p (Nat.pos_of_ne_zero hk)
        simp at h
        omega
      simp [this]
  | succ j ih =>
    rw [dbl, Nat.testBit_or, Nat.testBit_shiftLeft, ih, ih, Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, ge_iff_le]
    have h2 : p * 2 ^ (j + 1) = 2 * (p * 2 ^ j) := by rw [pow_succ]; ring
    have hd : p ∣ p * 2 ^ j := ⟨2 ^ j, rfl⟩
    rw [h2]
    generalize p * 2 ^ j = s at hd ⊢
    constructor
    · rintro (⟨h1, h3⟩ | ⟨h1, h3, h4⟩)
      · exact ⟨h1, by omega⟩
      · refine ⟨?_, by omega⟩
        have : p ∣ (i - s) + s := dvd_add h3 hd
        rwa [Nat.sub_add_cancel h1] at this
    · rintro ⟨h1, h3⟩
      by_cases h : i < s
      · left; exact ⟨h1, h⟩
      · right; exact ⟨by omega, Nat.dvd_sub h1 hd, by omega⟩

def pj (N p : ℕ) : ℕ := Nat.log2 (N / p) + 1

def pm (N p : ℕ) : ℕ := dbl p (pj N p) <<< (2 * p)

theorem pm_testBit (N p : ℕ) (hp : 0 < p) (i : ℕ) :
    (pm N p).testBit i = decide (2 * p ≤ i ∧ p ∣ i ∧ i < 2 * p + p * 2 ^ pj N p) := by
  rw [pm, Nat.testBit_shiftLeft, dbl_testBit p hp, Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le]
  have hd : p ∣ 2 * p := ⟨2, by ring⟩
  generalize p * 2 ^ pj N p = T
  generalize 2 * p = u at hd ⊢
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, ?_, by omega⟩
    have : p ∣ (i - u) + u := dvd_add h2 hd
    rwa [Nat.sub_add_cancel h1] at this
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, Nat.dvd_sub h2 hd, by omega⟩

/-- The composite mask. -/
def cm (N : ℕ) : List ℕ → ℕ
  | [] => 0
  | p :: L => pm N p ||| cm N L

theorem cm_testBit (N : ℕ) (L : List ℕ) (hL : ∀ p ∈ L, 0 < p) (i : ℕ) :
    (cm N L).testBit i = true ↔
      ∃ p ∈ L, 2 * p ≤ i ∧ p ∣ i ∧ i < 2 * p + p * 2 ^ pj N p := by
  induction L with
  | nil => simp [cm]
  | cons p L ih =>
    rw [cm, Nat.testBit_or, Bool.or_eq_true, pm_testBit N p (hL p (by simp)),
      ih (fun q hq => hL q (by simp [hq]))]
    simp

/-- Evaluate `m` once in the kernel and hand `f` the resulting literal. -/
def withVal {α : Type} (m : ℕ) (f : ℕ → α) : α :=
  match m + 1 with
  | 0 => f m
  | k + 1 => f k

theorem withVal_eq {α : Type} (m : ℕ) (f : ℕ → α) : withVal m f = f m := rfl

def sieveOK (N B : ℕ) (L : List ℕ) : Bool :=
  decide (N ≤ (B + 1) ^ 2) &&
  L.all (fun p => decide (2 ≤ p) && decide (N ≤ p * 2 ^ pj N p)) &&
  withVal (cm N L) fun m => allBelow (fun d => decide (d < 2) || m.testBit d || L.contains d) (B + 1)

theorem sieve_spec (N B : ℕ) (L : List ℕ) (h : sieveOK N B L = true) (i : ℕ) (h2 : 2 ≤ i)
    (hi : i < N) : (cm N L).testBit i = false ↔ i.Prime := by
  simp only [sieveOK, withVal_eq, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, allBelow_spec,
    Bool.or_eq_true, List.contains_iff_mem] at h
  obtain ⟨⟨hB, hL⟩, hA⟩ := h
  have hpos : ∀ p ∈ L, 0 < p := fun p hp => by have := (hL p hp).1; omega
  have sound : ∀ k, (cm N L).testBit k = true → ¬ k.Prime := by
    intro k hk hpr
    obtain ⟨p, hp, h1, h3, -⟩ := (cm_testBit N L hpos k).1 hk
    have := (hL p hp).1
    rcases (Nat.dvd_prime hpr).1 h3 with h | h <;> omega
  constructor
  · intro hf
    by_contra hnp
    have hq := Nat.minFac_prime (show i ≠ 1 by omega)
    have hqd := Nat.minFac_dvd i
    have hsq := Nat.minFac_sq_le_self (show 0 < i by omega) hnp
    generalize i.minFac = q at hq hqd hsq
    have hqB : q < B + 1 := by
      by_contra hc
      have : (B + 1) ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    have hqL : q ∈ L := by
      rcases hA q hqB with (h | h) | h
      · have := hq.two_le; omega
      · exact absurd hq (sound q h)
      · exact h
    have hne : q ≠ i := fun e => hnp (e ▸ hq)
    obtain ⟨m, hm⟩ := hqd
    have hm2 : 2 * q ≤ i := by
      rcases m with _ | _ | m
      · simp at hm; omega
      · simp at hm; omega
      · rw [hm]; nlinarith [hq.two_le]
    have hN := (hL q hqL).2
    have : (cm N L).testBit i = true :=
      (cm_testBit N L hpos i).2 ⟨q, hqL, hm2, ⟨m, hm⟩, by omega⟩
    rw [hf] at this
    cases this
  · intro hpr
    by_contra hc
    exact sound i (by simpa using hc) hpr


end R2W


/-! A bit-parallel Goldbach cover: one shifted prime mask replaces every individual witness.
Prime-sieve foundation: @LordMike, PR #120807. Coverage method: OpenAI Codex/@follperson. -/
namespace GoldbachCoverage

def primeMask (N : ℕ) (L : List ℕ) : ℕ := ((2^N-1) ^^^ R2W.cm N L) % 2^N

theorem primeMask_spec (N B : ℕ) (L : List ℕ) (h : R2W.sieveOK N B L = true)
    (i : ℕ) (h2 : 2 ≤ i) (hi : i < N) :
    (primeMask N L).testBit i = true ↔ i.Prime := by
  simpa [primeMask, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow, hi] using
    R2W.sieve_spec N B L h i h2 hi

end GoldbachCoverage

namespace BalancedGoldbach
open GoldbachCoverage
/-- Sieve factors through the square root of 1,001,800. -/
def sievePrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997]

theorem sieve_ok : R2W.sieveOK 1001801 1001 sievePrimes = true := by decide +kernel

theorem certified_prime (i : ℕ) (h : (primeMask 1001801 sievePrimes).testBit i = true)
    (h₂ : 2 ≤ i) (hN : i < 1001801) : i.Prime :=
  (primeMask_spec _ _ _ sieve_ok i h₂ hN).1 h

end BalancedGoldbach

/-! Binary-tree bitmap certificates for two distinct balanced Goldbach offsets.
Only soundness is needed: extra omitted bits cannot create a false witness. -/
namespace BalancedGoldbach

/-- Retain centers n above3d with both n-d and n+d set in G. -/
def leaf (G D d : ℕ) : ℕ :=
  if d ≤ D then
    let m := (G <<< d) &&& (G >>> d)
    (m >>> (3*d+1)) <<< (3*d+1)
  else 0

/-- One-witness and two-distinct-witness masks on a binary offset interval. -/
def tree (G D start : ℕ) : ℕ → ℕ × ℕ
  | 0 => (leaf G D start,0)
  | fuel+1 =>
    let L := tree G D start fuel
    let R := tree G D (start+2^fuel) fuel
    (L.1 ||| R.1, L.2 ||| R.2 ||| (L.1 &&& R.1))

private lemma clear_low_spec (m c n : ℕ) :
    (((m >>> c) <<< c).testBit n=true) ↔ c ≤ n ∧ m.testBit n=true := by
  rw [Nat.testBit_shiftLeft,Nat.testBit_shiftRight]
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨hc,h⟩
    exact ⟨hc,by simpa only [Nat.add_sub_of_le hc] using h⟩
  · rintro ⟨hc,h⟩
    exact ⟨hc,by simpa only [Nat.add_sub_of_le hc] using h⟩

theorem leaf_spec (G D d n : ℕ) : (leaf G D d).testBit n=true ↔
    d ≤ D ∧ 3*d<n ∧ G.testBit (n-d)=true ∧ G.testBit (n+d)=true := by
  unfold leaf
  by_cases hd : d ≤ D
  · rw [if_pos hd,clear_low_spec]
    simp only [Nat.testBit_and,Nat.testBit_shiftLeft,Nat.testBit_shiftRight,
      Bool.and_eq_true,decide_eq_true_eq]
    constructor
    · rintro ⟨hcut,⟨hdn,hminus⟩,hplus⟩
      exact ⟨hd,by omega,hminus,by simpa only [Nat.add_comm] using hplus⟩
    · rintro ⟨_,hcut,hminus,hplus⟩
      exact ⟨by omega,⟨by omega,hminus⟩,by simpa only [Nat.add_comm] using hplus⟩
  · simp [hd]

/-- A one-mask bit supplies an offset in the exact binary interval. -/
theorem tree_one_sound (G D start fuel n : ℕ)
    (h : (tree G D start fuel).1.testBit n=true) :
    ∃ d : ℕ, start ≤ d ∧ d<start+2^fuel ∧ d ≤ D ∧ 3*d<n ∧
      G.testBit (n-d)=true ∧ G.testBit (n+d)=true := by
  induction fuel generalizing start with
  | zero =>
    have hh := (leaf_spec G D start n).mp h
    exact ⟨start,le_rfl,by simp,hh⟩
  | succ fuel ih =>
    simp only [tree,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨d,hs,hu,hd,hgood⟩ := ih start h
      refine ⟨d,hs,?_,hd,hgood⟩
      rw [pow_succ]
      omega
    · obtain ⟨d,hs,hu,hd,hgood⟩ := ih (start+2^fuel) h
      refine ⟨d,by omega,?_,hd,hgood⟩
      rw [pow_succ]
      omega

/-- A double-mask bit supplies two sorted offsets in the binary interval. -/
theorem tree_double_sound (G D start fuel n : ℕ)
    (h : (tree G D start fuel).2.testBit n=true) :
    ∃ d e : ℕ, start ≤ d ∧ d<e ∧ e<start+2^fuel ∧ d ≤ D ∧ e ≤ D ∧
      (3*d<n ∧ G.testBit (n-d)=true ∧ G.testBit (n+d)=true) ∧
      (3*e<n ∧ G.testBit (n-e)=true ∧ G.testBit (n+e)=true) := by
  induction fuel generalizing start with
  | zero => simp [tree] at h
  | succ fuel ih =>
    simp only [tree,Nat.testBit_or,Nat.testBit_and,
      Bool.or_eq_true,Bool.and_eq_true] at h
    rcases h with (h | h) | ⟨hL,hR⟩
    · obtain ⟨d,e,hs,hde,hu,hd,he,hgd,hge⟩ := ih start h
      refine ⟨d,e,hs,hde,?_,hd,he,hgd,hge⟩
      rw [pow_succ]
      omega
    · obtain ⟨d,e,hs,hde,hu,hd,he,hgd,hge⟩ := ih (start+2^fuel) h
      refine ⟨d,e,by omega,hde,?_,hd,he,hgd,hge⟩
      rw [pow_succ]
      omega
    · obtain ⟨d,hdlo,hdhi,hd,hgd⟩ := tree_one_sound G D start fuel n hL
      obtain ⟨e,helo,hehi,he,hge⟩ := tree_one_sound G D (start+2^fuel) fuel n hR
      refine ⟨d,e,hdlo,by omega,?_,hd,he,hgd,hge⟩
      rw [pow_succ]
      omega

/-- Convenient start-one form for the numerical certificate. -/
theorem double_two (G D fuel n : ℕ)
    (h : (tree G D 1 fuel).2.testBit n=true) :
    ∃ d e : ℕ, 1 ≤ d ∧ d<e ∧ e ≤ D ∧
      (3*d<n ∧ G.testBit (n-d)=true ∧ G.testBit (n+d)=true) ∧
      (3*e<n ∧ G.testBit (n-e)=true ∧ G.testBit (n+e)=true) := by
  obtain ⟨d,e,hd,hde,_,_,he,hgd,hge⟩ := tree_double_sound G D 1 fuel n h
  exact ⟨d,e,hd,hde,he,hgd,hge⟩


end BalancedGoldbach

/-! Certificate that every positive offset below 1800 except 804 fails at the sharp endpoint. -/
namespace BalancedGoldbach
open GoldbachCoverage

private theorem checked_at_center : R2W.withVal (primeMask 1001801 sievePrimes) (fun G =>
    (List.range 1800).all fun d => decide (d = 0 ∨ d = 804) ||
      !(G.testBit (841123-d) && G.testBit (841123+d))) = true := by decide +kernel

/-- At this center only offset 804 works below 1800. -/
theorem unique_below_1800 {d : ℕ} (hd : 0 < d) (hu : d < 1800)
    (hp : (841123-d).Prime) (hq : (841123+d).Prime) : d = 804 := by
  have hh := checked_at_center
  rw [R2W.withVal_eq] at hh
  have hr := List.all_eq_true.mp hh d (List.mem_range.mpr hu)
  have hleft := (primeMask_spec _ _ _ sieve_ok (841123-d) (by omega) (by omega)).2 hp
  have hright := (primeMask_spec _ _ _ sieve_ok (841123+d) (by omega) (by omega)).2 hq
  simpa [hleft,hright,Nat.ne_of_gt hd] using hr

theorem optimality_witness :
    ¬ ∃ d e : ℕ, 0 < d ∧ d < e ∧ e < 1800 ∧
      (841123-d).Prime ∧ (841123+d).Prime ∧ (841123-e).Prime ∧ (841123+e).Prime := by
  rintro ⟨d,e,hd,hde,he,hdp,hdq,hep,heq⟩
  have := unique_below_1800 hd (hde.trans he) hdp hdq
  have := unique_below_1800 (hd.trans hde) he hep heq
  omega

end BalancedGoldbach

/-! Exact bit coverage for every center in the interval. -/
namespace BalancedGoldbach
open GoldbachCoverage

private theorem block_check : R2W.withVal (primeMask 1001801 sievePrimes) (fun G =>
    decide ((((tree G 1800 1 11).2 >>> 230) % 2^999771) = 2^999771-1)) = true := by
  decide +kernel

theorem two_bit {n : ℕ} (hl : 230 ≤ n) (hu : n ≤ 1000000) :
    ((tree (primeMask 1001801 sievePrimes) 1800 1 11).2).testBit n = true := by
  have hc := block_check
  rw [R2W.withVal_eq] at hc
  have he := congrArg (fun t : ℕ => t.testBit (n-230)) (of_decide_eq_true hc)
  have hi : n-230 < 999771 := by omega
  simpa only [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one,
    decide_eq_true hi, Bool.true_and,Nat.add_sub_of_le hl] using he

/-- Every center in this interval has two close, distinct symmetric prime pairs. -/
theorem two_balanced_prime_pairs {n : ℕ} (hl : 230 ≤ n) (hu : n ≤ 1000000) :
    ∃ d e : ℕ, 0 < d ∧ d < e ∧ e ≤ 1800 ∧ 3*e<n ∧
      (n-d).Prime ∧ (n+d).Prime ∧ (n-e).Prime ∧ (n+e).Prime := by
  obtain ⟨d,e,hd,hde,he,⟨hdb,hdm,hdp⟩,⟨heb,hem,hep⟩⟩ :=
    double_two _ _ _ _ (two_bit hl hu)
  refine ⟨d,e,hd,hde,he,heb,?_,?_,?_,?_⟩
  · exact certified_prime _ hdm (by omega) (by omega)
  · exact certified_prime _ hdp (by omega) (by omega)
  · exact certified_prime _ hem (by omega) (by omega)
  · exact certified_prime _ hep (by omega) (by omega)

end BalancedGoldbach

namespace BalancedGoldbach
open GoldbachCoverage

/-- Store primes p < 460 in positions 700 + p. This permits offsets zero
and all positive offsets up to the center in the small, unrestricted check. -/
private def translated : ℕ := (((primeMask 1001801 sievePrimes % 2^460) >>> 2) <<< 702)

private theorem translated_bit (G i : ℕ)
    (h : ((((G % 2^460) >>> 2) <<< 702).testBit i) = true) :
    ∃ p : ℕ, i = 700+p ∧ 2 ≤ p ∧ p < 460 ∧ G.testBit p = true := by
  simp only [Nat.testBit_shiftLeft,Nat.testBit_shiftRight,Nat.testBit_mod_two_pow,
    Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨hi,hp,hbit⟩ := h
  exact ⟨2+(i-702),by omega,by omega,hp,hbit⟩

private theorem translated_prime (i : ℕ) (h : translated.testBit i = true) :
    ∃ p : ℕ, i = 700+p ∧ p.Prime := by
  obtain ⟨p,hi,hl,hu,hp⟩ := translated_bit (primeMask 1001801 sievePrimes) i h
  exact ⟨p,hi,certified_prime p hp hl (by omega)⟩

private theorem small_check : R2W.withVal translated (fun G =>
    decide ((((tree G 229 0 8).2 >>> 707) % 2^223) = 2^223-1)) = true := by
  decide +kernel

theorem small_offsets (n : ℕ) (hl : 7 ≤ n) (hu : n ≤ 229) :
    ∃ d e : ℕ, d < e ∧ e ≤ n ∧ (n-d).Prime ∧ (n+d).Prime ∧
      (n-e).Prime ∧ (n+e).Prime := by
  have hc := small_check
  rw [R2W.withVal_eq] at hc
  have he := congrArg (fun t : ℕ => t.testBit (n-7)) (of_decide_eq_true hc)
  have hi : n-7 < 223 := by omega
  have hbit : (tree translated 229 0 8).2.testBit (700+n) = true := by
    have hh : 707 + (n-7) = 700+n := by omega
    simpa only [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one,
      decide_eq_true hi,Bool.true_and,hh] using he
  obtain ⟨d,e,_,hde,_,hd,he',⟨_,hdm,hdp⟩,⟨_,hem,hep⟩⟩ :=
    tree_double_sound _ _ _ _ _ hbit
  obtain ⟨p,hp,hpp⟩ := translated_prime _ hdm
  obtain ⟨q,hq,hqq⟩ := translated_prime _ hdp
  obtain ⟨r,hr,hrr⟩ := translated_prime _ hem
  obtain ⟨s,hs,hss⟩ := translated_prime _ hep
  refine ⟨d,e,hde,by omega,?_,?_,?_,?_⟩
  · rwa [show n-d=p by omega]
  · rwa [show n+d=q by omega]
  · rwa [show n-e=r by omega]
  · rwa [show n+e=s by omega]

end BalancedGoldbach

namespace GoldbachSecond
/-- The only strictly positive prime-pair offset in the central third at 229. -/
theorem close_229_iff (d : ℕ) :
    (0<d ∧ 3*d<229 ∧ (229-d).Prime ∧ (229+d).Prime) ↔ d=48 := by
  constructor
  · rintro ⟨hpos,hbound,hminus,hplus⟩
    have hu : d≤76 := by omega
    interval_cases d <;> norm_num at *
  · rintro rfl
    norm_num

theorem unique_close_229 :
    ∃! d : ℕ, 0<d ∧ 3*d<229 ∧ (229-d).Prime ∧ (229+d).Prime := by
  refine ⟨48,(close_229_iff 48).mpr rfl,?_⟩
  intro d hd
  exact (close_229_iff d).mp hd
end GoldbachSecond


open OMA.S_oeis_a398183

namespace GoldbachSecond
private theorem small_partner (n p : ℕ) (hn : n=3 ∨ n=4 ∨ n=6)
    (hp : hasGoldbachPartner n p) : p=if n=6 then 5 else 3 := by
  rcases hp with ⟨hpn,hprime,hother⟩
  rcases hn with rfl|rfl|rfl <;>
    interval_cases p <;> norm_num at *



private theorem from_offsets (n d e : ℕ) (hde : d < e) (he : e ≤ n)
    (hp : (n-d).Prime) (hq : (n+d).Prime) (hr : (n-e).Prime) (hs : (n+e).Prime) :
    ∃ p q : ℕ, p<q ∧ hasGoldbachPartner n p ∧ hasGoldbachPartner n q := by
  refine ⟨n-e,n-d,by omega,⟨by omega,hr,?_⟩,⟨by omega,hp,?_⟩⟩
  · rwa [show 2*n-(n-e)=n+e by omega]
  · rwa [show 2*n-(n-d)=n+d by omega]

/-- The three exceptional centers are the only ones through one million. -/
theorem through_million (n : ℕ) (hl : 3 ≤ n) (hu : n ≤ 1000000) :
    (¬ ∃ p q : ℕ, p < q ∧ hasGoldbachPartner n p ∧ hasGoldbachPartner n q) ↔
      n=3 ∨ n=4 ∨ n=6 := by
  constructor
  · intro h
    by_contra hx
    apply h
    by_cases hsmall : n < 7
    · have hn : n=5 := by omega
      subst n
      exact ⟨3,5,by norm_num [hasGoldbachPartner]⟩
    by_cases hmiddle : n ≤ 229
    · obtain ⟨d,e,hde,he,hp,hq,hr,hs⟩ := BalancedGoldbach.small_offsets n (by omega) hmiddle
      exact from_offsets n d e hde he hp hq hr hs
    · obtain ⟨d,e,_,hde,_,heb,hp,hq,hr,hs⟩ :=
        BalancedGoldbach.two_balanced_prime_pairs (by omega : 230≤n) hu
      exact from_offsets n d e hde (by omega) hp hq hr hs
  · rintro hx ⟨p,q,hpq,hp,hq⟩
    have := small_partner n p hx hp
    have := small_partner n q hx hq
    omega
end GoldbachSecond

theorem OMA.solution : OMA.R_oeis_a398183_R1.H1 := by
  intro n hn hl
  exact GoldbachSecond.through_million n hl (by omega)
