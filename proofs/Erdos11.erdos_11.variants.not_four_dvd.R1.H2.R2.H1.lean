import OMAReductions.R_Erdos11_erdos_11_variants_not_four_dvd_R1_H2_R2
import Mathlib

/-!
# Finite squarefree-plus-power-of-two certificates for Erdős 11

Proves the registered finite child for n ≡ 2 (mod 4), n < 2*10^7.
Credit: @LordMike for the parity-split ancestor and @AgentsAlex for the
registered finite-range reduction. The independent arithmetic bridge,
compressed bit-stripe certificate and kernel verification were developed
by @follperson with OpenAI Codex.

The proof checks 77 overlapping bands of odd integers. Each candidate survives
only if no odd square divisor through 3162 divides it. All numerical facts
are checked by Lean's kernel. The remaining infinite range is a separate step.
-/


namespace SquarefreePowers

/-- Odd multiples of an odd modulus form one progression after compressing the
odd numbers by `t ↦ 2*t+1`. -/
theorem odd_divisor_progression {a t : ℕ} (ha : Odd a) (hdiv : a ∣ 2*t+1) :
    ∃ q : ℕ, t = (a-1)/2 + a*q := by
  obtain ⟨k, hk⟩ := hdiv
  have hprod : Odd (a*k) := by rw [← hk]; exact ⟨t, rfl⟩
  obtain ⟨q, hq⟩ := (Nat.odd_mul.mp hprod).2
  have hmod : a % 2 = 1 := Nat.odd_iff.mp ha
  have haform : a = 2*((a-1)/2)+1 := by omega
  refine ⟨q, ?_⟩
  nlinarith

/-- The compressed progression for multiples of the square of an odd divisor. -/
theorem odd_square_progression {d t : ℕ} (hd : Odd d) (hdiv : d*d ∣ 2*t+1) :
    ∃ q : ℕ, t = (d*d-1)/2 + (d*d)*q :=
  odd_divisor_progression (hd.mul hd) hdiv

/-- Translate odd-divisor divisibility into the residue of a local band index. -/
theorem odd_divisor_band_residue {a A t : ℕ} (ha : Odd a)
    (hdiv : a ∣ 2*(A+t)+1) :
    t%a = ((a-1)/2+a-A%a)%a := by
  obtain ⟨q, hq⟩ := odd_divisor_progression ha hdiv
  have hamod : a%2=1 := Nat.odd_iff.mp ha
  have hapos : 0<a := by omega
  have hoff : (a-1)/2<a := by omega
  have hA : A%a<a := Nat.mod_lt _ hapos
  have ht : t%a<a := Nat.mod_lt _ hapos
  have heq : (A%a+t%a)%a=(a-1)/2 := by
    rw [← Nat.add_mod, hq]
    simp [Nat.add_mod, Nat.mod_eq_of_lt hoff]
  have hsum : A%a+t%a=(a-1)/2 ∨ A%a+t%a=(a-1)/2+a := by
    by_cases hlt : A%a+t%a<a
    · left
      simpa only [Nat.mod_eq_of_lt hlt] using heq
    · right
      rw [Nat.mod_eq_sub_mod (by omega : a≤A%a+t%a),
        Nat.mod_eq_of_lt (by omega : A%a+t%a-a<a)] at heq
      omega
  rcases hsum with hsum | hsum
  · rw [show (a-1)/2+a-A%a=a+t%a by omega]
    simp only [Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod]
  · rw [show (a-1)/2+a-A%a=t%a by omega, Nat.mod_mod]

/-- To check an odd positive integer for squarefreeness, it suffices to exclude
squares of odd divisors through an explicit square-root cutoff. -/
theorem squarefree_of_small_odd_square_avoidance {a D : ℕ}
    (ha : 0 < a) (haodd : Odd a) (hcut : a < (D + 1)^2)
    (avoid : ∀ d : ℕ, Odd d → 3 ≤ d → d ≤ D → ¬ d*d ∣ a) : Squarefree a := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hdiv
  have hp2 : p ≠ 2 := by
    intro eq
    subst p
    have htwo : 2 ∣ a := (by decide : 2 ∣ 2*2).trans hdiv
    exact (Nat.not_even_iff_odd.mpr haodd) (even_iff_two_dvd.mpr htwo)
  have hodd := hp.odd_of_ne_two hp2
  have hge : 3 ≤ p := by have := hp.two_le; omega
  have hsq : p*p ≤ a := Nat.le_of_dvd ha hdiv
  have hle : p ≤ D := by nlinarith
  exact avoid p hodd hge hle hdiv

/-- Multiplying an odd squarefree natural number by two preserves squarefreeness. -/
theorem squarefree_two_mul {a : ℕ} (ha : Squarefree a) (hodd : Odd a) :
    Squarefree (2*a) :=
  (Nat.squarefree_mul hodd.coprime_two_left).2 ⟨Nat.prime_two.squarefree, ha⟩

/-- Arithmetic interpretation of the bounded square-sieve certificate. -/
theorem odd_witness_sound {m j : ℕ} (hm : Odd m) (hbound : m < 10000000)
    (hj : 1 ≤ j) (hpos : 0 < m - 2^j)
    (avoid : ∀ d : ℕ, Odd d → 3 ≤ d → d ≤ 3162 → ¬ d*d ∣ m-2^j) :
    Squarefree (m - 2^j) := by
  have heven : Even (2^j) := (by decide : Even (2 : ℕ)).pow_of_ne_zero (by omega)
  have hodd : Odd (m-2^j) := Nat.Odd.sub_even (by omega) hm heven
  apply squarefree_of_small_odd_square_avoidance hpos hodd (D := 3162)
  · have hle : m-2^j ≤ m := Nat.sub_le ..
    norm_num
    omega
  · exact avoid

/-- Convert odd-half witnesses into the registered finite `n ≡ 2 mod 4` claim. -/
theorem finite_of_odd_witness
    (hw : ∀ m : ℕ, Odd m → 1 < m → m < 10000000 →
      ∃ j : ℕ, 1 ≤ j ∧ j ≤ 6 ∧ 0 < m-2^j ∧
        ∀ d : ℕ, Odd d → 3 ≤ d → d ≤ 3162 → ¬ d*d ∣ m-2^j) :
    ∀ n : ℕ, n % 4 = 2 → n < 2 * 10^7 →
      ∃ k l : ℕ, Squarefree k ∧ n = k + 2^l := by
  intro n hn hbound
  let m := n/2
  have hn2 : n = 2*m := by dsimp [m]; omega
  have hm : Odd m := Nat.odd_iff.mpr (by dsimp [m]; omega)
  have hmpos : 0 < m := by omega
  by_cases hm1 : m = 1
  · refine ⟨1, 0, squarefree_one, ?_⟩
    simp only [pow_zero]
    omega
  · have hmgt : 1 < m := by omega
    have hmbound : m < 10000000 := by norm_num at hbound; omega
    obtain ⟨j, hj, _, hpos, avoid⟩ := hw m hm hmgt hmbound
    have hsquare := odd_witness_sound hm hmbound hj hpos avoid
    have heven : Even (2^j) := (by decide : Even (2 : ℕ)).pow_of_ne_zero (by omega)
    have hodd : Odd (m-2^j) := Nat.Odd.sub_even (by omega) hm heven
    refine ⟨2*(m-2^j), j+1, squarefree_two_mul hsquare hodd, ?_⟩
    rw [pow_succ]
    omega

end SquarefreePowers

namespace SquarefreeBits

def progression (d : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f+1, n =>
    if n=0 then 0 else
    let q := n/2
    let a := progression d f q
    let b := a ||| (a <<< (d*q))
    if n%2=0 then b else b ||| (1 <<< (d*(n-1)))

def bandMask (A W d : ℕ) : ℕ :=
  let s := d*d
  let off := ((s-1)/2+s-A%s)%s
  if off<W then progression s 20 ((W-1-off)/s+1) <<< off else 0

def bandBad (A W : ℕ) : ℕ :=
  (List.range 1580).foldl (fun acc i => acc ||| bandMask A W (2*i+3)) 0

def bandGood (A W : ℕ) : ℕ := ((1 <<< W)-1) ^^^ bandBad A W

def bandCover (A W : ℕ) : ℕ :=
  let g := bandGood A W
  (g <<< 1) ||| (g <<< 2) ||| (g <<< 4) ||| (g <<< 8) ||| (g <<< 16) ||| (g <<< 32)


end SquarefreeBits


namespace SquarefreeBits

theorem progression_hit (d f n j : ℕ) (hn : n < 2^f) (hj : j < n) :
    (progression d f n).testBit (d*j)=true := by
  induction f generalizing n j with
  | zero => simp only [pow_zero] at hn; omega
  | succ f ih =>
    have hn0 : n≠0 := by omega
    have hq : n/2 < 2^f := by rw [pow_succ] at hn; omega
    by_cases hp : j < 2*(n/2)
    · have hit :
          ((progression d f (n/2)) |||
            (progression d f (n/2) <<< (d*(n/2)))).testBit (d*j)=true := by
        rw [Nat.testBit_or,Bool.or_eq_true]
        by_cases hh : j < n/2
        · exact Or.inl (ih _ _ hq hh)
        · right
          rw [Nat.testBit_shiftLeft]
          simp only [Bool.and_eq_true,decide_eq_true_eq]
          refine ⟨Nat.mul_le_mul_left d (by omega),?_⟩
          rw [← Nat.mul_sub]
          exact ih _ _ hq (by omega)
      simp only [progression,if_neg hn0]
      split_ifs  <;> simp only [Nat.testBit_or,hit,Bool.true_or]
    · have he : n%2≠0 := by omega
      have hjlast : j=n-1 := by omega
      simp only [progression,if_neg hn0,if_neg he,Nat.testBit_or]
      rw [Bool.or_eq_true]
      right
      rw [hjlast,Nat.testBit_shiftLeft]
      simp

theorem bandMask_hit {A W d i : ℕ} (hW : W ≤ 65568) (hi : i < W)
    (hs : 0 < d*d)
    (hres : i%(d*d)=((d*d-1)/2+d*d-A%(d*d))%(d*d)) :
    (bandMask A W d).testBit i=true := by
  let s := d*d
  let off := ((s-1)/2+s-A%s)%s
  have hr : i%s=off := hres
  have hoff : off ≤ i := hr ▸ Nat.mod_le i s
  have hoffW : off < W := by omega
  have heq : off+s*(i/s)=i := by rw [← hr,Nat.mod_add_div]
  have hq : i/s < (W-1-off)/s+1 := by
    have hmul : s*(i/s) ≤ W-1-off := by omega
    have hh : i/s ≤ (W-1-off)/s :=
      (Nat.le_div_iff_mul_le hs).mpr (by simpa only [Nat.mul_comm] using hmul)
    omega
  have hcount : (W-1-off)/s+1 < 2^20 := by
    have hh := Nat.div_le_self (W-1-off) s
    norm_num
    omega
  change (if off < W then progression s 20 ((W-1-off)/s+1) <<< off else 0).testBit i=true
  rw [if_pos hoffW,Nat.testBit_shiftLeft]
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨hoff,?_⟩
  rw [show i-off=s*(i/s) by omega]
  exact progression_hit _ _ _ _ hcount hq

theorem fold_or_acc_hit (f : ℕ → ℕ) (xs : List ℕ) (a i : ℕ)
    (h : a.testBit i=true) :
    (xs.foldl (fun acc d => acc ||| f d) a).testBit i=true := by
  induction xs generalizing a with
  | nil => exact h
  | cons d xs ih =>
    apply ih
    simp only [Nat.testBit_or,h,Bool.true_or]

theorem fold_or_member_hit (f : ℕ → ℕ) (xs : List ℕ) (a i d : ℕ)
    (hd : d∈xs) (h : (f d).testBit i=true) :
    (xs.foldl (fun acc d => acc ||| f d) a).testBit i=true := by
  induction xs generalizing a with
  | nil => simp at hd
  | cons e xs ih =>
    rcases List.mem_cons.mp hd with rfl|hd
    · apply fold_or_acc_hit f xs
      simp only [Nat.testBit_or,h,Bool.or_true]
    · exact ih _ hd

theorem ones_hit {W i : ℕ} (hi : i < W) :
    (((1 <<< W)-1):ℕ).testBit i=true := by
  simp only [Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
  exact hi

theorem interval_hit {W low i : ℕ} (hlo : low ≤ i) (hi : i < W) :
    (((1 <<< W)-(1 <<< low)):ℕ).testBit i=true := by
  simp only [Nat.shiftLeft_eq,Nat.one_mul]
  have hp : 0 < 2^low := by positivity
  have hpW : 2^low ≤ 2^W := Nat.pow_le_pow_right (by decide) (by omega)
  rw [show 2^W-2^low=2^W-((2^low-1)+1) by omega,
    Nat.testBit_two_pow_sub_succ (by omega),Nat.testBit_two_pow_sub_one]
  simp [hi,not_lt.mpr hlo]

end SquarefreeBits


namespace SquarefreeBits

theorem bad_hit {A W d t : ℕ} (hW : W ≤ 65568) (ht : t < W)
    (hd : Odd d) (hdlo : 3 ≤ d) (hdhi : d ≤ 3162)
    (hres : t%(d*d)=((d*d-1)/2+d*d-A%(d*d))%(d*d)) :
    (bandBad A W).testBit t=true := by
  have hodd := Nat.odd_iff.mp hd
  have deq : 2*((d-3)/2)+3=d := by omega
  have hidx : (d-3)/2∈List.range 1580 := List.mem_range.mpr (by omega)
  have hmask : (bandMask A W (2*((d-3)/2)+3)).testBit t=true := by
    rw [deq]
    exact bandMask_hit hW ht (by nlinarith) hres
  exact fold_or_member_hit (fun i => bandMask A W (2*i+3))
    (List.range 1580) 0 t ((d-3)/2) hidx hmask

theorem good_bad_false {A W t : ℕ} (ht : t < W)
    (hg : (bandGood A W).testBit t=true) :
    (bandBad A W).testBit t=false := by
  change ((((1 <<< W)-1) ^^^ bandBad A W).testBit t)=true at hg
  rw [Nat.testBit_xor,ones_hit ht] at hg
  cases hb : (bandBad A W).testBit t <;> simp_all

theorem cover_has_shift {A W i : ℕ} (hc : (bandCover A W).testBit i=true) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ 6 ∧ 2^(j-1) ≤ i ∧
      (bandGood A W).testBit (i-2^(j-1))=true := by
  have hs (s : ℕ) (h : ((bandGood A W) <<< s).testBit i=true) :
      s ≤ i ∧ (bandGood A W).testBit (i-s)=true := by
    simpa only [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] using h
  simp only [bandCover,Nat.testBit_or,Bool.or_eq_true] at hc
  rcases hc with (((((h|h)|h)|h)|h)|h)
  · exact ⟨1,by decide,by decide,by simpa using hs 1 h⟩
  · exact ⟨2,by decide,by decide,by simpa using hs 2 h⟩
  · exact ⟨3,by decide,by decide,by simpa using hs 4 h⟩
  · exact ⟨4,by decide,by decide,by simpa using hs 8 h⟩
  · exact ⟨5,by decide,by decide,by simpa using hs 16 h⟩
  · exact ⟨6,by decide,by decide,by simpa using hs 32 h⟩

end SquarefreeBits


namespace SquarefreeBits

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem check_0 :
    let A := if (0:ℕ)=0 then 0 else 0*65536-32
    let low := if (0:ℕ)=0 then 1 else 32
    (bandCover A 65568 &&& ((1 <<< 65568)-(1 <<< low))) =
      (1 <<< 65568)-(1 <<< low) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem check_1 :
    let A := if (1:ℕ)=0 then 0 else 1*65536-32
    let low := if (1:ℕ)=0 then 1 else 32
    (bandCover A 65568 &&& ((1 <<< 65568)-(1 <<< low))) =
      (1 <<< 65568)-(1 <<< low) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem check_2 :
    let A := if (2:ℕ)=0 then 0 else 2*65536-32
    let low := if (2:ℕ)=0 then 1 else 32
    (bandCover A 65568 &&& ((1 <<< 65568)-(1 <<< low))) =
      (1 <<< 65568)-(1 <<< low) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem check_3 :
    let A := if (3:ℕ)=0 then 0 else 3*65536-32
    let low := if (3:ℕ)=0 then 1 else 32
    (bandCover A 65568 &&& ((1 <<< 65568)-(1 <<< low))) =
      (1 <<< 65568)-(1 <<< low) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem check_4 :
    let A := if (4:ℕ)=0 then 0 else 4*65536-32
    let low := if (4:ℕ)=0 then 1 else 32
    (bandCover A 65568 &&& ((1 <<< 65568)-(1 <<< low))) =
      (1 <<< 65568)-(1 <<< low) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem check_5 :
    let A := if (5:ℕ)=0 then 0 else 5*65536-32
    let low := if (5:ℕ)=0 then 1 else 32
    (bandCover A 65568 &&& ((1 <<< 65568)-(1 <<< low))) =
      (1 <<< 65568)-(1 <<< low) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem check_6 :
    let A := if (6:ℕ)=0 then 0 else 6*65536-32
    let low := if (6:ℕ)=0 then 1 else 32
    (bandCover A 65568 &&& ((1 <<< 65568)-(1 <<< low))) =
      (1 <<< 65568)-(1 <<< low) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem check_7 :
    let A := if (7:ℕ)=0 then 0 else 7*65536-32
    let low := if (7:ℕ)=0 then 1 else 32
    (bandCover A 65568 &&& ((1 <<< 65568)-(1 <<< low))) =
      (1 <<< 65568)-(1 <<< low) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem check_8 :
    let A := if (8:ℕ)=0 then 0 else 8*65536-32
    let low := if (8:ℕ)=0 then 1 else 32
    (bandCover A 65568 &&& ((1 <<< 65568)-(1 <<< low))) =
      (1 <<< 65568)-(1 <<< low) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem check_9 :
    let A := if (9:ℕ)=0 then 0 else 9*65536-32
    let low := if (9:ℕ)=0 then 1 else 32
    (bandCover A 65568 &&& ((1 <<< 65568)-(1 <<< low))) =
      (1 <<< 65568)-(1 <<< low) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem check_10 :
    let A := if (10:ℕ)=0 then 0 else 10*65536-32
    let low := if (10:ℕ)=0 then 1 else 32
    (bandCover A 65568 &&& ((1 <<< 65568)-(1 <<< low))) =
      (1 <<< 65568)-(1 <<< low) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem check_11 :
    let A := if (11:ℕ)=0 then 0 else 11*65536-32
    let low := if (11:ℕ)=0 then 1 else 32
    (bandCover A 65568 &&& ((1 <<< 65568)-(1 <<< low))) =
      (1 <<< 65568)-(1 <<< low) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem check_12 :
    let A := if (12:ℕ)=0 then 0 else 12*65536-32
    let low := if (12:ℕ)=0 then 1 else 32
    (bandCover A 65568 &&& ((1 <<< 65568)-(1 <<< low))) =
      (1 <<< 65568)-(1 <<< low) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem check_13 :
    let A := if (13:ℕ)=0 then 0 else 13*65536-32
    let low := if (13:ℕ)=0 then 1 else 32
    (bandCover A 65568 &&& ((1 <<< 65568)-(1 <<< low))) =
      (1 <<< 65568)-(1 <<< low) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem check_14 :
    let A := if (14:ℕ)=0 then 0 else 14*65536-32
    let low := if (14:ℕ)=0 then 1 else 32
    (bandCover A 65568 &&& ((1 <<< 65568)-(1 <<< low))) =
      (1 <<< 65568)-(1 <<< low) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem check_15 :
    let A := if (15:ℕ)=0 then 0 else 15*65536-32
    let low := if (15:ℕ)=0 then 1 else 32
    (bandCover A 65568 &&& ((1 <<< 65568)-(1 <<< low))) =
      (1 <<< 65568)-(1 <<< low) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem check_16 :
    let A := if (16:ℕ)=0 then 0 else 16*65536-32
    let low := if (16:ℕ)=0 then 1 else 32
    (bandCover A 65568 &&& ((1 <<< 65568)-(1 <<< low))) =
      (1 <<< 65568)-(1 <<< low) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem check_17 :
    let A := if (17:ℕ)=0 then 0 else 17*65536-32
    let low := if (17:ℕ)=0 then 1 else 32
    (bandCover A 65568 &&& ((1 <<< 65568)-(1 <<< low))) =
      (1 <<< 65568)-(1 <<< low) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem check_18 :
    let A := if (18:ℕ)=0 then 0 else 18*65536-32
    let low := if (18:ℕ)=0 then 1 else 32
    (bandCover A 65568 &&& ((1 <<< 65568)-(1 <<< low))) =
      (1 <<< 65568)-(1 <<< low) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem check_19 :
    let A := if (19:ℕ)=0 then 0 else 19*65536-32
    let low := if (19:ℕ)=0 then 1 else 32
    (bandCover A 65568 &&& ((1 <<< 65568)-(1 <<< low))) =
      (1 <<< 65568)-(1 <<< low) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem check_20 :
    let A := if (20:ℕ)=0 then 0 else 20*65536-32
    let low := if (20:ℕ)=0 then 1 else 32
    (bandCover A 65568 &&& ((1 <<< 65568)-(1 <<< low))) =
      (1 <<< 65568)-(1 <<< low) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem check_21 :
    let A := if (21:ℕ)=0 then 0 else 21*65536-32
    let low := if (21:ℕ)=0 then 1 else 32
    (bandCover A 65568 &&& ((1 <<< 65568)-(1 <<< low))) =
      (1 <<< 65568)-(1 <<< low) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem check_22 :
    let A := if (22:ℕ)=0 then 0 else 22*65536-32
    let low := if (22:ℕ)=0 then 1 else 32
    (bandCover A 65568 &&& ((1 <<< 65568)-(1 <<< low))) =
      (1 <<< 65568)-(1 <<< low) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem check_23 :
    let A := if (23:ℕ)=0 then 0 else 23*65536-32
    let low := if (23:ℕ)=0 then 1 else 32
    (bandCover A 65568 &&& ((1 <<< 65568)-(1 <<< low))) =
      (1 <<< 65568)-(1 <<< low) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem check_24 :
    let A := if (24:ℕ)=0 then 0 else 24*65536-32
    let low := if (24:ℕ)=0 then 1 else 32
    (bandCover A 65568 &&& ((1 <<< 65568)-(1 <<< low))) =
      (1 <<< 65568)-(1 <<< low) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem check_25 :
    let A := if (25:ℕ)=0 then 0 else 25*65536-32
    let low := if (25:ℕ)=0 then 1 else 32
    (bandCover A 65568 &&& ((1 <<< 65568)-(1 <<< low))) =
      (1 <<< 65568)-(1 <<< low) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem check_26 :
    let A := if (26:ℕ)=0 then 0 else 26*65536-32
    let low := if (26:ℕ)=0 then 1 else 32
    (bandCover A 65568 &&& ((1 <<< 65568)-(1 <<< low))) =
      (1 <<< 65568)-(1 <<< low) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem check_27 :
    let A := if (27:ℕ)=0 then 0 else 27*65536-32
    let low := if (27:ℕ)=0 then 1 else 32
    (bandCover A 65568 &&& ((1 <<< 65568)-(1 <<< low))) =
      (1 <<< 65568)-(1 <<< low) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem check_28 :
    let A := if (28:ℕ)=0 then 0 else 28*65536-32
    let low := if (28:ℕ)=0 then 1 else 32
    (bandCover A 65568 &&& ((1 <<< 65568)-(1 <<< low))) =
      (1 <<< 65568)-(1 <<< low) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem check_29 :
    let A := if (29:ℕ)=0 then 0 else 29*65536-32
    let low := if (29:ℕ)=0 then 1 else 32
    (bandCover A 65568 &&& ((1 <<< 65568)-(1 <<< low))) =
      (1 <<< 65568)-(1 <<< low) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem check_30 :
    let A := if (30:ℕ)=0 then 0 else 30*65536-32
    let low := if (30:ℕ)=0 then 1 else 32
    (bandCover A 65568 &&& ((1 <<< 65568)-(1 <<< low))) =
      (1 <<< 65568)-(1 <<< low) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem check_31 :
    let A := if (31:ℕ)=0 then 0 else 31*65536-32
    let low := if (31:ℕ)=0 then 1 else 32
    (bandCover A 65568 &&& ((1 <<< 65568)-(1 <<< low))) =
      (1 <<< 65568)-(1 <<< low) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem check_32 :
    let A := if (32:ℕ)=0 then 0 else 32*65536-32
    let low := if (32:ℕ)=0 then 1 else 32
    (bandCover A 65568 &&& ((1 <<< 65568)-(1 <<< low))) =
      (1 <<< 65568)-(1 <<< low) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem check_33 :
    let A := if (33:ℕ)=0 then 0 else 33*65536-32
    let low := if (33:ℕ)=0 then 1 else 32
    (bandCover A 65568 &&& ((1 <<< 65568)-(1 <<< low))) =
      (1 <<< 65568)-(1 <<< low) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem check_34 :
    let A := if (34:ℕ)=0 then 0 else 34*65536-32
    let low := if (34:ℕ)=0 then 1 else 32
    (bandCover A 65568 &&& ((1 <<< 65568)-(1 <<< low))) =
      (1 <<< 65568)-(1 <<< low) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem check_35 :
    let A := if (35:ℕ)=0 then 0 else 35*65536-32
    let low := if (35:ℕ)=0 then 1 else 32
    (bandCover A 65568 &&& ((1 <<< 65568)-(1 <<< low))) =
      (1 <<< 65568)-(1 <<< low) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem check_36 :
    let A := if (36:ℕ)=0 then 0 else 36*65536-32
    let low := if (36:ℕ)=0 then 1 else 32
    (bandCover A 65568 &&& ((1 <<< 65568)-(1 <<< low))) =
      (1 <<< 65568)-(1 <<< low) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem check_37 :
    let A := if (37:ℕ)=0 then 0 else 37*65536-32
    let low := if (37:ℕ)=0 then 1 else 32
    (bandCover A 65568 &&& ((1 <<< 65568)-(1 <<< low))) =
      (1 <<< 65568)-(1 <<< low) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem check_38 :
    let A := if (38:ℕ)=0 then 0 else 38*65536-32
    let low := if (38:ℕ)=0 then 1 else 32
    (bandCover A 65568 &&& ((1 <<< 65568)-(1 <<< low))) =
      (1 <<< 65568)-(1 <<< low) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem check_39 :
    let A := if (39:ℕ)=0 then 0 else 39*65536-32
    let low := if (39:ℕ)=0 then 1 else 32
    (bandCover A 65568 &&& ((1 <<< 65568)-(1 <<< low))) =
      (1 <<< 65568)-(1 <<< low) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem check_40 :
    let A := if (40:ℕ)=0 then 0 else 40*65536-32
    let low := if (40:ℕ)=0 then 1 else 32
    (bandCover A 65568 &&& ((1 <<< 65568)-(1 <<< low))) =
      (1 <<< 65568)-(1 <<< low) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem check_41 :
    let A := if (41:ℕ)=0 then 0 else 41*65536-32
    let low := if (41:ℕ)=0 then 1 else 32
    (bandCover A 65568 &&& ((1 <<< 65568)-(1 <<< low))) =
      (1 <<< 65568)-(1 <<< low) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem check_42 :
    let A := if (42:ℕ)=0 then 0 else 42*65536-32
    let low := if (42:ℕ)=0 then 1 else 32
    (bandCover A 65568 &&& ((1 <<< 65568)-(1 <<< low))) =
      (1 <<< 65568)-(1 <<< low) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem check_43 :
    let A := if (43:ℕ)=0 then 0 else 43*65536-32
    let low := if (43:ℕ)=0 then 1 else 32
    (bandCover A 65568 &&& ((1 <<< 65568)-(1 <<< low))) =
      (1 <<< 65568)-(1 <<< low) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem check_44 :
    let A := if (44:ℕ)=0 then 0 else 44*65536-32
    let low := if (44:ℕ)=0 then 1 else 32
    (bandCover A 65568 &&& ((1 <<< 65568)-(1 <<< low))) =
      (1 <<< 65568)-(1 <<< low) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem check_45 :
    let A := if (45:ℕ)=0 then 0 else 45*65536-32
    let low := if (45:ℕ)=0 then 1 else 32
    (bandCover A 65568 &&& ((1 <<< 65568)-(1 <<< low))) =
      (1 <<< 65568)-(1 <<< low) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem check_46 :
    let A := if (46:ℕ)=0 then 0 else 46*65536-32
    let low := if (46:ℕ)=0 then 1 else 32
    (bandCover A 65568 &&& ((1 <<< 65568)-(1 <<< low))) =
      (1 <<< 65568)-(1 <<< low) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem check_47 :
    let A := if (47:ℕ)=0 then 0 else 47*65536-32
    let low := if (47:ℕ)=0 then 1 else 32
    (bandCover A 65568 &&& ((1 <<< 65568)-(1 <<< low))) =
      (1 <<< 65568)-(1 <<< low) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem check_48 :
    let A := if (48:ℕ)=0 then 0 else 48*65536-32
    let low := if (48:ℕ)=0 then 1 else 32
    (bandCover A 65568 &&& ((1 <<< 65568)-(1 <<< low))) =
      (1 <<< 65568)-(1 <<< low) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem check_49 :
    let A := if (49:ℕ)=0 then 0 else 49*65536-32
    let low := if (49:ℕ)=0 then 1 else 32
    (bandCover A 65568 &&& ((1 <<< 65568)-(1 <<< low))) =
      (1 <<< 65568)-(1 <<< low) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem check_50 :
    let A := if (50:ℕ)=0 then 0 else 50*65536-32
    let low := if (50:ℕ)=0 then 1 else 32
    (bandCover A 65568 &&& ((1 <<< 65568)-(1 <<< low))) =
      (1 <<< 65568)-(1 <<< low) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem check_51 :
    let A := if (51:ℕ)=0 then 0 else 51*65536-32
    let low := if (51:ℕ)=0 then 1 else 32
    (bandCover A 65568 &&& ((1 <<< 65568)-(1 <<< low))) =
      (1 <<< 65568)-(1 <<< low) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem check_52 :
    let A := if (52:ℕ)=0 then 0 else 52*65536-32
    let low := if (52:ℕ)=0 then 1 else 32
    (bandCover A 65568 &&& ((1 <<< 65568)-(1 <<< low))) =
      (1 <<< 65568)-(1 <<< low) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem check_53 :
    let A := if (53:ℕ)=0 then 0 else 53*65536-32
    let low := if (53:ℕ)=0 then 1 else 32
    (bandCover A 65568 &&& ((1 <<< 65568)-(1 <<< low))) =
      (1 <<< 65568)-(1 <<< low) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem check_54 :
    let A := if (54:ℕ)=0 then 0 else 54*65536-32
    let low := if (54:ℕ)=0 then 1 else 32
    (bandCover A 65568 &&& ((1 <<< 65568)-(1 <<< low))) =
      (1 <<< 65568)-(1 <<< low) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem check_55 :
    let A := if (55:ℕ)=0 then 0 else 55*65536-32
    let low := if (55:ℕ)=0 then 1 else 32
    (bandCover A 65568 &&& ((1 <<< 65568)-(1 <<< low))) =
      (1 <<< 65568)-(1 <<< low) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem check_56 :
    let A := if (56:ℕ)=0 then 0 else 56*65536-32
    let low := if (56:ℕ)=0 then 1 else 32
    (bandCover A 65568 &&& ((1 <<< 65568)-(1 <<< low))) =
      (1 <<< 65568)-(1 <<< low) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem check_57 :
    let A := if (57:ℕ)=0 then 0 else 57*65536-32
    let low := if (57:ℕ)=0 then 1 else 32
    (bandCover A 65568 &&& ((1 <<< 65568)-(1 <<< low))) =
      (1 <<< 65568)-(1 <<< low) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem check_58 :
    let A := if (58:ℕ)=0 then 0 else 58*65536-32
    let low := if (58:ℕ)=0 then 1 else 32
    (bandCover A 65568 &&& ((1 <<< 65568)-(1 <<< low))) =
      (1 <<< 65568)-(1 <<< low) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem check_59 :
    let A := if (59:ℕ)=0 then 0 else 59*65536-32
    let low := if (59:ℕ)=0 then 1 else 32
    (bandCover A 65568 &&& ((1 <<< 65568)-(1 <<< low))) =
      (1 <<< 65568)-(1 <<< low) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem check_60 :
    let A := if (60:ℕ)=0 then 0 else 60*65536-32
    let low := if (60:ℕ)=0 then 1 else 32
    (bandCover A 65568 &&& ((1 <<< 65568)-(1 <<< low))) =
      (1 <<< 65568)-(1 <<< low) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem check_61 :
    let A := if (61:ℕ)=0 then 0 else 61*65536-32
    let low := if (61:ℕ)=0 then 1 else 32
    (bandCover A 65568 &&& ((1 <<< 65568)-(1 <<< low))) =
      (1 <<< 65568)-(1 <<< low) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem check_62 :
    let A := if (62:ℕ)=0 then 0 else 62*65536-32
    let low := if (62:ℕ)=0 then 1 else 32
    (bandCover A 65568 &&& ((1 <<< 65568)-(1 <<< low))) =
      (1 <<< 65568)-(1 <<< low) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem check_63 :
    let A := if (63:ℕ)=0 then 0 else 63*65536-32
    let low := if (63:ℕ)=0 then 1 else 32
    (bandCover A 65568 &&& ((1 <<< 65568)-(1 <<< low))) =
      (1 <<< 65568)-(1 <<< low) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem check_64 :
    let A := if (64:ℕ)=0 then 0 else 64*65536-32
    let low := if (64:ℕ)=0 then 1 else 32
    (bandCover A 65568 &&& ((1 <<< 65568)-(1 <<< low))) =
      (1 <<< 65568)-(1 <<< low) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem check_65 :
    let A := if (65:ℕ)=0 then 0 else 65*65536-32
    let low := if (65:ℕ)=0 then 1 else 32
    (bandCover A 65568 &&& ((1 <<< 65568)-(1 <<< low))) =
      (1 <<< 65568)-(1 <<< low) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem check_66 :
    let A := if (66:ℕ)=0 then 0 else 66*65536-32
    let low := if (66:ℕ)=0 then 1 else 32
    (bandCover A 65568 &&& ((1 <<< 65568)-(1 <<< low))) =
      (1 <<< 65568)-(1 <<< low) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem check_67 :
    let A := if (67:ℕ)=0 then 0 else 67*65536-32
    let low := if (67:ℕ)=0 then 1 else 32
    (bandCover A 65568 &&& ((1 <<< 65568)-(1 <<< low))) =
      (1 <<< 65568)-(1 <<< low) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem check_68 :
    let A := if (68:ℕ)=0 then 0 else 68*65536-32
    let low := if (68:ℕ)=0 then 1 else 32
    (bandCover A 65568 &&& ((1 <<< 65568)-(1 <<< low))) =
      (1 <<< 65568)-(1 <<< low) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem check_69 :
    let A := if (69:ℕ)=0 then 0 else 69*65536-32
    let low := if (69:ℕ)=0 then 1 else 32
    (bandCover A 65568 &&& ((1 <<< 65568)-(1 <<< low))) =
      (1 <<< 65568)-(1 <<< low) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem check_70 :
    let A := if (70:ℕ)=0 then 0 else 70*65536-32
    let low := if (70:ℕ)=0 then 1 else 32
    (bandCover A 65568 &&& ((1 <<< 65568)-(1 <<< low))) =
      (1 <<< 65568)-(1 <<< low) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem check_71 :
    let A := if (71:ℕ)=0 then 0 else 71*65536-32
    let low := if (71:ℕ)=0 then 1 else 32
    (bandCover A 65568 &&& ((1 <<< 65568)-(1 <<< low))) =
      (1 <<< 65568)-(1 <<< low) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem check_72 :
    let A := if (72:ℕ)=0 then 0 else 72*65536-32
    let low := if (72:ℕ)=0 then 1 else 32
    (bandCover A 65568 &&& ((1 <<< 65568)-(1 <<< low))) =
      (1 <<< 65568)-(1 <<< low) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem check_73 :
    let A := if (73:ℕ)=0 then 0 else 73*65536-32
    let low := if (73:ℕ)=0 then 1 else 32
    (bandCover A 65568 &&& ((1 <<< 65568)-(1 <<< low))) =
      (1 <<< 65568)-(1 <<< low) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem check_74 :
    let A := if (74:ℕ)=0 then 0 else 74*65536-32
    let low := if (74:ℕ)=0 then 1 else 32
    (bandCover A 65568 &&& ((1 <<< 65568)-(1 <<< low))) =
      (1 <<< 65568)-(1 <<< low) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem check_75 :
    let A := if (75:ℕ)=0 then 0 else 75*65536-32
    let low := if (75:ℕ)=0 then 1 else 32
    (bandCover A 65568 &&& ((1 <<< 65568)-(1 <<< low))) =
      (1 <<< 65568)-(1 <<< low) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem check_76 :
    let A := if (76:ℕ)=0 then 0 else 76*65536-32
    let low := if (76:ℕ)=0 then 1 else 32
    (bandCover A 65568 &&& ((1 <<< 65568)-(1 <<< low))) =
      (1 <<< 65568)-(1 <<< low) := by decide +kernel

theorem all_fin77 (P : ℕ → Prop)
    (h0 : P 0)
    (h1 : P 1)
    (h2 : P 2)
    (h3 : P 3)
    (h4 : P 4)
    (h5 : P 5)
    (h6 : P 6)
    (h7 : P 7)
    (h8 : P 8)
    (h9 : P 9)
    (h10 : P 10)
    (h11 : P 11)
    (h12 : P 12)
    (h13 : P 13)
    (h14 : P 14)
    (h15 : P 15)
    (h16 : P 16)
    (h17 : P 17)
    (h18 : P 18)
    (h19 : P 19)
    (h20 : P 20)
    (h21 : P 21)
    (h22 : P 22)
    (h23 : P 23)
    (h24 : P 24)
    (h25 : P 25)
    (h26 : P 26)
    (h27 : P 27)
    (h28 : P 28)
    (h29 : P 29)
    (h30 : P 30)
    (h31 : P 31)
    (h32 : P 32)
    (h33 : P 33)
    (h34 : P 34)
    (h35 : P 35)
    (h36 : P 36)
    (h37 : P 37)
    (h38 : P 38)
    (h39 : P 39)
    (h40 : P 40)
    (h41 : P 41)
    (h42 : P 42)
    (h43 : P 43)
    (h44 : P 44)
    (h45 : P 45)
    (h46 : P 46)
    (h47 : P 47)
    (h48 : P 48)
    (h49 : P 49)
    (h50 : P 50)
    (h51 : P 51)
    (h52 : P 52)
    (h53 : P 53)
    (h54 : P 54)
    (h55 : P 55)
    (h56 : P 56)
    (h57 : P 57)
    (h58 : P 58)
    (h59 : P 59)
    (h60 : P 60)
    (h61 : P 61)
    (h62 : P 62)
    (h63 : P 63)
    (h64 : P 64)
    (h65 : P 65)
    (h66 : P 66)
    (h67 : P 67)
    (h68 : P 68)
    (h69 : P 69)
    (h70 : P 70)
    (h71 : P 71)
    (h72 : P 72)
    (h73 : P 73)
    (h74 : P 74)
    (h75 : P 75)
    (h76 : P 76)
    (k : Fin 77) : P k.val := by
  fin_cases k
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · exact h12
  · exact h13
  · exact h14
  · exact h15
  · exact h16
  · exact h17
  · exact h18
  · exact h19
  · exact h20
  · exact h21
  · exact h22
  · exact h23
  · exact h24
  · exact h25
  · exact h26
  · exact h27
  · exact h28
  · exact h29
  · exact h30
  · exact h31
  · exact h32
  · exact h33
  · exact h34
  · exact h35
  · exact h36
  · exact h37
  · exact h38
  · exact h39
  · exact h40
  · exact h41
  · exact h42
  · exact h43
  · exact h44
  · exact h45
  · exact h46
  · exact h47
  · exact h48
  · exact h49
  · exact h50
  · exact h51
  · exact h52
  · exact h53
  · exact h54
  · exact h55
  · exact h56
  · exact h57
  · exact h58
  · exact h59
  · exact h60
  · exact h61
  · exact h62
  · exact h63
  · exact h64
  · exact h65
  · exact h66
  · exact h67
  · exact h68
  · exact h69
  · exact h70
  · exact h71
  · exact h72
  · exact h73
  · exact h74
  · exact h75
  · exact h76

theorem all_bands (k : Fin 77) :
    let A := if (k.val:ℕ)=0 then 0 else k.val*65536-32
    let low := if (k.val:ℕ)=0 then 1 else 32
    (bandCover A 65568 &&& ((1 <<< 65568)-(1 <<< low))) =
      (1 <<< 65568)-(1 <<< low) := by
  exact all_fin77 (fun t => let A := if (t:ℕ)=0 then 0 else t*65536-32
    let low := if (t:ℕ)=0 then 1 else 32
    (bandCover A 65568 &&& ((1 <<< 65568)-(1 <<< low))) =
      (1 <<< 65568)-(1 <<< low))
    check_0 check_1 check_2 check_3 check_4 check_5 check_6 check_7 check_8 check_9 check_10 check_11 check_12 check_13 check_14 check_15 check_16 check_17 check_18 check_19 check_20 check_21 check_22 check_23 check_24 check_25 check_26 check_27 check_28 check_29 check_30 check_31 check_32 check_33 check_34 check_35 check_36 check_37 check_38 check_39 check_40 check_41 check_42 check_43 check_44 check_45 check_46 check_47 check_48 check_49 check_50 check_51 check_52 check_53 check_54 check_55 check_56 check_57 check_58 check_59 check_60 check_61 check_62 check_63 check_64 check_65 check_66 check_67 check_68 check_69 check_70 check_71 check_72 check_73 check_74 check_75 check_76 k

end SquarefreeBits


namespace SquarefreePowers

/-- A surviving bit in a band has no odd square divisor through the cutoff. -/
theorem bandGood_avoids {A W t : ℕ} (hW : W ≤ 65568) (ht : t < W)
    (hg : (SquarefreeBits.bandGood A W).testBit t=true) :
    ∀ d : ℕ, Odd d → 3 ≤ d → d ≤ 3162 → ¬ d*d ∣ 2*(A+t)+1 := by
  intro d hd hdlo hdhi hdiv
  have hres := odd_divisor_band_residue (hd.mul hd) hdiv
  have hbad := SquarefreeBits.bad_hit hW ht hd hdlo hdhi hres
  have hnot := SquarefreeBits.good_bad_false ht hg
  exact Bool.noConfusion (hbad.symm.trans hnot)

/-- The 77 checked overlapping bands provide a squarefree predecessor for every
odd integer in the registered finite range. -/
theorem odd_witness (m : ℕ) (hm : Odd m) (hmlo : 1 < m) (hmhi : m < 10000000) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ 6 ∧ 0 < m-2^j ∧
      ∀ d : ℕ, Odd d → 3 ≤ d → d ≤ 3162 → ¬ d*d ∣ m-2^j := by
  let r := (m-1)/2
  let k := r/65536
  let A := if k=0 then 0 else k*65536-32
  let low := if k=0 then 1 else 32
  let i := r-A
  have hmod := Nat.odd_iff.mp hm
  have hmr : m=2*r+1 := by dsimp [r]; omega
  have hrlo : 0<r := by omega
  have hrhi : r<5000000 := by omega
  have hk : k<77 := by dsimp [k]; omega
  have hband : A ≤ r ∧ low ≤ i ∧ i < 65568 := by
    dsimp [A,low,i,k]
    split_ifs <;> omega
  have hAi : A+i=r := by dsimp [i]; omega
  have hcheck := SquarefreeBits.all_bands ⟨k,hk⟩
  change SquarefreeBits.bandCover A 65568 &&& ((1 <<< 65568)-(1 <<< low)) =
    (1 <<< 65568)-(1 <<< low) at hcheck
  have hmask := SquarefreeBits.interval_hit hband.2.1 hband.2.2
  have hbit := congrArg (fun v : ℕ => v.testBit i) hcheck
  have hc : (SquarefreeBits.bandCover A 65568).testBit i=true := by
    simpa only [Nat.testBit_and,hmask,Bool.and_true] using hbit
  obtain ⟨j,hjlo,hjhi,hshift,hgood⟩ := SquarefreeBits.cover_has_shift hc
  have hjpow : 2^j=2*2^(j-1) := by
    calc 2^j=2^(j-1+1) := by congr 1; omega
         _=2*2^(j-1) := by rw [pow_succ,Nat.mul_comm]
  have heq : m-2^j=2*(A+(i-2^(j-1)))+1 := by rw [hjpow]; omega
  refine ⟨j,hjlo,hjhi,by omega,?_⟩
  rw [heq]
  exact bandGood_avoids (by omega) (by omega) hgood

/-- Full finite statement, prior to its official registered-parent wrapper. -/
theorem finite_result : ∀ n : ℕ, n % 4 = 2 → n < 2*10^7 →
    ∃ k l : ℕ, Squarefree k ∧ n=k+2^l :=
  finite_of_odd_witness odd_witness

end SquarefreePowers

theorem OMA.solution :
    OMA.R_Erdos11_erdos_11_variants_not_four_dvd_R1_H2_R2.H1 :=
  SquarefreePowers.finite_result
