import OMAReductions.R_oeis_a329107_R1

/-!
# Reduction of A329107 integrality to prime indices and lifting

It suffices to prove the divisibility at primes at least seven and to lift a known
prime-power divisor at a fixed index. The prime-index check controls every first
prime factor at every multiple by a single-digit Lucas identity for the two
central trinomial factors and a factorization into complete blocks. At five, the
normalization removes a power of five, so a separate argument proves cancellation
of each block of five terms directly in the residue field.
-/

/-! Unconditional first-factor-of-five divisibility for the normalized Sun sum.
Lucas congruences use Gareth Ma’s mathlib formalization of classical Lucas.
The five-adic expansion is adapted from @perturbedmuffin’s accepted R1.
New normalized residue and complete-block proof: OpenAI Codex and @follperson. -/



/-! Single-digit applications of Lucas's classical binomial congruence at five.
The general Lucastheorem used below is mathlib's proof by Gareth Ma. -/
namespace SunFive

theorem choose_digit (a b r s : ℕ) (hr : r < 5) (hs : s < 5) :
    (5*a+r).choose (5*b+s) ≡ a.choose b * r.choose s [MOD 5] := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat
    (n := 5*a+r) (k := 5*b+s) (p := 5)
  have hma : (5*a+r)%5 = r := by omega
  have hmb : (5*b+s)%5 = s := by omega
  have hda : (5*a+r)/5 = a := by omega
  have hdb : (5*b+s)/5 = b := by omega
  rw [hma,hmb,hda,hdb] at h
  simpa only [Nat.mul_comm] using h


theorem choose_digit_cast (a b r s : ℕ) (hr : r < 5) (hs : s < 5) :
    ((5*a+r).choose (5*b+s) : ZMod 5) = (a.choose b : ZMod 5) * (r.choose s : ZMod 5) := by
  exact_mod_cast (ZMod.natCast_eq_natCast_iff _ _ _).mpr (choose_digit a b r s hr hs)

theorem central_zero (t : ℕ) :
    (10*t).choose (5*t) ≡ (2*t).choose t [MOD 5] := by
  have hm : 5*(2*t)=10*t := by omega
  simpa only [hm, Nat.add_zero, Nat.choose_zero_right, Nat.mul_one] using
    choose_digit (2*t) t 0 0 (by decide) (by decide)

theorem central_two (t : ℕ) :
    (10*t+4).choose (5*t+2) ≡ (2*t).choose t [MOD 5] := by
  have h := choose_digit (2*t) t 4 2 (by decide) (by decide)
  have h6 : 6 ≡ 1 [MOD 5] := by decide
  have hh : (2*t).choose t * 6 ≡ (2*t).choose t [MOD 5] := by
    simpa using (Nat.ModEq.refl ((2*t).choose t)).mul h6
  have h' : (10*t+4).choose (5*t+2) ≡ (2*t).choose t * 6 [MOD 5] := by
    have hm : 5*(2*t)=10*t := by omega
    norm_num only [hm, Nat.choose] at h
    exact h
  exact h'.trans hh

theorem central_four (t : ℕ) :
    (10*t+8).choose (5*t+4) ≡ 0 [MOD 5] := by
  have h := choose_digit (2*t+1) t 3 4 (by decide) (by decide)
  have heq : 5*(2*t+1)+3 = 10*t+8 := by omega
  simpa only [heq, Nat.choose_eq_zero_of_lt (by decide : 3<4), Nat.mul_zero] using h

theorem half_two (t : ℕ) (ht : Even t) :
    (5*t+2).choose ((5*t+2)/2) ≡ 2 * (5*t).choose ((5*t)/2) [MOD 5] := by
  obtain ⟨u, hu⟩ := ht
  have htop : 5*t+2 = 5*(2*u)+2 := by omega
  have hhalf : (5*t+2)/2 = 5*u+1 := by omega
  have htop0 : 5*t = 10*u := by omega
  have hhalf0 : (5*t)/2 = 5*u := by omega
  rw [hhalf, hhalf0, htop, htop0]
  have h := choose_digit (2*u) u 2 1 (by decide) (by decide)
  have h0 := central_zero u
  have h' : (5*(2*u)+2).choose (5*u+1) ≡ 2*(2*u).choose u [MOD 5] := by
    simpa [Nat.mul_comm] using h
  exact h'.trans ((Nat.ModEq.refl 2).mul h0.symm)

end SunFive


/- The coefficient expansion is adapted from @perturbedmuffin's registered
A329107.R1 proof of five_pow_dvd_T. Here its unique term of least possible
five-adic order also identifies the normalized residue. -/
namespace SunFive
open Polynomial Finset OMA.S_oeis_a329107

private theorem expansion_term (k i : ℕ) :
    (X^2 : ℤ[X])^i*(C 5*(X-1))^(k-i)*((k.choose i : ℕ):ℤ[X]) =
      X^(2*i)*(C ((5:ℤ)^(k-i))*((X-1)^(k-i)*((k.choose i : ℕ):ℤ[X]))) := by
  rw [mul_pow,C_pow]
  ring

/-- After dividing T_(2l) by 5^l, the residue is the central binomial term. -/
theorem even_remainder (l : ℕ) :
    (5:ℤ)^(l+1) ∣ T (2*l) 5 (-5)-5^l*(-1)^l*((2*l).choose l : ℤ) := by
  classical
  let g (i : ℕ) : ℤ :=
    ((X^2 : ℤ[X])^i*(C 5*(X-1))^(2*l-i)*(((2*l).choose i : ℕ):ℤ[X])).coeff (2*l)
  have hexpand : T (2*l) 5 (-5)=∑ i ∈ range (2*l+1), g i := by
    unfold T
    rw [show (X^2+C (5:ℤ)*X+C (-5))=X^2+C 5*(X-1) by rw [map_neg]; ring,
      add_pow,finsetSum_coeff]
  have hgl : g l=5^l*(-1)^l*((2*l).choose l : ℤ) := by
    dsimp [g]
    rw [expansion_term]
    simp [show 2*l-l=l by omega,coeff_X_pow_mul',coeff_zero_eq_eval_zero]
    ring
  have heq : T (2*l) 5 (-5)-5^l*(-1)^l*((2*l).choose l : ℤ) =
      ∑ i ∈ range (2*l+1), (g i-if i=l then 5^l*(-1)^l*((2*l).choose l : ℤ) else 0) := by
    rw [sum_sub_distrib,hexpand]
    simp [show l<2*l+1 by omega]
  rw [heq]
  apply Finset.dvd_sum
  intro i _
  by_cases he : i=l
  · rw [if_pos he,he,hgl,sub_self]
    exact dvd_zero _
  · rw [if_neg he,sub_zero]
    dsimp [g]
    rw [expansion_term,coeff_X_pow_mul',coeff_C_mul]
    split_ifs with hi
    · exact Dvd.dvd.mul_right (pow_dvd_pow 5 (by omega)) _
    · exact dvd_zero _

/-- The odd normalized square retains an extra factor of five. -/
theorem normalized_odd (l : ℕ) :
    ((T (2*l+1) 5 (-5)^2 / (5:ℤ)^(2*l+1) : ℤ):ZMod 5)=0 := by
  have hh := OMA.R_oeis_a329107_R1.five_pow_dvd_T (2*l+1)
  rw [show (2*l+1)-(2*l+1)/2=l+1 by omega] at hh
  obtain ⟨q,hq⟩ := hh
  have ht : T (2*l+1) 5 (-5)^2 = (5:ℤ)^(2*l+1)*(5*q^2) := by
    rw [hq,mul_pow,← pow_mul,show (l+1)*2=(2*l+1)+1 by omega,pow_succ]
    ring
  rw [ht,Int.mul_ediv_cancel_left _ (by positivity)]
  push_cast
  rw [show (5:ZMod 5)=0 by decide,zero_mul]

/-- The even normalized square is a central binomial square modulo five. -/
theorem normalized_even (l : ℕ) :
    ((T (2*l) 5 (-5)^2 / (5:ℤ)^(2*l) : ℤ):ZMod 5)=((2*l).choose l : ZMod 5)^2 := by
  obtain ⟨q,hq⟩ := even_remainder l
  have he : T (2*l) 5 (-5)=(5:ℤ)^l*((-1)^l*((2*l).choose l : ℤ)+5*q) := by
    rw [pow_succ] at hq
    linear_combination hq
  have ht : T (2*l) 5 (-5)^2=(5:ℤ)^(2*l)*((-1)^l*((2*l).choose l : ℤ)+5*q)^2 := by
    rw [he,mul_pow,← pow_mul,Nat.mul_comm l 2]
  rw [ht,Int.mul_ediv_cancel_left _ (by positivity)]
  push_cast
  have hs : ((-1:ZMod 5)^l)^2=1 := by
    rw [← pow_mul,Nat.mul_comm l 2,pow_mul]
    norm_num
  rw [show (5:ZMod 5)=0 by decide,zero_mul,add_zero,mul_pow,hs,one_mul]

end SunFive


/-! The first generalized trinomial factor in characteristic five. -/
open Polynomial OMA.S_oeis_a329107
namespace SunFive

theorem signed_first (k : ℕ) :
    (((-1 : ℤ)^k * T k 8 1 : ℤ) : ZMod 5) = ((2*k).choose k : ZMod 5) := by
  have hquad : (X ^ 2 + C (8 : ZMod 5) * X + C 1 : (ZMod 5)[X]) =
      (X + C (-1)) ^ 2 := by
    have h8 : (8 : ZMod 5) = -2 := by decide
    rw [h8]
    simp only [map_neg, map_ofNat, map_one]
    ring
  have hcoeff : ((T k 8 1 : ℤ) : ZMod 5) =
      (-1) ^ k * ((2*k).choose k : ZMod 5) := by
    let f : ℤ →+* ZMod 5 := Int.castRingHom (ZMod 5)
    change f (((X^2+C 8*X+C 1 : ℤ[X])^k).coeff k) = _
    rw [← coeff_map, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_add,
      Polynomial.map_pow, map_X, Polynomial.map_mul, map_C, map_X, map_C]
    change ((X^2 + C (8 : ZMod 5)*X + C 1 : (ZMod 5)[X])^k).coeff k = _
    rw [hquad, ← pow_mul, coeff_X_add_C_pow, show 2*k-k=k by omega]
  push_cast
  rw [hcoeff, ← mul_assoc, ← mul_pow]
  norm_num
end SunFive


namespace SunFive
open OMA.S_oeis_a329107

section
variable (u : ℕ → ZMod 5)
variable (hu : ∀ k, u k = (((-1:ℤ)^k*T k 8 1*(T k 5 (-5)^2/5^k):ℤ):ZMod 5))
include hu

theorem u_eq (k : ℕ) : u k = ((2*k).choose k : ZMod 5)*
    ((T k 5 (-5)^2/(5:ℤ)^k : ℤ):ZMod 5) := by
  rw [hu,Int.cast_mul,signed_first]

theorem u_odd (k : ℕ) (hk : Odd k) : u k=0 := by
  obtain ⟨l,hl⟩ := hk
  have he : k=2*l+1 := by omega
  rw [u_eq u hu,he,normalized_odd,mul_zero]

theorem u_even (k : ℕ) (hk : Even k) :
    u k = ((2*k).choose k : ZMod 5)*(k.choose (k/2) : ZMod 5)^2 := by
  have he : 2*(k/2)=k := by have hh := Nat.even_iff.mp hk; omega
  have hh := normalized_even (k/2)
  rw [he] at hh
  rw [u_eq u hu,hh]

theorem block_one (t : ℕ) : u (5*t+1)=0 := by
  rcases Nat.even_or_odd t with ht|ht
  · apply u_odd u hu
    apply Nat.odd_iff.mpr
    have hh := Nat.even_iff.mp ht
    omega
  · obtain ⟨a,ha⟩ := ht
    have hk : Even (5*t+1) := Nat.even_iff.mpr (by omega)
    have htop : 5*t+1=5*(2*a+1)+1 := by omega
    have hbot : (5*t+1)/2=5*a+3 := by omega
    have hc : ((5*t+1).choose ((5*t+1)/2) : ZMod 5)=0 := by
      rw [hbot,htop]
      have hh := choose_digit_cast (2*a+1) a 1 3 (by decide) (by decide)
      simpa only [Nat.choose_eq_zero_of_lt (by decide : 1<3),Nat.cast_zero,mul_zero] using hh
    rw [u_even u hu _ hk,hc,zero_pow (by decide : 2≠0),mul_zero]

theorem block_three (t : ℕ) : u (5*t+3)=0 := by
  have hc : ((2*(5*t+3)).choose (5*t+3) : ZMod 5)=0 := by
    have he : 2*(5*t+3)=5*(2*t+1)+1 := by omega
    rw [he]
    have hh := choose_digit_cast (2*t+1) t 1 3 (by decide) (by decide)
    simpa only [Nat.choose_eq_zero_of_lt (by decide : 1<3),Nat.cast_zero,mul_zero] using hh
  rw [u_eq u hu,hc,zero_mul]

theorem block_four (t : ℕ) : u (5*t+4)=0 := by
  have hc : ((2*(5*t+4)).choose (5*t+4) : ZMod 5)=0 := by
    have he : 2*(5*t+4)=10*t+8 := by omega
    rw [he]
    exact_mod_cast (ZMod.natCast_eq_natCast_iff _ _ _).mpr (central_four t)
  rw [u_eq u hu,hc,zero_mul]

theorem block_pair (t : ℕ) : u (5*t)+u (5*t+2)=0 := by
  rcases Nat.even_or_odd t with ht|ht
  · have h0 : Even (5*t) := ht.mul_left 5
    have h2 : Even (5*t+2) := Nat.even_iff.mpr (by have hh := Nat.even_iff.mp ht; omega)
    have hc0 : ((2*(5*t)).choose (5*t) : ZMod 5)=((2*t).choose t : ZMod 5) := by
      have he : 2*(5*t)=10*t := by omega
      rw [he]
      exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr (central_zero t)
    have hc2 : ((2*(5*t+2)).choose (5*t+2) : ZMod 5)=((2*t).choose t : ZMod 5) := by
      have he : 2*(5*t+2)=10*t+4 := by omega
      rw [he]
      exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr (central_two t)
    have hh : ((5*t+2).choose ((5*t+2)/2) : ZMod 5)=
        2*((5*t).choose ((5*t)/2) : ZMod 5) := by
      have hh := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (half_two t ht)
      simpa only [Nat.cast_mul,Nat.cast_ofNat] using hh
    rw [u_even u hu _ h0,u_even u hu _ h2,hc0,hc2,hh]
    calc
      _ = (1+(2:ZMod 5)^2)*
          (((2*t).choose t : ZMod 5)*((5*t).choose ((5*t)/2) : ZMod 5)^2) := by ring
      _ = 0 := by rw [show 1+(2:ZMod 5)^2=0 by decide,zero_mul]
  · have h0 : Odd (5*t) := (by decide : Odd 5).mul ht
    have h2 : Odd (5*t+2) := Nat.odd_iff.mpr (by have hh := Nat.odd_iff.mp ht; omega)
    rw [u_odd u hu _ h0,u_odd u hu _ h2,add_zero]

theorem block_sum (t : ℕ) : ∑ i ∈ Finset.range 5, u (5*t+i)=0 := by
  simpa only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.add_zero,zero_add,
    block_one u hu,block_three u hu,block_four u hu,add_zero] using block_pair u hu t

end
end SunFive


/-! Passing a complete-block congruence to the integer numerator. -/
open Finset OMA.S_oeis_a329107
namespace SunFive

theorem sum_blocks {R : Type*} [AddCommMonoid R] (u : ℕ → R)
    (h : ∀ t, ∑ i ∈ range 5, u (5*t+i) = 0) (t : ℕ) :
    ∑ k ∈ range (5*t), u k = 0 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.mul_succ, sum_range_add, ih, h, zero_add]

theorem five_dvd_from_blocks (u : ℕ → ZMod 5)
    (hu : ∀ k, u k = (((-1 : ℤ)^k * T k 8 1 * (T k 5 (-5)^2/5^k) : ℤ) : ZMod 5))
    (h : ∀ t, ∑ i ∈ range 5, u (5*t+i) = 0) (n : ℕ) (hn : 5 ∣ n) :
    (5 : ℤ) ∣ (∑ k ∈ range n, (840 * (k : ℤ) + 197) * (-1 : ℤ)^k * 486^(n-1-k) * T k 8 1 * (T k 5 (-5)^2 / 5^k)) := by
  rcases hn with ⟨t, rfl⟩
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp
  rw [Int.cast_sum]
  calc
    _ = ∑ k ∈ range (5*t), (2 : ZMod 5) * u k := by
      apply sum_congr rfl
      intro k _
      rw [hu]
      push_cast
      have h840 : (840 : ZMod 5) = 0 := by decide
      have h197 : (197 : ZMod 5) = 2 := by decide
      have h486 : (486 : ZMod 5) = 1 := by decide
      rw [h840, h197, h486]
      simp only [zero_mul, zero_add, one_pow, mul_one]
      ring
    _ = 0 := by rw [← mul_sum, sum_blocks u h t, mul_zero]

theorem five_dvd_normalized (n : ℕ) (hn : 5 ∣ n) :
    (5 : ℤ) ∣ (∑ k ∈ range n, (840 * (k : ℤ) + 197) * (-1 : ℤ)^k * 486^(n-1-k) * T k 8 1 * (T k 5 (-5)^2 / 5^k)) := by
  let u : ℕ → ZMod 5 := fun k => (((-1:ℤ)^k*T k 8 1*(T k 5 (-5)^2/5^k):ℤ):ZMod 5)
  exact five_dvd_from_blocks u (fun _ => rfl) (block_sum u (fun _ => rfl)) n hn

end SunFive

open Polynomial
namespace SunTrinomial

lemma coeff_expansion_mul {R : Type*} [CommSemiring R] (p a r : ℕ)
    (hp : 0 < p) (hr : r < p) (f g : R[X]) (hg : g.natDegree ≤ 2*r) :
    (expand R p f * g).coeff (p*a+r) = f.coeff a * g.coeff r := by
  classical
  rw [coeff_mul, Finset.sum_eq_single (p*a,r)]
  · rw [coeff_expand_mul' hp]
  · rintro ⟨i,j⟩ hij hne
    have heq : i+j = p*a+r := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    rw [coeff_expand hp]
    split_ifs with hdvd
    · by_cases hj : g.coeff j = 0
      · simp [hj]
      have hjbound : j ≤ 2*r := (le_natDegree_of_ne_zero hj).trans hg
      have hjmod : j%p = r := by
        have h := congrArg (fun n : ℕ => n%p) heq
        simpa [Nat.add_mod, Nat.mod_eq_zero_of_dvd hdvd, Nat.mod_eq_of_lt hr] using h
      have hjr : j=r := by
        by_cases hjp : j < p
        · simpa [Nat.mod_eq_of_lt hjp] using hjmod
        · have hge : p ≤ j := by omega
          rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega : j-p<p)] at hjmod
          omega
      apply (hne ?_).elim
      exact Prod.ext (by omega) hjr
    · simp
  · intro h
    exact (h (Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl)).elim

/-- Generalized central trinomial coefficients satisfy single-digit Lucas congruences. -/
theorem digit_lucas (p : ℕ) (hp : p.Prime) (a r : ℕ) (hr : r<p)
    (b c : ZMod p) :
    ((X^2+C b*X+C c : (ZMod p)[X])^(p*a+r)).coeff (p*a+r) =
      ((X^2+C b*X+C c : (ZMod p)[X])^a).coeff a *
      ((X^2+C b*X+C c : (ZMod p)[X])^r).coeff r := by
  let : Fact p.Prime := ⟨hp⟩
  let F : (ZMod p)[X] := X^2+C b*X+C c
  have hfrob (f : (ZMod p)[X]) : expand (ZMod p) p f = f^p := by
    rw [← map_frobenius_expand p f]
    ext i
    simp
  have hF : F.natDegree ≤ 2 := by
    dsimp [F]
    compute_degree
  have hFr : (F^r).natDegree ≤ 2*r := by
    exact natDegree_pow_le.trans ((Nat.mul_le_mul_left r hF).trans_eq (Nat.mul_comm r 2))
  change (F^(p*a+r)).coeff (p*a+r) = (F^a).coeff a * (F^r).coeff r
  rw [pow_add, Nat.mul_comm p a, pow_mul, ← hfrob]
  simpa only [Nat.mul_comm a p] using coeff_expansion_mul p a r hp.pos hr (F^a) (F^r) hFr

/-- Integer-coefficient version of the digit congruence, expressed in the residue field. -/
theorem digit_lucas_int (p : ℕ) (hp : p.Prime) (a r : ℕ) (hr : r<p)
    (b c : ℤ) :
    ((((X^2+C b*X+C c : ℤ[X])^(p*a+r)).coeff (p*a+r) : ℤ) : ZMod p) =
      ((((X^2+C b*X+C c : ℤ[X])^a).coeff a : ℤ) : ZMod p) *
      ((((X^2+C b*X+C c : ℤ[X])^r).coeff r : ℤ) : ZMod p) := by
  have hcast (k i : ℕ) :
      ((((X^2+C b*X+C c : ℤ[X])^k).coeff i : ℤ) : ZMod p) =
        ((X^2+C (b : ZMod p)*X+C (c : ZMod p))^k).coeff i := by
    change (Int.castRingHom (ZMod p)) (((X^2+C b*X+C c : ℤ[X])^k).coeff i) = _
    rw [← coeff_map]
    simp
  rw [hcast, hcast, hcast]
  exact digit_lucas p hp a r hr (b : ZMod p) (c : ZMod p)

end SunTrinomial

namespace SunTrinomial
open OMA.S_oeis_a329107

 theorem T_digit (p : ℕ) (hp : p.Prime) (a r : ℕ) (hr : r<p) (b c : ℤ) :
    (T (p*a+r) b c : ZMod p) = (T a b c : ZMod p) * (T r b c : ZMod p) :=
  digit_lucas_int p hp a r hr b c

/-- Sun's signed product inherits the digit multiplicativity of its trinomial factors. -/
theorem summand_digit (p : ℕ) (hp : p.Prime) (a r : ℕ) (hr : r<p) :
    (-1 : ZMod p)^(p*a+r) * (T (p*a+r) 8 1 : ZMod p) *
        (T (p*a+r) 5 (-5) : ZMod p)^2 =
      ((-1 : ZMod p)^a * (T a 8 1 : ZMod p) * (T a 5 (-5) : ZMod p)^2) *
      ((-1 : ZMod p)^r * (T r 8 1 : ZMod p) * (T r 5 (-5) : ZMod p)^2) := by
  let : Fact p.Prime := ⟨hp⟩
  have hs : (-1 : ZMod p)^(p*a+r) = (-1 : ZMod p)^a * (-1 : ZMod p)^r := by
    rw [pow_add, pow_mul, ZMod.pow_card]
  rw [hs, T_digit p hp a r hr 8 1, T_digit p hp a r hr 5 (-5)]
  ring

end SunTrinomial

namespace SunTrinomial
open Finset

/-- Break a finite interval into consecutive equal-length blocks. -/
theorem sum_blocks {R : Type*} [AddCommMonoid R] (g : ℕ → R) (p t : ℕ) :
    (∑ k ∈ range (p*t),g k) = ∑ i ∈ range t, ∑ r ∈ range p,g (p*i+r) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.mul_succ,sum_range_add,ih,sum_range_succ]

/-- A digit-Lucas sequence has a factorized weighted sum over complete blocks.
No inverse is used; in particular the identity includes C=0. -/
theorem weighted_blocks (p : ℕ) (hp : p.Prime) (C A B : ZMod p)
    (f : ℕ → ZMod p)
    (hf : ∀ a r : ℕ, r<p → f (p*a+r)=f a*f r) (t : ℕ) :
    (∑ k ∈ range (p*t), (A*(k:ZMod p)+B)*C^(p*t-1-k)*f k) =
      (∑ i ∈ range t,C^(t-1-i)*f i) *
        ∑ r ∈ range p,(A*(r:ZMod p)+B)*C^(p-1-r)*f r := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hFrob : C^p=C := ZMod.pow_card C
  rw [sum_blocks,sum_mul]
  apply sum_congr rfl
  intro i hi
  have hit : i<t := mem_range.mp hi
  rw [mul_sum]
  apply sum_congr rfl
  intro r hr
  have hrp : r<p := mem_range.mp hr
  have hexp : p*t-1-(p*i+r)=p*(t-1-i)+(p-1-r) := by
    have hsplit : t=(t-1-i)+i+1 := by omega
    have hmul : p*t=p*(t-1-i)+p*i+p := by
      conv_lhs => rw [hsplit]
      ring
    rw [hmul]
    omega
  have hweight : A*((p*i+r:ℕ):ZMod p)+B=A*(r:ZMod p)+B := by
    simp
  rw [hexp,pow_add,pow_mul,hFrob,hf i r hrp,hweight]
  ring

end SunTrinomial

/-! The prime-index congruence implies its first digit at all multiples of that prime. -/
namespace SunTrinomial
open Finset OMA.S_oeis_a329107

theorem prime_transfer (S : ℕ → ℤ)
    (hS : ∀ n, S n = ∑ k ∈ range n, (840*(k:ℤ)+197)*(-1:ℤ)^k*486^(n-1-k)*
      T k 8 1*(T k 5 (-5)^2/5^k))
    (p : ℕ) (hp : p.Prime) (hp5 : p ≠ 5) (hbase : (p : ℤ) ∣ S p)
    (n : ℕ) (hn : p ∣ n) : (p : ℤ) ∣ S n := by
  let : Fact p.Prime := ⟨hp⟩
  let f (k : ℕ) : ZMod p := (-1 : ZMod p)^k * (T k 8 1 : ZMod p) * (T k 5 (-5) : ZMod p)^2
  let raw (n : ℕ) : ℤ := ∑ k ∈ range n, (840*(k:ℤ)+197)*(-1:ℤ)^k*2430^(n-1-k)*
    T k 8 1*T k 5 (-5)^2
  have scale (m : ℕ) : raw m = 5^(m-1)*S m := by
    rw [hS]
    simpa [raw] using OMA.R_oeis_a329107_R1.numerator_eq m
  have cast_raw (m : ℕ) : ((raw m : ℤ) : ZMod p) =
      ∑ k ∈ range m, (840*(k:ZMod p)+197)*2430^(m-1-k)*f k := by
    dsimp [raw,f]
    push_cast
    apply sum_congr rfl
    intro k _
    ring
  rcases hn with ⟨t,rfl⟩
  have hzero := (ZMod.intCast_zmod_eq_zero_iff_dvd (S p) p).mpr hbase
  have raw_zero : ((raw p : ℤ) : ZMod p) = 0 := by rw [scale,Int.cast_mul,hzero,mul_zero]
  have hblock := weighted_blocks p hp (2430 : ZMod p) 840 197 f (summand_digit p hp) t
  rw [← cast_raw, ← cast_raw, raw_zero, mul_zero] at hblock
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
  rw [scale, Int.cast_mul] at hblock
  have hfive : (5 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 5 := (ZMod.natCast_eq_zero_iff 5 p).mp (by simpa using h)
    exact hp5 ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp hd)
  exact (mul_eq_zero.mp hblock).resolve_left (by push_cast; exact pow_ne_zero _ hfive)

end SunTrinomial

/-! Reconstruct integer divisibility from prime bases and prime-power lifting. -/
namespace SunTrinomial

lemma reconstruct_divisibility (S : ℕ → ℤ)
    (base : ∀ n : ℕ, 1 ≤ n → ∀ p : ℕ, p.Prime → p∣n → (p:ℤ)∣S n)
    (lift : ∀ n p a : ℕ, 1 ≤ n → p.Prime → 1 ≤ a → p^(a+1)∣n →
      (p:ℤ)^a∣S n → (p:ℤ)^(a+1)∣S n) :
    ∀ n : ℕ, 1 ≤ n → (n:ℤ)∣S n := by
  intro n hn
  have all_powers (p : ℕ) (hp : p.Prime) :
      ∀ a : ℕ, p^a∣n → (p:ℤ)^a∣S n := by
    intro a
    induction a with
    | zero => simp
    | succ a ih =>
      intro hdiv
      by_cases ha : a=0
      · subst a
        simpa only [zero_add,pow_one] using base n hn p hp (by simpa using hdiv)
      · exact lift n p a hn hp (by omega) hdiv
          (ih ((pow_dvd_pow p (Nat.le_succ a)).trans hdiv))
  apply Int.dvd_natAbs.mp
  apply Int.natCast_dvd_natCast.mpr
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p a hp hdiv
  have h := Int.dvd_natAbs.mpr (all_powers p hp a hdiv)
  exact_mod_cast h

end SunTrinomial

/-! The two small-prime bases for the normalized registered A329107 sum. -/
namespace SunTrinomial
open Polynomial OMA.S_oeis_a329107

lemma trinomial_zero (b c : ℤ) : T 0 b c=1 := by simp [T]

lemma trinomial_one (b c : ℤ) : T 1 b c=b := by
  simp only [T,pow_one,coeff_add,coeff_X_pow,coeff_C_mul_X,coeff_C]
  norm_num

lemma trinomial_two (b c : ℤ) : T 2 b c=b^2+2*c := by
  have h : (X^2+C b*X+C c : ℤ[X])^2 =
      X^4+C (2*b)*X^3+C (b^2+2*c)*X^2+C (2*b*c)*X+C (c^2) := by
    simp only [map_add,map_mul,map_pow,map_ofNat]
    ring
  unfold T
  rw [h]
  simp only [coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_X_pow,coeff_C]
  norm_num

lemma normalized_prime_two : (2 : ℤ) ∣ ∑ k ∈ Finset.range 2,
    (840*k+197)*(-1:ℤ)^k*486^(2-1-k)*T k 8 1*(T k 5 (-5)^2/5^k) := by
  norm_num [Finset.sum_range_succ,trinomial_zero,trinomial_one,trinomial_two]

lemma normalized_prime_three : (3 : ℤ) ∣ ∑ k ∈ Finset.range 3,
    (840*k+197)*(-1:ℤ)^k*486^(3-1-k)*T k 8 1*(T k 5 (-5)^2/5^k) := by
  norm_num [Finset.sum_range_succ,trinomial_zero,trinomial_one,trinomial_two]

lemma normalized_small_prime (p : ℕ) (hp : p=2 ∨ p=3) :
    (p : ℤ) ∣ ∑ k ∈ Finset.range p,
      (840*k+197)*(-1:ℤ)^k*486^(p-1-k)*T k 8 1*(T k 5 (-5)^2/5^k) := by
  rcases hp with rfl | rfl
  · exact normalized_prime_two
  · exact normalized_prime_three

end SunTrinomial

namespace OMA.R_oeis_a329107_R1_H1_R2
open Finset OMA.S_oeis_a329107

/-- The prime-index congruence at the remaining primes. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 7 ≤ p →
  (p:ℤ) ∣ ∑ k ∈ range p, (840*(k:ℤ)+197)*(-1:ℤ)^k*486^(p-1-k)*
    T k 8 1*(T k 5 (-5)^2/5^k)

/-- Lift a known factor at a fixed index through the higher powers of a prime dividing it. -/
def H2 : Prop :=
  let S (n : ℕ) : ℤ := ∑ k ∈ range n, (840*(k:ℤ)+197)*(-1:ℤ)^k*486^(n-1-k)*
    T k 8 1*(T k 5 (-5)^2/5^k)
  ∀ n p a : ℕ, 1 ≤ n → p.Prime → 1 ≤ a → p^(a+1)∣n →
    (p:ℤ)^a∣S n → (p:ℤ)^(a+1)∣S n

theorem main : H1 → H2 → OMA.R_oeis_a329107_R1.H1 := by
  intro h1 h2
  let S (n : ℕ) : ℤ := ∑ k ∈ range n, (840*(k:ℤ)+197)*(-1:ℤ)^k*486^(n-1-k)*
    T k 8 1*(T k 5 (-5)^2/5^k)
  apply SunTrinomial.reconstruct_divisibility S _ h2
  intro n _ p hp hpn
  by_cases hp5 : p=5
  · subst p
    exact SunFive.five_dvd_normalized n hpn
  apply SunTrinomial.prime_transfer S (fun _ => rfl) p hp hp5 _ n hpn
  by_cases hp7 : 7 ≤ p
  · exact h1 p hp hp7
  · have hsmall : p=2 ∨ p=3 := by
      have := hp.two_le
      have h4 : p≠4 := by rintro rfl; norm_num at hp
      have h6 : p≠6 := by rintro rfl; norm_num at hp
      omega
    exact SunTrinomial.normalized_small_prime p hsmall
end OMA.R_oeis_a329107_R1_H1_R2
