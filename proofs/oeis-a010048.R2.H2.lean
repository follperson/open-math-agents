import OMAReductions.R_oeis_a010048_R2
import Mathlib

/-!
# The finite even-degree branch of Stephan's Fibonomial conjecture

Ralf Stephan proposed the ordinary positive-row conjecture (OEIS A010048).
Formal statement: @sntntHb. Parent reduction: @hafidh561, PR #132235.
@PEIWEIWU-AYS supplied the nine public prime witnesses 5,19,5,23,79,13,5,367,13
in note #943941 on the H2 board. Earlier quartic work: @BulletproofXXII.
https://lefttosolve.com/p/oeis-a010048.R2.H2

@follperson with OpenAI Codex (gpt-6.2-astra) supplied the exact coefficient
bridges, modular remainder and Bezout certificates, finite-field factor-degree
criterion, rational transfer, and complete kernel verification below.
Only degrees 4,6,...,20 are asserted here; the unbounded conjecture is unchanged.
-/



/-! Exact coefficient bridges for the finite even Fibonomial rows.
The natural quotients in the registered definition are evaluated unchanged. -/
namespace FibonomialFinite
open Polynomial OMA.S_oeis_a010048

noncomputable def poly : List ℤ → ℤ[X]
  | [] => 0
  | a::as => C a + X*poly as

lemma poly_monic_append_one (as : List ℤ) : (poly (as++[1])).Monic := by
  induction as with
  | nil => simp [poly]
  | cons a as ih =>
    change (C a + X*poly (as++[1])).Monic
    apply (monic_X.mul ih).add_of_right
    apply lt_of_le_of_lt degree_C_le
    apply natDegree_pos_iff_degree_pos.mp
    rw [natDegree_X_mul ih.ne_zero]
    omega

lemma poly_monic_of_last (as : List ℤ) (h : as.getLast? = some 1) : (poly as).Monic := by
  have he : as.dropLast++[1] = as := List.dropLast_append_getLast? 1 (by simp [h])
  rw [← he]
  exact poly_monic_append_one _

lemma poly_natDegree_append_one (as : List ℤ) : (poly (as++[1])).natDegree = as.length := by
  induction as with
  | nil => simp [poly]
  | cons a as ih =>
    change (C a+X*poly (as++[1])).natDegree = as.length+1
    rw [natDegree_C_add, natDegree_X_mul (poly_monic_append_one as).ne_zero, ih]

lemma poly_natDegree_of_last (as : List ℤ) (h : as.getLast? = some 1) :
    (poly as).natDegree = as.length-1 := by
  have he : as.dropLast++[1] = as := List.dropLast_append_getLast? 1 (by simp [h])
  rw [← he, poly_natDegree_append_one]
  simp

def coeffs4 : List ℤ := [1,3,6,3,1]

theorem monic4 : (poly coeffs4).Monic := poly_monic_of_last _ (by decide +kernel)

theorem degree4 : (poly coeffs4).natDegree = 4 := by
  rw [poly_natDegree_of_last _ (by decide +kernel)]
  rfl

theorem source4 : fibPoly 4 = (poly coeffs4).map (Int.castRingHom ℚ) := by
  norm_num [fibPoly, fibonomial, coeffs4, poly, Finset.sum_range_succ, Finset.prod_range_succ]
  ring

def coeffs6 : List ℤ := [1,8,40,60,40,8,1]

theorem monic6 : (poly coeffs6).Monic := poly_monic_of_last _ (by decide +kernel)

theorem degree6 : (poly coeffs6).natDegree = 6 := by
  rw [poly_natDegree_of_last _ (by decide +kernel)]
  rfl

theorem source6 : fibPoly 6 = (poly coeffs6).map (Int.castRingHom ℚ) := by
  norm_num [fibPoly, fibonomial, coeffs6, poly, Finset.sum_range_succ, Finset.prod_range_succ]
  ring

def coeffs8 : List ℤ := [1,21,273,1092,1820,1092,273,21,1]

theorem monic8 : (poly coeffs8).Monic := poly_monic_of_last _ (by decide +kernel)

theorem degree8 : (poly coeffs8).natDegree = 8 := by
  rw [poly_natDegree_of_last _ (by decide +kernel)]
  rfl

theorem source8 : fibPoly 8 = (poly coeffs8).map (Int.castRingHom ℚ) := by
  norm_num [fibPoly, fibonomial, coeffs8, poly, Finset.sum_range_succ, Finset.prod_range_succ]
  ring

def coeffs10 : List ℤ := [1,55,1870,19635,85085,136136,85085,19635,1870,55,1]

theorem monic10 : (poly coeffs10).Monic := poly_monic_of_last _ (by decide +kernel)

theorem degree10 : (poly coeffs10).natDegree = 10 := by
  rw [poly_natDegree_of_last _ (by decide +kernel)]
  rfl

theorem source10 : fibPoly 10 = (poly coeffs10).map (Int.castRingHom ℚ) := by
  norm_num [fibPoly, fibonomial, coeffs10, poly, Finset.sum_range_succ, Finset.prod_range_succ]
  ring

def coeffs12 : List ℤ := [1,144,12816,352440,3994320,16776144,27261234,16776144,3994320,352440,12816,144,1]

theorem monic12 : (poly coeffs12).Monic := poly_monic_of_last _ (by decide +kernel)

theorem degree12 : (poly coeffs12).natDegree = 12 := by
  rw [poly_natDegree_of_last _ (by decide +kernel)]
  rfl

theorem source12 : fibPoly 12 = (poly coeffs12).map (Int.castRingHom ℚ) := by
  norm_num [fibPoly, fibonomial, coeffs12, poly, Finset.sum_range_succ, Finset.prod_range_succ]
  ring

def coeffs14 : List ℤ := [1,377,87841,6324552,187628376,2063912136,8771626578,14169550626,8771626578,2063912136,187628376,6324552,87841,377,1]

theorem monic14 : (poly coeffs14).Monic := poly_monic_of_last _ (by decide +kernel)

theorem degree14 : (poly coeffs14).natDegree = 14 := by
  rw [poly_natDegree_of_last _ (by decide +kernel)]
  rfl

theorem source14 : fibPoly 14 = (poly coeffs14).map (Int.castRingHom ℚ) := by
  norm_num [fibPoly, fibonomial, coeffs14, poly, Finset.sum_range_succ, Finset.prod_range_succ]
  ring

def coeffs16 : List ℤ := [1,987,602070,113490195,8814405145,253854868176,2824135408458,11948265189630,19344810307020,11948265189630,2824135408458,253854868176,8814405145,113490195,602070,987,1]

theorem monic16 : (poly coeffs16).Monic := poly_monic_of_last _ (by decide +kernel)

theorem degree16 : (poly coeffs16).natDegree = 16 := by
  rw [poly_natDegree_of_last _ (by decide +kernel)]
  rfl

theorem source16 : fibPoly 16 = (poly coeffs16).map (Int.castRingHom ℚ) := by
  norm_num [fibPoly, fibonomial, coeffs16, poly, Finset.sum_range_succ, Finset.prod_range_succ]
  ring

def coeffs18 : List ℤ := [1,2584,4126648,2036500788,414088493560,31222272414424,909348684070099,10072785423545712,42689423937884208,69056421075989160,42689423937884208,10072785423545712,909348684070099,31222272414424,414088493560,2036500788,4126648,2584,1]

theorem monic18 : (poly coeffs18).Monic := poly_monic_of_last _ (by decide +kernel)

theorem degree18 : (poly coeffs18).natDegree = 18 := by
  rw [poly_natDegree_of_last _ (by decide +kernel)]
  rfl

theorem source18 : fibPoly 18 = (poly coeffs18).map (Int.castRingHom ℚ) := by
  norm_num [fibPoly, fibonomial, coeffs18, poly, Finset.sum_range_succ, Finset.prod_range_succ]
  ring

def coeffs20 : List ℤ := [1,6765,28284465,36543528780,19453338487220,3840089017377228,292806787575013635,8491396839675395415,94214069697350815795,399024295188779925720,645693859487298425256,399024295188779925720,94214069697350815795,8491396839675395415,292806787575013635,3840089017377228,19453338487220,36543528780,28284465,6765,1]

theorem monic20 : (poly coeffs20).Monic := poly_monic_of_last _ (by decide +kernel)

theorem degree20 : (poly coeffs20).natDegree = 20 := by
  rw [poly_natDegree_of_last _ (by decide +kernel)]
  rfl

theorem source20 : fibPoly 20 = (poly coeffs20).map (Int.castRingHom ℚ) := by
  norm_num [fibPoly, fibonomial, coeffs20, poly, Finset.sum_range_succ, Finset.prod_range_succ]
  ring

end FibonomialFinite

namespace FibonomialFinite
open Polynomial

theorem irreducible_rat_of_mod (p : ℕ) [Fact p.Prime] (f : ℤ[X]) (hm : f.Monic)
    (hi : Irreducible (f.map (Int.castRingHom (ZMod p)))) :
    Irreducible (f.map (Int.castRingHom ℚ)) := by
  apply (hm.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp
  exact Polynomial.Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod p)) f hm hi
end FibonomialFinite


/-!
Kernel-checked Bézout and polynomial-division certificates over ZMod.
All executable computations use Nat coefficient lists and modular arithmetic;
the noncomputable Polynomial representation appears only in semantic theorems.
The Python generator is untrusted: every supplied identity is checked again by
Lean's kernel. Written by @follperson with OpenAI Codex gpt-6.2-astra.
-/

namespace FiniteFieldEval
open Polynomial

/-- Low-to-high coefficients, with a semantic polynomial target only. -/
noncomputable def ofCoeffs (p : ℕ) : List ℕ → Polynomial (ZMod p)
  | [] => 0
  | a::as => C (a : ZMod p) + X * ofCoeffs p as

def addCoeffs (p : ℕ) : List ℕ → List ℕ → List ℕ
  | [], bs => bs
  | as, [] => as
  | a::as, b::bs => (a+b)%p :: addCoeffs p as bs

def scaleCoeffs (p a : ℕ) (bs : List ℕ) : List ℕ := bs.map (fun b => (a*b)%p)

def mulCoeffs (p : ℕ) : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | a::as, bs => addCoeffs p (scaleCoeffs p a bs) (0 :: mulCoeffs p as bs)

def zeroCheck (p : ℕ) (as : List ℕ) : Bool := as.all (fun a => a%p == 0)

def oneCheck (p : ℕ) : List ℕ → Bool
  | [] => false
  | a::as => (a%p == 1%p) && zeroCheck p as

def bezoutCheck (p : ℕ) (F G A B : List ℕ) : Bool :=
  oneCheck p (addCoeffs p (mulCoeffs p A F) (mulCoeffs p B G))

theorem ofCoeffs_add (p : ℕ) (as bs : List ℕ) :
    ofCoeffs p (addCoeffs p as bs) = ofCoeffs p as + ofCoeffs p bs := by
  induction as generalizing bs with
  | nil => simp [addCoeffs,ofCoeffs]
  | cons a as ih =>
    cases bs with
    | nil => simp [addCoeffs,ofCoeffs]
    | cons b bs =>
      simp only [addCoeffs,ofCoeffs,ZMod.natCast_mod,Nat.cast_add,map_add,ih]
      ring

theorem ofCoeffs_scale (p a : ℕ) (bs : List ℕ) :
    ofCoeffs p (scaleCoeffs p a bs) = C (a : ZMod p) * ofCoeffs p bs := by
  induction bs with
  | nil => simp [scaleCoeffs,ofCoeffs]
  | cons b bs ih =>
    simp only [scaleCoeffs,List.map_cons,ofCoeffs,ZMod.natCast_mod,Nat.cast_mul,map_mul]
    change _ + X * ofCoeffs p (scaleCoeffs p a bs) = _
    rw [ih]
    ring

theorem ofCoeffs_mul (p : ℕ) (as bs : List ℕ) :
    ofCoeffs p (mulCoeffs p as bs) = ofCoeffs p as * ofCoeffs p bs := by
  induction as with
  | nil => simp [mulCoeffs,ofCoeffs]
  | cons a as ih =>
    rw [mulCoeffs,ofCoeffs_add,ofCoeffs_scale,ofCoeffs,ofCoeffs,ih]
    simp only [Nat.cast_zero,map_zero,zero_add]
    ring

theorem zeroCheck_sound (p : ℕ) (as : List ℕ) (h : zeroCheck p as = true) : ofCoeffs p as = 0 := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [zeroCheck,List.all_cons,Bool.and_eq_true,beq_iff_eq] at h
    have ha : (a : ZMod p)=0 := by
      simpa only [ZMod.natCast_mod,Nat.cast_zero] using congrArg (fun n : ℕ => (n : ZMod p)) h.1
    rw [ofCoeffs,ha,ih h.2]
    simp

theorem oneCheck_sound (p : ℕ) (as : List ℕ) (h : oneCheck p as = true) : ofCoeffs p as = 1 := by
  cases as with
  | nil => simp [oneCheck] at h
  | cons a as =>
    simp only [oneCheck,Bool.and_eq_true,beq_iff_eq] at h
    have ha : (a : ZMod p)=1 := by
      simpa only [ZMod.natCast_mod,Nat.cast_one] using congrArg (fun n : ℕ => (n : ZMod p)) h.1
    rw [ofCoeffs,ha,zeroCheck_sound p as h.2]
    simp

theorem bezoutCheck_sound (p : ℕ) (F G A B : List ℕ) (h : bezoutCheck p F G A B = true) :
    IsCoprime (ofCoeffs p F) (ofCoeffs p G) := by
  refine ⟨ofCoeffs p A,ofCoeffs p B,?_⟩
  have hh := oneCheck_sound p _ h
  simpa only [ofCoeffs_add,ofCoeffs_mul] using hh

def equalCheck (p : ℕ) : List ℕ → List ℕ → Bool
  | [], bs => zeroCheck p bs
  | as, [] => zeroCheck p as
  | a::as, b::bs => (a%p == b%p) && equalCheck p as bs

theorem equalCheck_sound (p : ℕ) (as bs : List ℕ) (h : equalCheck p as bs = true) :
    ofCoeffs p as = ofCoeffs p bs := by
  induction as generalizing bs with
  | nil => exact (zeroCheck_sound p bs h).symm
  | cons a as ih =>
    cases bs with
    | nil => exact zeroCheck_sound p (a::as) h
    | cons b bs =>
      simp only [equalCheck,Bool.and_eq_true,beq_iff_eq] at h
      have hab : (a : ZMod p) = b := by
        simpa only [ZMod.natCast_mod] using congrArg (fun n : ℕ => (n : ZMod p)) h.1
      simp only [ofCoeffs,hab,ih bs h.2]

theorem division_of_check (p : ℕ) (F Q R S : List ℕ)
    (h : equalCheck p (addCoeffs p (mulCoeffs p F Q) R) S = true) :
    ofCoeffs p F ∣ ofCoeffs p S-ofCoeffs p R := by
  refine ⟨ofCoeffs p Q,?_⟩
  have he := equalCheck_sound p _ _ h
  rw [ofCoeffs_add,ofCoeffs_mul] at he
  linear_combination -he

theorem bezout_remainder_sound (p : ℕ) (F R G A B : List ℕ)
    (hbez : bezoutCheck p F G A B = true)
    (hshift : equalCheck p (addCoeffs p G [0,1]) R = true) :
    IsCoprime (ofCoeffs p F) (ofCoeffs p R - X) := by
  have he := equalCheck_sound p _ _ hshift
  rw [ofCoeffs_add] at he
  simp only [ofCoeffs,Nat.cast_zero,Nat.cast_one,map_zero,map_one,mul_zero,add_zero,
    mul_one,zero_add] at he
  rw [← he,add_sub_cancel_right]
  exact bezoutCheck_sound p F G A B hbez

/-- Transfer a small Bézout certificate across a separately proved remainder. -/
theorem coprime_of_remainder {K : Type*} [CommRing K]
    (F R G : Polynomial K) (hrem : F ∣ G-R) (h : IsCoprime F R) : IsCoprime F G := by
  obtain ⟨Q,hQ⟩ := hrem
  obtain ⟨A,B,hAB⟩ := h
  refine ⟨A-B*Q,B,?_⟩
  linear_combination hAB + B*hQ

theorem coprime_frobenius_of_remainder (p N : ℕ) (F R G A B : List ℕ)
    (hrem : ofCoeffs p F ∣ X^N - ofCoeffs p R)
    (hbez : bezoutCheck p F G A B = true)
    (hshift : equalCheck p (addCoeffs p G [0,1]) R = true) :
    IsCoprime (ofCoeffs p F) (X^N-X) := by
  apply coprime_of_remainder _ (ofCoeffs p R-X) _ _
    (bezout_remainder_sound p F R G A B hbez hshift)
  convert hrem using 1; ring

end FiniteFieldEval


namespace FiniteFieldCertificate
open Polynomial

/-- Every irreducible factor of degree d over a finite field divides X^(q^d)-X. -/
theorem divides_frobenius {K : Type} [Field K] [Fintype K] {g : K[X]}
    (hg : Irreducible g) : g ∣ X^(Fintype.card K ^ g.natDegree) - X := by
  simpa only [Nat.card_eq_fintype_card] using
    (hg.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X).mp (dvd_refl g.natDegree)

theorem irreducible_of_checks {K : Type} [Field K] [Fintype K] {f : K[X]}
    (hf : 0 < f.natDegree)
    (checks : ∀ d : ℕ, 0 < d → d ≤ f.natDegree/2 →
      IsCoprime f (X^(Fintype.card K ^ d) - X)) : Irreducible f := by
  have nz : f ≠ 0 := by intro h; simp [h] at hf
  have nu : ¬ IsUnit f := fun h => hf.ne' (natDegree_eq_zero_of_isUnit h)
  apply (irreducible_iff_lt_natDegree_lt nz nu).2
  intro a hm hd had
  have hdeg := Finset.mem_Ioc.mp hd
  have hnu : ¬ IsUnit a := fun h => hdeg.1.ne' (natDegree_eq_zero_of_isUnit h)
  obtain ⟨g,hg,hga⟩ := WfDvdMonoid.exists_irreducible_factor hnu hm.ne_zero
  have test := checks g.natDegree hg.natDegree_pos ((natDegree_le_of_dvd hga hm.ne_zero).trans hdeg.2)
  exact hg.not_isUnit (test.isUnit_of_dvd' (hga.trans had) (divides_frobenius hg))

end FiniteFieldCertificate


namespace FiniteFieldTrace
open Polynomial FiniteFieldEval

abbrev Step := Bool × List ℕ × List ℕ

/-- Each step carries its literal remainder and quotient. -/
def chainCheck (p : ℕ) (F base : List ℕ) (target : ℕ) (output : List ℕ) :
    ℕ → List ℕ → List Step → Bool
  | e, old, [] => (e == target) && equalCheck p old output
  | e, old, (square,result,quotient)::steps =>
      equalCheck p (mulCoeffs p old (if square then old else base))
        (addCoeffs p (mulCoeffs p quotient F) result) &&
      chainCheck p F base target output (if square then 2*e else e+1) result steps

def traceCheck (p : ℕ) (F base : List ℕ) (target : ℕ) (output : List ℕ)
    (steps : List Step) : Bool := chainCheck p F base target output 1 base steps

private theorem chain_sound (p : ℕ) (F base : List ℕ) (target : ℕ) (output : List ℕ)
    (steps : List Step) (e : ℕ) (old : List ℕ)
    (hinv : AdjoinRoot.mk (ofCoeffs p F) (ofCoeffs p old) =
      AdjoinRoot.mk (ofCoeffs p F) (ofCoeffs p base)^e)
    (h : chainCheck p F base target output e old steps=true) :
    AdjoinRoot.mk (ofCoeffs p F) (ofCoeffs p output) =
      AdjoinRoot.mk (ofCoeffs p F) (ofCoeffs p base)^target := by
  induction steps generalizing e old with
  | nil =>
    simp only [chainCheck,Bool.and_eq_true,beq_iff_eq] at h
    have he := equalCheck_sound p _ _ h.2
    rw [← he,hinv,h.1]
  | cons step steps ih =>
    rcases step with ⟨square,result,quotient⟩
    simp only [chainCheck,Bool.and_eq_true] at h
    apply ih (if square then 2*e else e+1) result _ h.2
    have he := equalCheck_sound p _ _ h.1
    rw [ofCoeffs_mul,ofCoeffs_add,ofCoeffs_mul] at he
    have hmk := congrArg (AdjoinRoot.mk (ofCoeffs p F)) he
    simp only [map_mul,map_add,AdjoinRoot.mk_self,mul_zero,zero_add] at hmk
    cases square
    · simpa [hinv,pow_succ] using hmk.symm
    · simpa [hinv,← pow_add,← two_mul] using hmk.symm

theorem traceCheck_sound (p : ℕ) (F base : List ℕ) (target : ℕ) (output : List ℕ)
    (steps : List Step) (h : traceCheck p F base target output steps=true) :
    AdjoinRoot.mk (ofCoeffs p F) (ofCoeffs p output) =
      AdjoinRoot.mk (ofCoeffs p F) (ofCoeffs p base)^target :=
  chain_sound p F base target output steps 1 base (by simp) h

theorem next_step (p k : ℕ) (F base output : List ℕ) (steps : List Step)
    (prev : ofCoeffs p F ∣ X^k-ofCoeffs p base)
    (checked : traceCheck p F base p output steps=true) :
    ofCoeffs p F ∣ X^(k*p)-ofCoeffs p output := by
  apply AdjoinRoot.mk_eq_mk.mp
  have he := AdjoinRoot.mk_eq_mk.mpr prev
  rw [map_pow] at he ⊢
  rw [pow_mul,he]
  exact (traceCheck_sound p F base p output steps checked).symm

end FiniteFieldTrace


namespace FibonomialFinite
open Polynomial FiniteFieldEval

theorem map_poly_of_mod (p : ℕ) (cs : List ℤ) (ns : List ℕ)
    (h : List.Forall₂ (fun (z : ℤ) (n : ℕ) => z % (p : ℤ) = (n : ℤ)) cs ns) :
    (poly cs).map (Int.castRingHom (ZMod p)) = ofCoeffs p ns := by
  induction h with
  | nil => simp [poly,ofCoeffs]
  | @cons a b as bs hab htail ih =>
    simp only [poly,ofCoeffs,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,
      Polynomial.map_X,Int.coe_castRingHom,ih]
    have hc : (a : ZMod p) = (b : ZMod p) := by
      rw [← ZMod.intCast_mod a p,hab]
      simp
    rw [hc]

theorem irreducible_rat_of_checks (p n : ℕ) (hp : p.Prime) (cs : List ℤ) (row : List ℕ)
    (hm : (poly cs).Monic) (hdegree : (poly cs).natDegree=n)
    (hmod : List.Forall₂ (fun (z : ℤ) (a : ℕ) => z%(p:ℤ)=(a:ℤ)) cs row)
    (hn : 0<n)
    (checks : ∀ d : ℕ, 0<d → d≤n/2 → IsCoprime (ofCoeffs p row) (X^(p^d)-X)) :
    Irreducible ((poly cs).map (Int.castRingHom ℚ)) := by
  have : Fact p.Prime := ⟨hp⟩
  have he := map_poly_of_mod p cs row hmod
  have hd : (ofCoeffs p row).natDegree=n := by rw [← he,hm.natDegree_map,hdegree]
  apply irreducible_rat_of_mod p _ hm
  rw [he]
  apply FiniteFieldCertificate.irreducible_of_checks (by omega)
  intro d hdpos hdhalf
  have h := checks d hdpos (by omega)
  simpa only [ZMod.card] using h

theorem close2 {P : ℕ → Prop} (h1 : P 1) (h2 : P 2) :
    ∀ d : ℕ, 0<d → d≤2 → P d := by
  intro d hd hb
  interval_cases d <;> assumption

theorem close3 {P : ℕ → Prop} (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ d : ℕ, 0<d → d≤3 → P d := by
  intro d hd hb
  interval_cases d <;> assumption

theorem close4 {P : ℕ → Prop} (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) :
    ∀ d : ℕ, 0<d → d≤4 → P d := by
  intro d hd hb
  interval_cases d <;> assumption

theorem close5 {P : ℕ → Prop} (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) :
    ∀ d : ℕ, 0<d → d≤5 → P d := by
  intro d hd hb
  interval_cases d <;> assumption

theorem close6 {P : ℕ → Prop} (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) (h6 : P 6) :
    ∀ d : ℕ, 0<d → d≤6 → P d := by
  intro d hd hb
  interval_cases d <;> assumption

theorem close7 {P : ℕ → Prop} (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7) :
    ∀ d : ℕ, 0<d → d≤7 → P d := by
  intro d hd hb
  interval_cases d <;> assumption

theorem close8 {P : ℕ → Prop} (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7) (h8 : P 8) :
    ∀ d : ℕ, 0<d → d≤8 → P d := by
  intro d hd hb
  interval_cases d <;> assumption

theorem close9 {P : ℕ → Prop} (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7) (h8 : P 8) (h9 : P 9) :
    ∀ d : ℕ, 0<d → d≤9 → P d := by
  intro d hd hb
  interval_cases d <;> assumption

theorem close10 {P : ℕ → Prop} (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7) (h8 : P 8) (h9 : P 9) (h10 : P 10) :
    ∀ d : ℕ, 0<d → d≤10 → P d := by
  intro d hd hb
  interval_cases d <;> assumption

theorem next_power (p d : ℕ) (F base output : List ℕ) (steps : List FiniteFieldTrace.Step)
    (prev : ofCoeffs p F ∣ X^(p^d)-ofCoeffs p base)
    (checked : FiniteFieldTrace.traceCheck p F base p output steps=true) :
    ofCoeffs p F ∣ X^(p^(d+1))-ofCoeffs p output := by
  rw [pow_succ p d]
  exact FiniteFieldTrace.next_step p (p^d) F base output steps prev checked

theorem next_power_as (p d e : ℕ) (he : d+1=e) (F base output : List ℕ)
    (steps : List FiniteFieldTrace.Step)
    (prev : ofCoeffs p F ∣ X^(p^d)-ofCoeffs p base)
    (checked : FiniteFieldTrace.traceCheck p F base p output steps=true) :
    ofCoeffs p F ∣ X^(p^e)-ofCoeffs p output := by
  rw [← he]
  exact next_power p d F base output steps prev checked

end FibonomialFinite

namespace FibonomialFinite
open FiniteFieldEval FiniteFieldTrace
theorem coeffCheck4 : List.Forall₂ (fun (z : ℤ) (a : ℕ) => z%(5:ℤ)=(a:ℤ)) coeffs4 [1, 3, 1, 3, 1] := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem trace4_1 : traceCheck 5 [1, 3, 1, 3, 1] [0, 1] 5 [3, 3, 0, 3]
    [(true,[0, 0, 1],[]),(true,[4, 2, 4, 2],[1]),(false,[3, 3, 0, 3],[2])] = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem bez4_1 : bezoutCheck 5 [1, 3, 1, 3, 1] [3, 2, 0, 3] [0, 2] [2, 3, 1] = true := by decide +kernel
theorem shift4_1 : equalCheck 5 (addCoeffs 5 [3, 2, 0, 3] [0,1]) [3, 3, 0, 3] = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem trace4_2 : traceCheck 5 [1, 3, 1, 3, 1] [3, 3, 0, 3] 5 [2, 4, 2, 4]
    [(true,[4, 0, 1, 3],[0, 3, 4]),(true,[1, 1, 2, 3],[0, 4, 4]),(false,[2, 4, 2, 4],[1, 4, 4])] = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem bez4_2 : bezoutCheck 5 [1, 3, 1, 3, 1] [2, 3, 2, 4] [2, 1, 1] [2, 1, 1, 1] = true := by decide +kernel
theorem shift4_2 : equalCheck 5 (addCoeffs 5 [2, 3, 2, 4] [0,1]) [2, 4, 2, 4] = true := by decide +kernel
end FibonomialFinite

namespace FibonomialFinite
open Polynomial FiniteFieldEval FiniteFieldTrace
open OMA.S_oeis_a010048
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem case4 : Irreducible (fibPoly 4) := by
  let F : List ℕ := [1, 3, 1, 3, 1]
  let xbase : List ℕ := [0,1]
  have h0 : ofCoeffs 5 F ∣ X^1-ofCoeffs 5 xbase := by simp [xbase,ofCoeffs]
  let r1 : List ℕ := [3, 3, 0, 3]
  have h1 : ofCoeffs 5 F ∣ X^(5^1)-ofCoeffs 5 r1 :=
    next_power_as 5 0 1 (by decide) F xbase r1
      [(true,[0, 0, 1],[]),(true,[4, 2, 4, 2],[1]),(false,[3, 3, 0, 3],[2])] h0 trace4_1
  have c1 : IsCoprime (ofCoeffs 5 F) (X^(5^1)-X) :=
    coprime_frobenius_of_remainder 5 (5^1) F r1 [3, 2, 0, 3] [0, 2] [2, 3, 1]
      h1 bez4_1 shift4_1
  let r2 : List ℕ := [2, 4, 2, 4]
  have h2 : ofCoeffs 5 F ∣ X^(5^2)-ofCoeffs 5 r2 :=
    next_power_as 5 1 2 (by decide) F r1 r2
      [(true,[4, 0, 1, 3],[0, 3, 4]),(true,[1, 1, 2, 3],[0, 4, 4]),(false,[2, 4, 2, 4],[1, 4, 4])] h1 trace4_2
  have c2 : IsCoprime (ofCoeffs 5 F) (X^(5^2)-X) :=
    coprime_frobenius_of_remainder 5 (5^2) F r2 [2, 3, 2, 4] [2, 1, 1] [2, 1, 1, 1]
      h2 bez4_2 shift4_2
  rw [source4]
  apply irreducible_rat_of_checks 5 4 (by norm_num) coeffs4 F monic4 degree4
    coeffCheck4 (by decide)
  exact close2 c1 c2

end FibonomialFinite

namespace FibonomialFinite
open FiniteFieldEval FiniteFieldTrace
theorem coeffCheck6 : List.Forall₂ (fun (z : ℤ) (a : ℕ) => z%(19:ℤ)=(a:ℤ)) coeffs6 [1, 8, 2, 3, 2, 8, 1] := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem trace6_1 : traceCheck 19 [1, 8, 2, 3, 2, 8, 1] [0, 1] 19 [6, 5, 8, 8, 8, 9]
    [(true,[0, 0, 1],[]),(true,[0, 0, 0, 0, 1],[]),(true,[14, 6, 15, 12, 12, 11],[5, 11, 1]),(false,[8, 2, 3, 1, 9],[11]),(true,[14, 15, 9, 15, 18, 13],[12, 16, 5]),(false,[6, 5, 8, 8, 8, 9],[13])] = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem bez6_1 : bezoutCheck 19 [1, 8, 2, 3, 2, 8, 1] [6, 4, 8, 8, 8, 9] [10, 10, 17, 17, 5] [8, 5, 14, 6, 8, 10] = true := by decide +kernel
theorem shift6_1 : equalCheck 19 (addCoeffs 19 [6, 4, 8, 8, 8, 9] [0,1]) [6, 5, 8, 8, 8, 9] = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem trace6_2 : traceCheck 19 [1, 8, 2, 3, 2, 8, 1] [6, 5, 8, 8, 8, 9] 19 [12, 12, 10, 6, 6, 13]
    [(true,[9, 5, 13, 8, 17, 5],[8, 10, 12, 9, 5]),(true,[14, 10, 3, 1, 12, 15],[10, 0, 8, 8, 6]),(true,[9, 5, 6, 2, 4, 6],[16, 14, 15, 4, 16]),(false,[11, 16, 9, 12, 7, 9],[5, 0, 0, 13, 16]),(true,[5, 16, 14, 16, 18, 5],[2, 16, 4, 10, 5]),(false,[12, 12, 10, 6, 6, 13],[18, 3, 1, 13, 7])] = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem bez6_2 : bezoutCheck 19 [1, 8, 2, 3, 2, 8, 1] [12, 11, 10, 6, 6, 13] [8, 10, 15, 7, 6] [1, 4, 10, 6, 7, 1] = true := by decide +kernel
theorem shift6_2 : equalCheck 19 (addCoeffs 19 [12, 11, 10, 6, 6, 13] [0,1]) [12, 12, 10, 6, 6, 13] = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem trace6_3 : traceCheck 19 [1, 8, 2, 3, 2, 8, 1] [12, 12, 10, 6, 6, 13] 19 [11, 17, 16, 17, 11, 18]
    [(true,[17, 3, 14, 17, 7, 16],[13, 10, 17, 1, 17]),(true,[14, 0, 13, 3, 10, 7],[9, 11, 5, 0, 9]),(true,[12, 7, 2, 18, 9, 5],[13, 3, 8, 14, 11]),(false,[0, 8, 6, 10, 16, 17],[11, 18, 18, 7, 8]),(true,[3, 3, 9, 8, 15, 3],[16, 2, 7, 18, 4]),(false,[11, 17, 16, 17, 11, 18],[6, 7, 14, 15, 1])] = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem bez6_3 : bezoutCheck 19 [1, 8, 2, 3, 2, 8, 1] [11, 16, 16, 17, 11, 18] [1, 5, 10, 14, 16] [0, 4, 5, 10, 14, 16] = true := by decide +kernel
theorem shift6_3 : equalCheck 19 (addCoeffs 19 [11, 16, 16, 17, 11, 18] [0,1]) [11, 17, 16, 17, 11, 18] = true := by decide +kernel
end FibonomialFinite

namespace FibonomialFinite
open Polynomial FiniteFieldEval FiniteFieldTrace
open OMA.S_oeis_a010048
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem case6 : Irreducible (fibPoly 6) := by
  let F : List ℕ := [1, 8, 2, 3, 2, 8, 1]
  let xbase : List ℕ := [0,1]
  have h0 : ofCoeffs 19 F ∣ X^1-ofCoeffs 19 xbase := by simp [xbase,ofCoeffs]
  let r1 : List ℕ := [6, 5, 8, 8, 8, 9]
  have h1 : ofCoeffs 19 F ∣ X^(19^1)-ofCoeffs 19 r1 :=
    next_power_as 19 0 1 (by decide) F xbase r1
      [(true,[0, 0, 1],[]),(true,[0, 0, 0, 0, 1],[]),(true,[14, 6, 15, 12, 12, 11],[5, 11, 1]),(false,[8, 2, 3, 1, 9],[11]),(true,[14, 15, 9, 15, 18, 13],[12, 16, 5]),(false,[6, 5, 8, 8, 8, 9],[13])] h0 trace6_1
  have c1 : IsCoprime (ofCoeffs 19 F) (X^(19^1)-X) :=
    coprime_frobenius_of_remainder 19 (19^1) F r1 [6, 4, 8, 8, 8, 9] [10, 10, 17, 17, 5] [8, 5, 14, 6, 8, 10]
      h1 bez6_1 shift6_1
  let r2 : List ℕ := [12, 12, 10, 6, 6, 13]
  have h2 : ofCoeffs 19 F ∣ X^(19^2)-ofCoeffs 19 r2 :=
    next_power_as 19 1 2 (by decide) F r1 r2
      [(true,[9, 5, 13, 8, 17, 5],[8, 10, 12, 9, 5]),(true,[14, 10, 3, 1, 12, 15],[10, 0, 8, 8, 6]),(true,[9, 5, 6, 2, 4, 6],[16, 14, 15, 4, 16]),(false,[11, 16, 9, 12, 7, 9],[5, 0, 0, 13, 16]),(true,[5, 16, 14, 16, 18, 5],[2, 16, 4, 10, 5]),(false,[12, 12, 10, 6, 6, 13],[18, 3, 1, 13, 7])] h1 trace6_2
  have c2 : IsCoprime (ofCoeffs 19 F) (X^(19^2)-X) :=
    coprime_frobenius_of_remainder 19 (19^2) F r2 [12, 11, 10, 6, 6, 13] [8, 10, 15, 7, 6] [1, 4, 10, 6, 7, 1]
      h2 bez6_2 shift6_2
  let r3 : List ℕ := [11, 17, 16, 17, 11, 18]
  have h3 : ofCoeffs 19 F ∣ X^(19^3)-ofCoeffs 19 r3 :=
    next_power_as 19 2 3 (by decide) F r2 r3
      [(true,[17, 3, 14, 17, 7, 16],[13, 10, 17, 1, 17]),(true,[14, 0, 13, 3, 10, 7],[9, 11, 5, 0, 9]),(true,[12, 7, 2, 18, 9, 5],[13, 3, 8, 14, 11]),(false,[0, 8, 6, 10, 16, 17],[11, 18, 18, 7, 8]),(true,[3, 3, 9, 8, 15, 3],[16, 2, 7, 18, 4]),(false,[11, 17, 16, 17, 11, 18],[6, 7, 14, 15, 1])] h2 trace6_3
  have c3 : IsCoprime (ofCoeffs 19 F) (X^(19^3)-X) :=
    coprime_frobenius_of_remainder 19 (19^3) F r3 [11, 16, 16, 17, 11, 18] [1, 5, 10, 14, 16] [0, 4, 5, 10, 14, 16]
      h3 bez6_3 shift6_3
  rw [source6]
  apply irreducible_rat_of_checks 19 6 (by norm_num) coeffs6 F monic6 degree6
    coeffCheck6 (by decide)
  exact close3 c1 c2 c3

end FibonomialFinite

namespace FibonomialFinite
open FiniteFieldEval FiniteFieldTrace
theorem coeffCheck8 : List.Forall₂ (fun (z : ℤ) (a : ℕ) => z%(5:ℤ)=(a:ℤ)) coeffs8 [1, 1, 3, 2, 0, 2, 3, 1, 1] := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem trace8_1 : traceCheck 5 [1, 1, 3, 2, 0, 2, 3, 1, 1] [0, 1] 5 [0, 0, 0, 0, 0, 1, 0, 0]
    [(true,[0, 0, 1],[]),(true,[0, 0, 0, 0, 1],[]),(false,[0, 0, 0, 0, 0, 1],[])] = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem bez8_1 : bezoutCheck 5 [1, 1, 3, 2, 0, 2, 3, 1, 1] [0, 4, 0, 0, 0, 1, 0, 0] [1, 4, 0, 4] [0, 2, 3, 2, 4, 1, 1] = true := by decide +kernel
theorem shift8_1 : equalCheck 5 (addCoeffs 5 [0, 4, 0, 0, 0, 1, 0, 0] [0,1]) [0, 0, 0, 0, 0, 1, 0, 0] = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem trace8_2 : traceCheck 5 [1, 1, 3, 2, 0, 2, 3, 1, 1] [0, 0, 0, 0, 0, 1, 0, 0] 5 [2, 4, 0, 3, 1, 0, 2, 3]
    [(true,[2, 3, 1, 1, 4, 2, 3, 3],[3, 4, 1]),(true,[4, 0, 1, 3, 3, 2, 4],[0, 2, 0, 1, 0, 4, 4]),(false,[2, 4, 0, 3, 1, 0, 2, 3],[3, 3, 3, 4])] = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem bez8_2 : bezoutCheck 5 [1, 1, 3, 2, 0, 2, 3, 1, 1] [2, 3, 0, 3, 1, 0, 2, 3] [2, 4, 3, 4, 4, 1, 4] [2, 4, 0, 3, 1, 3, 2, 2] = true := by decide +kernel
theorem shift8_2 : equalCheck 5 (addCoeffs 5 [2, 3, 0, 3, 1, 0, 2, 3] [0,1]) [2, 4, 0, 3, 1, 0, 2, 3] = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem trace8_3 : traceCheck 5 [1, 1, 3, 2, 0, 2, 3, 1, 1] [2, 4, 0, 3, 1, 0, 2, 3] 5 [2, 0, 1, 1, 4, 1, 1, 2]
    [(true,[1, 1, 1, 1, 3, 2, 0, 1],[3, 2, 4, 0, 4, 3, 4]),(true,[4, 4, 4, 0, 4, 3, 2, 1],[2, 1, 2, 0, 2, 4, 1]),(false,[2, 0, 1, 1, 4, 1, 1, 2],[1, 3, 2, 4, 4, 0, 3])] = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem bez8_3 : bezoutCheck 5 [1, 1, 3, 2, 0, 2, 3, 1, 1] [2, 4, 1, 1, 4, 1, 1, 2] [3, 2, 0, 0, 4, 3, 1] [4, 2, 1, 4, 1, 3, 2, 2] = true := by decide +kernel
theorem shift8_3 : equalCheck 5 (addCoeffs 5 [2, 4, 1, 1, 4, 1, 1, 2] [0,1]) [2, 0, 1, 1, 4, 1, 1, 2] = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem trace8_4 : traceCheck 5 [1, 1, 3, 2, 0, 2, 3, 1, 1] [2, 0, 1, 1, 4, 1, 1, 2] 5 [4, 2, 3, 0, 3, 2, 4, 4]
    [(true,[3, 2, 2, 2, 2, 1, 4, 2],[1, 2, 2, 2, 3, 0, 4]),(true,[4, 4, 1, 3, 0, 2, 3],[0, 3, 2, 1, 1, 2, 4]),(false,[4, 2, 3, 0, 3, 2, 4, 4],[4, 2, 4, 1, 1, 1])] = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem bez8_4 : bezoutCheck 5 [1, 1, 3, 2, 0, 2, 3, 1, 1] [4, 1, 3, 0, 3, 2, 4, 4] [3, 2, 3, 0, 2, 4, 1] [2, 2, 2, 3, 0, 2, 4, 1] = true := by decide +kernel
theorem shift8_4 : equalCheck 5 (addCoeffs 5 [4, 1, 3, 0, 3, 2, 4, 4] [0,1]) [4, 2, 3, 0, 3, 2, 4, 4] = true := by decide +kernel
end FibonomialFinite

namespace FibonomialFinite
open Polynomial FiniteFieldEval FiniteFieldTrace
open OMA.S_oeis_a010048
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem case8 : Irreducible (fibPoly 8) := by
  let F : List ℕ := [1, 1, 3, 2, 0, 2, 3, 1, 1]
  let xbase : List ℕ := [0,1]
  have h0 : ofCoeffs 5 F ∣ X^1-ofCoeffs 5 xbase := by simp [xbase,ofCoeffs]
  let r1 : List ℕ := [0, 0, 0, 0, 0, 1, 0, 0]
  have h1 : ofCoeffs 5 F ∣ X^(5^1)-ofCoeffs 5 r1 :=
    next_power_as 5 0 1 (by decide) F xbase r1
      [(true,[0, 0, 1],[]),(true,[0, 0, 0, 0, 1],[]),(false,[0, 0, 0, 0, 0, 1],[])] h0 trace8_1
  have c1 : IsCoprime (ofCoeffs 5 F) (X^(5^1)-X) :=
    coprime_frobenius_of_remainder 5 (5^1) F r1 [0, 4, 0, 0, 0, 1, 0, 0] [1, 4, 0, 4] [0, 2, 3, 2, 4, 1, 1]
      h1 bez8_1 shift8_1
  let r2 : List ℕ := [2, 4, 0, 3, 1, 0, 2, 3]
  have h2 : ofCoeffs 5 F ∣ X^(5^2)-ofCoeffs 5 r2 :=
    next_power_as 5 1 2 (by decide) F r1 r2
      [(true,[2, 3, 1, 1, 4, 2, 3, 3],[3, 4, 1]),(true,[4, 0, 1, 3, 3, 2, 4],[0, 2, 0, 1, 0, 4, 4]),(false,[2, 4, 0, 3, 1, 0, 2, 3],[3, 3, 3, 4])] h1 trace8_2
  have c2 : IsCoprime (ofCoeffs 5 F) (X^(5^2)-X) :=
    coprime_frobenius_of_remainder 5 (5^2) F r2 [2, 3, 0, 3, 1, 0, 2, 3] [2, 4, 3, 4, 4, 1, 4] [2, 4, 0, 3, 1, 3, 2, 2]
      h2 bez8_2 shift8_2
  let r3 : List ℕ := [2, 0, 1, 1, 4, 1, 1, 2]
  have h3 : ofCoeffs 5 F ∣ X^(5^3)-ofCoeffs 5 r3 :=
    next_power_as 5 2 3 (by decide) F r2 r3
      [(true,[1, 1, 1, 1, 3, 2, 0, 1],[3, 2, 4, 0, 4, 3, 4]),(true,[4, 4, 4, 0, 4, 3, 2, 1],[2, 1, 2, 0, 2, 4, 1]),(false,[2, 0, 1, 1, 4, 1, 1, 2],[1, 3, 2, 4, 4, 0, 3])] h2 trace8_3
  have c3 : IsCoprime (ofCoeffs 5 F) (X^(5^3)-X) :=
    coprime_frobenius_of_remainder 5 (5^3) F r3 [2, 4, 1, 1, 4, 1, 1, 2] [3, 2, 0, 0, 4, 3, 1] [4, 2, 1, 4, 1, 3, 2, 2]
      h3 bez8_3 shift8_3
  let r4 : List ℕ := [4, 2, 3, 0, 3, 2, 4, 4]
  have h4 : ofCoeffs 5 F ∣ X^(5^4)-ofCoeffs 5 r4 :=
    next_power_as 5 3 4 (by decide) F r3 r4
      [(true,[3, 2, 2, 2, 2, 1, 4, 2],[1, 2, 2, 2, 3, 0, 4]),(true,[4, 4, 1, 3, 0, 2, 3],[0, 3, 2, 1, 1, 2, 4]),(false,[4, 2, 3, 0, 3, 2, 4, 4],[4, 2, 4, 1, 1, 1])] h3 trace8_4
  have c4 : IsCoprime (ofCoeffs 5 F) (X^(5^4)-X) :=
    coprime_frobenius_of_remainder 5 (5^4) F r4 [4, 1, 3, 0, 3, 2, 4, 4] [3, 2, 3, 0, 2, 4, 1] [2, 2, 2, 3, 0, 2, 4, 1]
      h4 bez8_4 shift8_4
  rw [source8]
  apply irreducible_rat_of_checks 5 8 (by norm_num) coeffs8 F monic8 degree8
    coeffCheck8 (by decide)
  exact close4 c1 c2 c3 c4

end FibonomialFinite

namespace FibonomialFinite
open FiniteFieldEval FiniteFieldTrace
theorem coeffCheck10 : List.Forall₂ (fun (z : ℤ) (a : ℕ) => z%(23:ℤ)=(a:ℤ)) coeffs10 [1, 9, 7, 16, 8, 22, 8, 16, 7, 9, 1] := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem trace10_1 : traceCheck 23 [1, 9, 7, 16, 8, 22, 8, 16, 7, 9, 1] [0, 1] 23 [2, 17, 21, 9, 1, 0, 15, 14, 19, 1]
    [(true,[0, 0, 1],[]),(true,[0, 0, 0, 0, 1],[]),(false,[0, 0, 0, 0, 0, 1],[]),(true,[22, 14, 16, 7, 15, 1, 15, 7, 16, 14],[1]),(false,[9, 11, 8, 22, 10, 6, 4, 21, 1, 5],[14]),(true,[22, 7, 0, 8, 2, 22, 5, 5, 6, 21],[13, 5, 14, 11, 0, 8, 16, 15, 2]),(false,[2, 17, 21, 9, 1, 0, 15, 14, 19, 1],[21])] = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem bez10_1 : bezoutCheck 23 [1, 9, 7, 16, 8, 22, 8, 16, 7, 9, 1] [2, 16, 21, 9, 1, 0, 15, 14, 19, 1] [19, 12, 5, 18, 22, 10, 21, 22, 5] [14, 15, 1, 6, 11, 17, 20, 20, 5, 18] = true := by decide +kernel
theorem shift10_1 : equalCheck 23 (addCoeffs 23 [2, 16, 21, 9, 1, 0, 15, 14, 19, 1] [0,1]) [2, 17, 21, 9, 1, 0, 15, 14, 19, 1] = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem trace10_2 : traceCheck 23 [1, 9, 7, 16, 8, 22, 8, 16, 7, 9, 1] [2, 17, 21, 9, 1, 0, 15, 14, 19, 1] 23 [14, 4, 17, 0, 8, 17, 7, 22, 21, 20]
    [(true,[1, 7, 5, 18, 11, 20, 3, 0, 17, 16],[3, 11, 18, 8, 20, 13, 6, 6, 1]),(true,[15, 4, 20, 19, 3, 16, 3, 18, 17, 16],[9, 21, 17, 11, 15, 14, 8, 11, 3]),(false,[19, 8, 6, 8, 4, 19, 21, 5, 16, 4],[11, 18, 17, 19, 15, 20, 10, 16, 16]),(true,[12, 13, 2, 2, 0, 8, 1, 11, 18, 4],[4, 2, 14, 10, 18, 15, 6, 7, 16]),(false,[18, 20, 19, 9, 2, 10, 15, 21, 2, 16],[6, 18, 1, 18, 20, 10, 20, 12, 4]),(true,[21, 4, 0, 3, 11, 8, 1, 13, 5, 20],[4, 13, 19, 19, 8, 4, 0, 14, 3]),(false,[14, 4, 17, 0, 8, 17, 7, 22, 21, 20],[5, 17, 5, 12, 12, 11, 13, 21, 20])] = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem bez10_2 : bezoutCheck 23 [1, 9, 7, 16, 8, 22, 8, 16, 7, 9, 1] [14, 3, 17, 0, 8, 17, 7, 22, 21, 20] [19, 17, 7, 22, 15, 0, 7, 14, 17] [2, 19, 12, 12, 5, 8, 18, 16, 11, 21] = true := by decide +kernel
theorem shift10_2 : equalCheck 23 (addCoeffs 23 [14, 3, 17, 0, 8, 17, 7, 22, 21, 20] [0,1]) [14, 4, 17, 0, 8, 17, 7, 22, 21, 20] = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem trace10_3 : traceCheck 23 [1, 9, 7, 16, 8, 22, 8, 16, 7, 9, 1] [14, 4, 17, 0, 8, 17, 7, 22, 21, 20] 23 [1, 4, 19, 6, 6, 17, 20, 7, 15, 13]
    [(true,[4, 18, 15, 4, 10, 2, 13, 17, 3],[8, 22, 16, 5, 22, 19, 16, 0, 9]),(true,[3, 3, 13, 21, 18, 0, 18, 17, 14, 5],[13, 1, 9, 2, 0, 21, 9]),(false,[6, 22, 17, 12, 21, 8, 22, 18, 2, 18],[13, 7, 5, 14, 22, 8, 10, 14, 8]),(true,[8, 11, 11, 22, 16, 19, 17, 10, 7, 12],[5, 1, 12, 8, 13, 6, 14, 8, 2]),(false,[11, 1, 9, 16, 18, 20, 3, 8, 4, 12],[9, 12, 16, 13, 6, 6, 8, 3, 10]),(true,[6, 12, 5, 1, 2, 2, 8, 19, 14, 11],[0, 10, 12, 7, 16, 21, 18, 19, 6]),(false,[1, 4, 19, 6, 6, 17, 20, 7, 15, 13],[14, 16, 5, 12, 16, 19, 16, 3, 13])] = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem bez10_3 : bezoutCheck 23 [1, 9, 7, 16, 8, 22, 8, 16, 7, 9, 1] [1, 3, 19, 6, 6, 17, 20, 7, 15, 13] [6, 10, 10, 0, 10, 19, 17, 9, 13] [18, 20, 8, 14, 3, 12, 10, 13, 18, 22] = true := by decide +kernel
theorem shift10_3 : equalCheck 23 (addCoeffs 23 [1, 3, 19, 6, 6, 17, 20, 7, 15, 13] [0,1]) [1, 4, 19, 6, 6, 17, 20, 7, 15, 13] = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem trace10_4 : traceCheck 23 [1, 9, 7, 16, 8, 22, 8, 16, 7, 9, 1] [1, 4, 19, 6, 6, 17, 20, 7, 15, 13] 23 [8, 17, 0, 12, 19, 22, 19, 20, 18, 18]
    [(true,[4, 10, 9, 6, 5, 22, 18, 2, 9, 3],[20, 2, 2, 13, 1, 22, 19, 19, 8]),(true,[2, 14, 15, 15, 11, 22, 2, 3, 12, 1],[14, 9, 1, 9, 1, 9, 20, 19, 9]),(false,[11, 21, 19, 9, 22, 7, 10, 16, 17, 2],[14, 13, 13, 4, 6, 11, 17, 8, 13]),(true,[6, 22, 12, 3, 7, 20, 20, 2, 19, 15],[0, 3, 15, 9, 16, 9, 14, 9, 4]),(false,[21, 21, 16, 13, 18, 13, 22, 12, 18, 17],[8, 22, 13, 1, 19, 5, 18, 5, 11]),(true,[15, 15, 14, 3, 11, 1, 14, 12, 3, 4],[12, 0, 3, 7, 10, 1, 4, 12, 13]),(false,[8, 17, 0, 12, 19, 22, 19, 20, 18, 18],[7, 18, 10, 2, 18, 13, 12, 22, 6])] = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem bez10_4 : bezoutCheck 23 [1, 9, 7, 16, 8, 22, 8, 16, 7, 9, 1] [8, 16, 0, 12, 19, 22, 19, 20, 18, 18] [8, 2, 1, 22, 2, 20, 17, 0, 3] [2, 4, 20, 13, 3, 14, 20, 19, 14, 19] = true := by decide +kernel
theorem shift10_4 : equalCheck 23 (addCoeffs 23 [8, 16, 0, 12, 19, 22, 19, 20, 18, 18] [0,1]) [8, 17, 0, 12, 19, 22, 19, 20, 18, 18] = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem trace10_5 : traceCheck 23 [1, 9, 7, 16, 8, 22, 8, 16, 7, 9, 1] [8, 17, 0, 12, 19, 22, 19, 20, 18, 18] 23 [14, 16, 7, 15, 1, 15, 7, 16, 14, 22]
    [(true,[17, 19, 15, 10, 5, 4, 11, 7, 9, 18],[1, 14, 3, 18, 16, 13, 6, 9, 2]),(true,[11, 3, 5, 3, 15, 21, 6, 18, 4, 14],[2, 4, 11, 12, 12, 0, 3, 7, 2]),(false,[8, 2, 22, 0, 2, 15, 5, 22, 10, 2],[11, 18, 14, 20, 13, 15, 9, 11, 22]),(true,[13, 8, 21, 7, 21, 0, 14, 16, 5, 7],[5, 2, 6, 2, 18, 11, 9, 4, 4]),(false,[20, 17, 18, 0, 1, 9, 0, 9, 3, 19],[15, 18, 19, 9, 7, 19, 9, 2, 11]),(true,[7, 3, 3, 10, 19, 14, 14, 20, 21, 11],[2, 15, 6, 20, 5, 4, 3, 16, 16]),(false,[14, 16, 7, 15, 1, 15, 7, 16, 14, 22],[19, 2, 9, 8, 10, 12, 7, 13, 14])] = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem bez10_5 : bezoutCheck 23 [1, 9, 7, 16, 8, 22, 8, 16, 7, 9, 1] [14, 15, 7, 15, 1, 15, 7, 16, 14, 22] [10, 4, 2, 10, 0, 21, 15, 3, 3] [1, 7, 4, 2, 10, 0, 21, 15, 3, 3] = true := by decide +kernel
theorem shift10_5 : equalCheck 23 (addCoeffs 23 [14, 15, 7, 15, 1, 15, 7, 16, 14, 22] [0,1]) [14, 16, 7, 15, 1, 15, 7, 16, 14, 22] = true := by decide +kernel
end FibonomialFinite

namespace FibonomialFinite
open Polynomial FiniteFieldEval FiniteFieldTrace
open OMA.S_oeis_a010048
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem case10 : Irreducible (fibPoly 10) := by
  let F : List ℕ := [1, 9, 7, 16, 8, 22, 8, 16, 7, 9, 1]
  let xbase : List ℕ := [0,1]
  have h0 : ofCoeffs 23 F ∣ X^1-ofCoeffs 23 xbase := by simp [xbase,ofCoeffs]
  let r1 : List ℕ := [2, 17, 21, 9, 1, 0, 15, 14, 19, 1]
  have h1 : ofCoeffs 23 F ∣ X^(23^1)-ofCoeffs 23 r1 :=
    next_power_as 23 0 1 (by decide) F xbase r1
      [(true,[0, 0, 1],[]),(true,[0, 0, 0, 0, 1],[]),(false,[0, 0, 0, 0, 0, 1],[]),(true,[22, 14, 16, 7, 15, 1, 15, 7, 16, 14],[1]),(false,[9, 11, 8, 22, 10, 6, 4, 21, 1, 5],[14]),(true,[22, 7, 0, 8, 2, 22, 5, 5, 6, 21],[13, 5, 14, 11, 0, 8, 16, 15, 2]),(false,[2, 17, 21, 9, 1, 0, 15, 14, 19, 1],[21])] h0 trace10_1
  have c1 : IsCoprime (ofCoeffs 23 F) (X^(23^1)-X) :=
    coprime_frobenius_of_remainder 23 (23^1) F r1 [2, 16, 21, 9, 1, 0, 15, 14, 19, 1] [19, 12, 5, 18, 22, 10, 21, 22, 5] [14, 15, 1, 6, 11, 17, 20, 20, 5, 18]
      h1 bez10_1 shift10_1
  let r2 : List ℕ := [14, 4, 17, 0, 8, 17, 7, 22, 21, 20]
  have h2 : ofCoeffs 23 F ∣ X^(23^2)-ofCoeffs 23 r2 :=
    next_power_as 23 1 2 (by decide) F r1 r2
      [(true,[1, 7, 5, 18, 11, 20, 3, 0, 17, 16],[3, 11, 18, 8, 20, 13, 6, 6, 1]),(true,[15, 4, 20, 19, 3, 16, 3, 18, 17, 16],[9, 21, 17, 11, 15, 14, 8, 11, 3]),(false,[19, 8, 6, 8, 4, 19, 21, 5, 16, 4],[11, 18, 17, 19, 15, 20, 10, 16, 16]),(true,[12, 13, 2, 2, 0, 8, 1, 11, 18, 4],[4, 2, 14, 10, 18, 15, 6, 7, 16]),(false,[18, 20, 19, 9, 2, 10, 15, 21, 2, 16],[6, 18, 1, 18, 20, 10, 20, 12, 4]),(true,[21, 4, 0, 3, 11, 8, 1, 13, 5, 20],[4, 13, 19, 19, 8, 4, 0, 14, 3]),(false,[14, 4, 17, 0, 8, 17, 7, 22, 21, 20],[5, 17, 5, 12, 12, 11, 13, 21, 20])] h1 trace10_2
  have c2 : IsCoprime (ofCoeffs 23 F) (X^(23^2)-X) :=
    coprime_frobenius_of_remainder 23 (23^2) F r2 [14, 3, 17, 0, 8, 17, 7, 22, 21, 20] [19, 17, 7, 22, 15, 0, 7, 14, 17] [2, 19, 12, 12, 5, 8, 18, 16, 11, 21]
      h2 bez10_2 shift10_2
  let r3 : List ℕ := [1, 4, 19, 6, 6, 17, 20, 7, 15, 13]
  have h3 : ofCoeffs 23 F ∣ X^(23^3)-ofCoeffs 23 r3 :=
    next_power_as 23 2 3 (by decide) F r2 r3
      [(true,[4, 18, 15, 4, 10, 2, 13, 17, 3],[8, 22, 16, 5, 22, 19, 16, 0, 9]),(true,[3, 3, 13, 21, 18, 0, 18, 17, 14, 5],[13, 1, 9, 2, 0, 21, 9]),(false,[6, 22, 17, 12, 21, 8, 22, 18, 2, 18],[13, 7, 5, 14, 22, 8, 10, 14, 8]),(true,[8, 11, 11, 22, 16, 19, 17, 10, 7, 12],[5, 1, 12, 8, 13, 6, 14, 8, 2]),(false,[11, 1, 9, 16, 18, 20, 3, 8, 4, 12],[9, 12, 16, 13, 6, 6, 8, 3, 10]),(true,[6, 12, 5, 1, 2, 2, 8, 19, 14, 11],[0, 10, 12, 7, 16, 21, 18, 19, 6]),(false,[1, 4, 19, 6, 6, 17, 20, 7, 15, 13],[14, 16, 5, 12, 16, 19, 16, 3, 13])] h2 trace10_3
  have c3 : IsCoprime (ofCoeffs 23 F) (X^(23^3)-X) :=
    coprime_frobenius_of_remainder 23 (23^3) F r3 [1, 3, 19, 6, 6, 17, 20, 7, 15, 13] [6, 10, 10, 0, 10, 19, 17, 9, 13] [18, 20, 8, 14, 3, 12, 10, 13, 18, 22]
      h3 bez10_3 shift10_3
  let r4 : List ℕ := [8, 17, 0, 12, 19, 22, 19, 20, 18, 18]
  have h4 : ofCoeffs 23 F ∣ X^(23^4)-ofCoeffs 23 r4 :=
    next_power_as 23 3 4 (by decide) F r3 r4
      [(true,[4, 10, 9, 6, 5, 22, 18, 2, 9, 3],[20, 2, 2, 13, 1, 22, 19, 19, 8]),(true,[2, 14, 15, 15, 11, 22, 2, 3, 12, 1],[14, 9, 1, 9, 1, 9, 20, 19, 9]),(false,[11, 21, 19, 9, 22, 7, 10, 16, 17, 2],[14, 13, 13, 4, 6, 11, 17, 8, 13]),(true,[6, 22, 12, 3, 7, 20, 20, 2, 19, 15],[0, 3, 15, 9, 16, 9, 14, 9, 4]),(false,[21, 21, 16, 13, 18, 13, 22, 12, 18, 17],[8, 22, 13, 1, 19, 5, 18, 5, 11]),(true,[15, 15, 14, 3, 11, 1, 14, 12, 3, 4],[12, 0, 3, 7, 10, 1, 4, 12, 13]),(false,[8, 17, 0, 12, 19, 22, 19, 20, 18, 18],[7, 18, 10, 2, 18, 13, 12, 22, 6])] h3 trace10_4
  have c4 : IsCoprime (ofCoeffs 23 F) (X^(23^4)-X) :=
    coprime_frobenius_of_remainder 23 (23^4) F r4 [8, 16, 0, 12, 19, 22, 19, 20, 18, 18] [8, 2, 1, 22, 2, 20, 17, 0, 3] [2, 4, 20, 13, 3, 14, 20, 19, 14, 19]
      h4 bez10_4 shift10_4
  let r5 : List ℕ := [14, 16, 7, 15, 1, 15, 7, 16, 14, 22]
  have h5 : ofCoeffs 23 F ∣ X^(23^5)-ofCoeffs 23 r5 :=
    next_power_as 23 4 5 (by decide) F r4 r5
      [(true,[17, 19, 15, 10, 5, 4, 11, 7, 9, 18],[1, 14, 3, 18, 16, 13, 6, 9, 2]),(true,[11, 3, 5, 3, 15, 21, 6, 18, 4, 14],[2, 4, 11, 12, 12, 0, 3, 7, 2]),(false,[8, 2, 22, 0, 2, 15, 5, 22, 10, 2],[11, 18, 14, 20, 13, 15, 9, 11, 22]),(true,[13, 8, 21, 7, 21, 0, 14, 16, 5, 7],[5, 2, 6, 2, 18, 11, 9, 4, 4]),(false,[20, 17, 18, 0, 1, 9, 0, 9, 3, 19],[15, 18, 19, 9, 7, 19, 9, 2, 11]),(true,[7, 3, 3, 10, 19, 14, 14, 20, 21, 11],[2, 15, 6, 20, 5, 4, 3, 16, 16]),(false,[14, 16, 7, 15, 1, 15, 7, 16, 14, 22],[19, 2, 9, 8, 10, 12, 7, 13, 14])] h4 trace10_5
  have c5 : IsCoprime (ofCoeffs 23 F) (X^(23^5)-X) :=
    coprime_frobenius_of_remainder 23 (23^5) F r5 [14, 15, 7, 15, 1, 15, 7, 16, 14, 22] [10, 4, 2, 10, 0, 21, 15, 3, 3] [1, 7, 4, 2, 10, 0, 21, 15, 3, 3]
      h5 bez10_5 shift10_5
  rw [source10]
  apply irreducible_rat_of_checks 23 10 (by norm_num) coeffs10 F monic10 degree10
    coeffCheck10 (by decide)
  exact close5 c1 c2 c3 c4 c5

end FibonomialFinite

namespace FibonomialFinite
open FiniteFieldEval FiniteFieldTrace
theorem coeffCheck12 : List.Forall₂ (fun (z : ℤ) (a : ℕ) => z%(79:ℤ)=(a:ℤ)) coeffs12 [1, 65, 18, 21, 1, 20, 72, 20, 1, 21, 18, 65, 1] := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem trace12_1 : traceCheck 79 [1, 65, 18, 21, 1, 20, 72, 20, 1, 21, 18, 65, 1] [0, 1] 79 [59, 37, 3, 62, 56, 47, 26, 5, 60, 46, 55, 61]
    [(true,[0, 0, 1],[]),(true,[0, 0, 0, 0, 1],[]),(true,[0, 0, 0, 0, 0, 0, 0, 0, 1],[]),(false,[0, 0, 0, 0, 0, 0, 0, 0, 0, 1],[]),(true,[29, 72, 75, 65, 26, 18, 43, 46, 4, 70, 13, 53],[50, 75, 75, 7, 20, 14, 1]),(false,[26, 60, 66, 68, 12, 72, 73, 10, 72, 76, 64, 44],[53]),(true,[19, 75, 62, 33, 76, 34, 59, 51, 52, 30, 69, 32],[25, 77, 14, 70, 63, 0, 66, 63, 56, 30, 40]),(false,[47, 72, 52, 22, 1, 68, 21, 51, 19, 12, 7, 43],[32]),(true,[73, 47, 8, 76, 52, 44, 10, 1, 71, 20, 18, 20],[3, 48, 17, 22, 7, 38, 35, 49, 37, 23, 32]),(false,[59, 37, 3, 62, 56, 47, 26, 5, 60, 46, 55, 61],[20])] = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem bez12_1 : bezoutCheck 79 [1, 65, 18, 21, 1, 20, 72, 20, 1, 21, 18, 65, 1] [59, 36, 3, 62, 56, 47, 26, 5, 60, 46, 55, 61] [58, 55, 10, 73, 37, 31, 28, 76, 52, 43, 25] [70, 21, 23, 21, 66, 67, 67, 63, 66, 51, 44, 76] = true := by decide +kernel
theorem shift12_1 : equalCheck 79 (addCoeffs 79 [59, 36, 3, 62, 56, 47, 26, 5, 60, 46, 55, 61] [0,1]) [59, 37, 3, 62, 56, 47, 26, 5, 60, 46, 55, 61] = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem trace12_2 : traceCheck 79 [1, 65, 18, 21, 1, 20, 72, 20, 1, 21, 18, 65, 1] [59, 37, 3, 62, 56, 47, 26, 5, 60, 46, 55, 61] 79 [47, 72, 0, 70, 47, 24, 54, 5, 62, 34, 54, 41]
    [(true,[47, 19, 10, 27, 71, 62, 5, 56, 60, 28, 70, 33],[37, 46, 32, 34, 77, 2, 56, 60, 37, 28, 8]),(true,[7, 45, 62, 32, 61, 57, 14, 43, 71, 45, 24, 13],[69, 21, 54, 77, 67, 22, 6, 56, 67, 37, 62]),(true,[63, 59, 77, 69, 1, 17, 72, 49, 63, 49, 32, 16],[65, 59, 23, 62, 12, 23, 48, 6, 37, 67, 11]),(false,[74, 54, 29, 63, 4, 21, 34, 58, 0, 63, 6, 31],[9, 38, 67, 24, 53, 48, 23, 1, 31, 64, 28]),(true,[30, 38, 55, 28, 46, 77, 49, 68, 33, 21, 74, 53],[74, 63, 67, 13, 3, 25, 1, 38, 9, 1, 13]),(false,[22, 29, 57, 66, 66, 61, 68, 37, 15, 44, 43, 75],[10, 66, 56, 4, 7, 29, 74, 0, 48, 77, 73]),(true,[6, 20, 63, 51, 23, 63, 37, 2, 6, 74, 53, 36],[4, 48, 15, 49, 40, 15, 8, 0, 3, 38, 16]),(false,[22, 58, 9, 39, 26, 53, 71, 50, 66, 37, 17, 56],[16, 67, 60, 54, 76, 47, 2, 54, 61, 12, 63]),(true,[52, 49, 29, 7, 50, 25, 2, 9, 46, 0, 54, 38],[37, 19, 13, 78, 38, 13, 58, 78, 36, 67, 55]),(false,[47, 72, 0, 70, 47, 24, 54, 5, 62, 34, 54, 41],[19, 32, 73, 15, 57, 43, 3, 28, 54, 74, 27])] = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem bez12_2 : bezoutCheck 79 [1, 65, 18, 21, 1, 20, 72, 20, 1, 21, 18, 65, 1] [47, 71, 0, 70, 47, 24, 54, 5, 62, 34, 54, 41] [56, 25, 72, 17, 2, 7, 45, 31, 71, 60, 75] [19, 53, 54, 1, 27, 51, 63, 64, 71, 34, 11, 29] = true := by decide +kernel
theorem shift12_2 : equalCheck 79 (addCoeffs 79 [47, 71, 0, 70, 47, 24, 54, 5, 62, 34, 54, 41] [0,1]) [47, 72, 0, 70, 47, 24, 54, 5, 62, 34, 54, 41] = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem trace12_3 : traceCheck 79 [1, 65, 18, 21, 1, 20, 72, 20, 1, 21, 18, 65, 1] [47, 72, 0, 70, 47, 24, 54, 5, 62, 34, 54, 41] 79 [46, 63, 56, 21, 46, 34, 55, 35, 61, 47, 24, 77]
    [(true,[77, 54, 41, 33, 7, 25, 75, 11, 68, 56, 71, 26],[78, 64, 53, 75, 51, 17, 45, 50, 38, 75, 22]),(true,[23, 52, 40, 19, 26, 29, 10, 12, 50, 5, 8, 65],[60, 19, 2, 17, 36, 58, 27, 31, 7, 42, 44]),(true,[33, 76, 51, 25, 51, 35, 47, 64, 7, 67, 6, 77],[22, 17, 69, 72, 0, 30, 20, 38, 76, 71, 38]),(false,[28, 24, 42, 30, 31, 57, 22, 39, 54, 61, 8, 26],[22, 70, 37, 77, 3, 56, 20, 23, 56, 17, 76]),(true,[59, 71, 40, 39, 40, 74, 77, 1, 9, 63, 62, 62],[14, 47, 55, 48, 26, 9, 13, 46, 65, 5, 44]),(false,[59, 75, 55, 27, 78, 65, 12, 73, 66, 0, 36, 64],[28, 2, 62, 54, 73, 24, 64, 7, 8, 3, 14]),(true,[4, 31, 46, 54, 22, 20, 24, 63, 55, 27, 53, 33],[1, 64, 70, 50, 53, 68, 44, 10, 77, 16, 67]),(false,[7, 76, 24, 36, 70, 22, 69, 71, 23, 25, 21, 2],[23, 16, 72, 11, 21, 11, 25, 5, 68, 66, 10]),(true,[72, 56, 21, 10, 11, 59, 45, 67, 7, 7, 1, 8],[56, 54, 72, 0, 28, 53, 25, 75, 59, 61, 4]),(false,[46, 63, 56, 21, 46, 34, 55, 35, 61, 47, 24, 77],[20, 54, 66, 55, 50, 42, 10, 45, 49, 9, 12])] = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem bez12_3 : bezoutCheck 79 [1, 65, 18, 21, 1, 20, 72, 20, 1, 21, 18, 65, 1] [46, 62, 56, 21, 46, 34, 55, 35, 61, 47, 24, 77] [53, 37, 14, 68, 29, 39, 20, 16, 76, 50, 14] [71, 45, 8, 31, 63, 9, 39, 57, 54, 71, 11, 7] = true := by decide +kernel
theorem shift12_3 : equalCheck 79 (addCoeffs 79 [46, 62, 56, 21, 46, 34, 55, 35, 61, 47, 24, 77] [0,1]) [46, 63, 56, 21, 46, 34, 55, 35, 61, 47, 24, 77] = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem trace12_4 : traceCheck 79 [1, 65, 18, 21, 1, 20, 72, 20, 1, 21, 18, 65, 1] [46, 63, 56, 21, 46, 34, 55, 35, 61, 47, 24, 77] 79 [3, 31, 51, 15, 35, 61, 15, 52, 38, 24, 70, 25]
    [(true,[37, 74, 55, 60, 36, 44, 36, 33, 77, 75, 30, 59],[25, 68, 9, 37, 33, 1, 26, 22, 72, 39, 4]),(true,[56, 11, 40, 14, 61, 1, 36, 64, 54, 68, 50, 35],[49, 68, 17, 44, 69, 48, 31, 37, 2, 55, 5]),(true,[6, 47, 1, 59, 34, 48, 35, 75, 38, 33, 59, 58],[49, 54, 50, 61, 51, 58, 48, 10, 22, 31, 40]),(false,[10, 11, 40, 7, 72, 11, 76, 36, 64, 59, 14, 36],[29, 12, 26, 11, 8, 37, 38, 42, 0, 45, 42]),(true,[19, 26, 0, 10, 30, 53, 1, 52, 8, 66, 59, 17],[2, 64, 43, 23, 23, 27, 54, 64, 78, 34, 32]),(false,[34, 46, 20, 63, 34, 21, 11, 48, 7, 45, 22, 67],[50, 45, 42, 32, 39, 12, 23, 49, 12, 51, 45]),(true,[71, 59, 20, 9, 41, 2, 48, 18, 34, 58, 14, 33],[58, 10, 24, 76, 62, 2, 8, 32, 27, 66, 65]),(false,[46, 61, 5, 17, 68, 40, 49, 14, 66, 19, 64, 69],[60, 66, 78, 40, 32, 60, 14, 78, 8, 77, 13]),(true,[9, 68, 70, 3, 47, 41, 26, 59, 77, 53, 32, 63],[53, 45, 74, 20, 17, 2, 24, 33, 41, 41, 21]),(false,[3, 31, 51, 15, 35, 61, 15, 52, 38, 24, 70, 25],[16, 17, 7, 7, 14, 43, 51, 24, 45, 0, 32])] = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem bez12_4 : bezoutCheck 79 [1, 65, 18, 21, 1, 20, 72, 20, 1, 21, 18, 65, 1] [3, 30, 51, 15, 35, 61, 15, 52, 38, 24, 70, 25] [16, 40, 53, 6, 59, 42, 62, 54, 26, 9, 5] [74, 6, 19, 74, 3, 42, 58, 1, 43, 20, 3, 63] = true := by decide +kernel
theorem shift12_4 : equalCheck 79 (addCoeffs 79 [3, 30, 51, 15, 35, 61, 15, 52, 38, 24, 70, 25] [0,1]) [3, 31, 51, 15, 35, 61, 15, 52, 38, 24, 70, 25] = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem trace12_5 : traceCheck 79 [1, 65, 18, 21, 1, 20, 72, 20, 1, 21, 18, 65, 1] [3, 31, 51, 15, 35, 61, 15, 52, 38, 24, 70, 25] 79 [25, 66, 45, 47, 45, 7, 65, 59, 14, 23, 78, 33]
    [(true,[78, 31, 35, 43, 29, 68, 21, 57, 45, 67, 9, 30],[10, 58, 47, 6, 63, 51, 38, 4, 55, 5, 72]),(true,[48, 5, 9, 78, 16, 48, 29, 68, 63, 56, 9, 62],[32, 65, 31, 45, 43, 58, 6, 52, 36, 26, 31]),(true,[71, 35, 38, 23, 70, 33, 44, 35, 19, 77, 65, 29],[21, 28, 75, 76, 10, 44, 44, 57, 68, 27, 52]),(false,[52, 34, 7, 47, 8, 8, 52, 66, 39, 25, 5, 9],[3, 23, 25, 52, 46, 49, 29, 24, 3, 59, 14]),(true,[25, 56, 45, 22, 0, 2, 67, 43, 6, 13, 6, 31],[72, 64, 17, 72, 45, 58, 57, 15, 37, 39, 2]),(false,[14, 54, 21, 13, 64, 52, 28, 72, 66, 15, 2, 21],[61, 5, 43, 39, 47, 62, 46, 3, 15, 56, 64]),(true,[66, 74, 35, 57, 39, 50, 73, 54, 21, 74, 14, 30],[51, 19, 52, 73, 74, 56, 76, 43, 44, 17, 46]),(false,[10, 43, 68, 46, 59, 54, 29, 61, 3, 66, 14, 70],[30, 38, 1, 13, 46, 44, 7, 57, 78, 73, 39]),(true,[6, 43, 53, 23, 65, 7, 19, 51, 49, 9, 58, 52],[15, 0, 42, 66, 52, 17, 52, 23, 23, 13, 2]),(false,[25, 66, 45, 47, 45, 7, 65, 59, 14, 23, 78, 33],[72, 72, 43, 4, 65, 25, 76, 35, 14, 64, 36])] = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem bez12_5 : bezoutCheck 79 [1, 65, 18, 21, 1, 20, 72, 20, 1, 21, 18, 65, 1] [25, 65, 45, 47, 45, 7, 65, 59, 14, 23, 78, 33] [10, 63, 19, 6, 4, 73, 62, 61, 58, 56, 45] [66, 59, 49, 54, 53, 16, 74, 7, 73, 63, 13, 13] = true := by decide +kernel
theorem shift12_5 : equalCheck 79 (addCoeffs 79 [25, 65, 45, 47, 45, 7, 65, 59, 14, 23, 78, 33] [0,1]) [25, 66, 45, 47, 45, 7, 65, 59, 14, 23, 78, 33] = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem trace12_6 : traceCheck 79 [1, 65, 18, 21, 1, 20, 72, 20, 1, 21, 18, 65, 1] [25, 66, 45, 47, 45, 7, 65, 59, 14, 23, 78, 33] 79 [14, 61, 58, 78, 59, 7, 59, 78, 58, 61, 14, 78]
    [(true,[62, 0, 2, 60, 23, 27, 77, 62, 35, 42, 24, 27],[10, 43, 74, 66, 50, 71, 63, 7, 18, 12, 62]),(true,[69, 32, 47, 8, 65, 27, 28, 42, 44, 24, 17, 61],[62, 46, 45, 7, 24, 39, 8, 11, 18, 47, 18]),(true,[47, 33, 41, 57, 63, 23, 32, 7, 43, 77, 51, 26],[53, 69, 55, 21, 29, 39, 62, 12, 23, 53, 8]),(false,[34, 50, 23, 24, 41, 26, 6, 58, 70, 32, 71, 3],[35, 22, 75, 57, 41, 48, 48, 16, 75, 2, 68]),(true,[9, 4, 66, 25, 24, 3, 23, 30, 67, 58, 74, 46],[41, 20, 64, 27, 34, 35, 78, 67, 1, 78, 9]),(false,[62, 61, 21, 8, 48, 74, 48, 23, 9, 56, 18, 13],[5, 71, 42, 41, 58, 20, 35, 48, 47, 27, 17]),(true,[6, 47, 53, 69, 17, 19, 30, 46, 0, 8, 51, 67],[46, 24, 13, 57, 19, 21, 51, 30, 20, 69, 11]),(false,[17, 11, 54, 51, 33, 32, 32, 41, 34, 66, 75, 32],[54, 25, 71, 27, 36, 25, 47, 38, 26, 22, 78]),(true,[30, 31, 59, 39, 32, 51, 43, 10, 13, 47, 35, 11],[22, 19, 30, 50, 48, 29, 67, 14, 43, 18, 76]),(false,[14, 61, 58, 78, 59, 7, 59, 78, 58, 61, 14, 78],[25, 42, 53, 26, 12, 53, 47, 20, 2, 64, 47])] = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem bez12_6 : bezoutCheck 79 [1, 65, 18, 21, 1, 20, 72, 20, 1, 21, 18, 65, 1] [14, 60, 58, 78, 59, 7, 59, 78, 58, 61, 14, 78] [45, 25, 18, 2, 16, 11, 35, 40, 75, 20, 52] [42, 72, 25, 18, 2, 16, 11, 35, 40, 75, 20, 52] = true := by decide +kernel
theorem shift12_6 : equalCheck 79 (addCoeffs 79 [14, 60, 58, 78, 59, 7, 59, 78, 58, 61, 14, 78] [0,1]) [14, 61, 58, 78, 59, 7, 59, 78, 58, 61, 14, 78] = true := by decide +kernel
end FibonomialFinite

namespace FibonomialFinite
open Polynomial FiniteFieldEval FiniteFieldTrace
open OMA.S_oeis_a010048
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem case12 : Irreducible (fibPoly 12) := by
  let F : List ℕ := [1, 65, 18, 21, 1, 20, 72, 20, 1, 21, 18, 65, 1]
  let xbase : List ℕ := [0,1]
  have h0 : ofCoeffs 79 F ∣ X^1-ofCoeffs 79 xbase := by simp [xbase,ofCoeffs]
  let r1 : List ℕ := [59, 37, 3, 62, 56, 47, 26, 5, 60, 46, 55, 61]
  have h1 : ofCoeffs 79 F ∣ X^(79^1)-ofCoeffs 79 r1 :=
    next_power_as 79 0 1 (by decide) F xbase r1
      [(true,[0, 0, 1],[]),(true,[0, 0, 0, 0, 1],[]),(true,[0, 0, 0, 0, 0, 0, 0, 0, 1],[]),(false,[0, 0, 0, 0, 0, 0, 0, 0, 0, 1],[]),(true,[29, 72, 75, 65, 26, 18, 43, 46, 4, 70, 13, 53],[50, 75, 75, 7, 20, 14, 1]),(false,[26, 60, 66, 68, 12, 72, 73, 10, 72, 76, 64, 44],[53]),(true,[19, 75, 62, 33, 76, 34, 59, 51, 52, 30, 69, 32],[25, 77, 14, 70, 63, 0, 66, 63, 56, 30, 40]),(false,[47, 72, 52, 22, 1, 68, 21, 51, 19, 12, 7, 43],[32]),(true,[73, 47, 8, 76, 52, 44, 10, 1, 71, 20, 18, 20],[3, 48, 17, 22, 7, 38, 35, 49, 37, 23, 32]),(false,[59, 37, 3, 62, 56, 47, 26, 5, 60, 46, 55, 61],[20])] h0 trace12_1
  have c1 : IsCoprime (ofCoeffs 79 F) (X^(79^1)-X) :=
    coprime_frobenius_of_remainder 79 (79^1) F r1 [59, 36, 3, 62, 56, 47, 26, 5, 60, 46, 55, 61] [58, 55, 10, 73, 37, 31, 28, 76, 52, 43, 25] [70, 21, 23, 21, 66, 67, 67, 63, 66, 51, 44, 76]
      h1 bez12_1 shift12_1
  let r2 : List ℕ := [47, 72, 0, 70, 47, 24, 54, 5, 62, 34, 54, 41]
  have h2 : ofCoeffs 79 F ∣ X^(79^2)-ofCoeffs 79 r2 :=
    next_power_as 79 1 2 (by decide) F r1 r2
      [(true,[47, 19, 10, 27, 71, 62, 5, 56, 60, 28, 70, 33],[37, 46, 32, 34, 77, 2, 56, 60, 37, 28, 8]),(true,[7, 45, 62, 32, 61, 57, 14, 43, 71, 45, 24, 13],[69, 21, 54, 77, 67, 22, 6, 56, 67, 37, 62]),(true,[63, 59, 77, 69, 1, 17, 72, 49, 63, 49, 32, 16],[65, 59, 23, 62, 12, 23, 48, 6, 37, 67, 11]),(false,[74, 54, 29, 63, 4, 21, 34, 58, 0, 63, 6, 31],[9, 38, 67, 24, 53, 48, 23, 1, 31, 64, 28]),(true,[30, 38, 55, 28, 46, 77, 49, 68, 33, 21, 74, 53],[74, 63, 67, 13, 3, 25, 1, 38, 9, 1, 13]),(false,[22, 29, 57, 66, 66, 61, 68, 37, 15, 44, 43, 75],[10, 66, 56, 4, 7, 29, 74, 0, 48, 77, 73]),(true,[6, 20, 63, 51, 23, 63, 37, 2, 6, 74, 53, 36],[4, 48, 15, 49, 40, 15, 8, 0, 3, 38, 16]),(false,[22, 58, 9, 39, 26, 53, 71, 50, 66, 37, 17, 56],[16, 67, 60, 54, 76, 47, 2, 54, 61, 12, 63]),(true,[52, 49, 29, 7, 50, 25, 2, 9, 46, 0, 54, 38],[37, 19, 13, 78, 38, 13, 58, 78, 36, 67, 55]),(false,[47, 72, 0, 70, 47, 24, 54, 5, 62, 34, 54, 41],[19, 32, 73, 15, 57, 43, 3, 28, 54, 74, 27])] h1 trace12_2
  have c2 : IsCoprime (ofCoeffs 79 F) (X^(79^2)-X) :=
    coprime_frobenius_of_remainder 79 (79^2) F r2 [47, 71, 0, 70, 47, 24, 54, 5, 62, 34, 54, 41] [56, 25, 72, 17, 2, 7, 45, 31, 71, 60, 75] [19, 53, 54, 1, 27, 51, 63, 64, 71, 34, 11, 29]
      h2 bez12_2 shift12_2
  let r3 : List ℕ := [46, 63, 56, 21, 46, 34, 55, 35, 61, 47, 24, 77]
  have h3 : ofCoeffs 79 F ∣ X^(79^3)-ofCoeffs 79 r3 :=
    next_power_as 79 2 3 (by decide) F r2 r3
      [(true,[77, 54, 41, 33, 7, 25, 75, 11, 68, 56, 71, 26],[78, 64, 53, 75, 51, 17, 45, 50, 38, 75, 22]),(true,[23, 52, 40, 19, 26, 29, 10, 12, 50, 5, 8, 65],[60, 19, 2, 17, 36, 58, 27, 31, 7, 42, 44]),(true,[33, 76, 51, 25, 51, 35, 47, 64, 7, 67, 6, 77],[22, 17, 69, 72, 0, 30, 20, 38, 76, 71, 38]),(false,[28, 24, 42, 30, 31, 57, 22, 39, 54, 61, 8, 26],[22, 70, 37, 77, 3, 56, 20, 23, 56, 17, 76]),(true,[59, 71, 40, 39, 40, 74, 77, 1, 9, 63, 62, 62],[14, 47, 55, 48, 26, 9, 13, 46, 65, 5, 44]),(false,[59, 75, 55, 27, 78, 65, 12, 73, 66, 0, 36, 64],[28, 2, 62, 54, 73, 24, 64, 7, 8, 3, 14]),(true,[4, 31, 46, 54, 22, 20, 24, 63, 55, 27, 53, 33],[1, 64, 70, 50, 53, 68, 44, 10, 77, 16, 67]),(false,[7, 76, 24, 36, 70, 22, 69, 71, 23, 25, 21, 2],[23, 16, 72, 11, 21, 11, 25, 5, 68, 66, 10]),(true,[72, 56, 21, 10, 11, 59, 45, 67, 7, 7, 1, 8],[56, 54, 72, 0, 28, 53, 25, 75, 59, 61, 4]),(false,[46, 63, 56, 21, 46, 34, 55, 35, 61, 47, 24, 77],[20, 54, 66, 55, 50, 42, 10, 45, 49, 9, 12])] h2 trace12_3
  have c3 : IsCoprime (ofCoeffs 79 F) (X^(79^3)-X) :=
    coprime_frobenius_of_remainder 79 (79^3) F r3 [46, 62, 56, 21, 46, 34, 55, 35, 61, 47, 24, 77] [53, 37, 14, 68, 29, 39, 20, 16, 76, 50, 14] [71, 45, 8, 31, 63, 9, 39, 57, 54, 71, 11, 7]
      h3 bez12_3 shift12_3
  let r4 : List ℕ := [3, 31, 51, 15, 35, 61, 15, 52, 38, 24, 70, 25]
  have h4 : ofCoeffs 79 F ∣ X^(79^4)-ofCoeffs 79 r4 :=
    next_power_as 79 3 4 (by decide) F r3 r4
      [(true,[37, 74, 55, 60, 36, 44, 36, 33, 77, 75, 30, 59],[25, 68, 9, 37, 33, 1, 26, 22, 72, 39, 4]),(true,[56, 11, 40, 14, 61, 1, 36, 64, 54, 68, 50, 35],[49, 68, 17, 44, 69, 48, 31, 37, 2, 55, 5]),(true,[6, 47, 1, 59, 34, 48, 35, 75, 38, 33, 59, 58],[49, 54, 50, 61, 51, 58, 48, 10, 22, 31, 40]),(false,[10, 11, 40, 7, 72, 11, 76, 36, 64, 59, 14, 36],[29, 12, 26, 11, 8, 37, 38, 42, 0, 45, 42]),(true,[19, 26, 0, 10, 30, 53, 1, 52, 8, 66, 59, 17],[2, 64, 43, 23, 23, 27, 54, 64, 78, 34, 32]),(false,[34, 46, 20, 63, 34, 21, 11, 48, 7, 45, 22, 67],[50, 45, 42, 32, 39, 12, 23, 49, 12, 51, 45]),(true,[71, 59, 20, 9, 41, 2, 48, 18, 34, 58, 14, 33],[58, 10, 24, 76, 62, 2, 8, 32, 27, 66, 65]),(false,[46, 61, 5, 17, 68, 40, 49, 14, 66, 19, 64, 69],[60, 66, 78, 40, 32, 60, 14, 78, 8, 77, 13]),(true,[9, 68, 70, 3, 47, 41, 26, 59, 77, 53, 32, 63],[53, 45, 74, 20, 17, 2, 24, 33, 41, 41, 21]),(false,[3, 31, 51, 15, 35, 61, 15, 52, 38, 24, 70, 25],[16, 17, 7, 7, 14, 43, 51, 24, 45, 0, 32])] h3 trace12_4
  have c4 : IsCoprime (ofCoeffs 79 F) (X^(79^4)-X) :=
    coprime_frobenius_of_remainder 79 (79^4) F r4 [3, 30, 51, 15, 35, 61, 15, 52, 38, 24, 70, 25] [16, 40, 53, 6, 59, 42, 62, 54, 26, 9, 5] [74, 6, 19, 74, 3, 42, 58, 1, 43, 20, 3, 63]
      h4 bez12_4 shift12_4
  let r5 : List ℕ := [25, 66, 45, 47, 45, 7, 65, 59, 14, 23, 78, 33]
  have h5 : ofCoeffs 79 F ∣ X^(79^5)-ofCoeffs 79 r5 :=
    next_power_as 79 4 5 (by decide) F r4 r5
      [(true,[78, 31, 35, 43, 29, 68, 21, 57, 45, 67, 9, 30],[10, 58, 47, 6, 63, 51, 38, 4, 55, 5, 72]),(true,[48, 5, 9, 78, 16, 48, 29, 68, 63, 56, 9, 62],[32, 65, 31, 45, 43, 58, 6, 52, 36, 26, 31]),(true,[71, 35, 38, 23, 70, 33, 44, 35, 19, 77, 65, 29],[21, 28, 75, 76, 10, 44, 44, 57, 68, 27, 52]),(false,[52, 34, 7, 47, 8, 8, 52, 66, 39, 25, 5, 9],[3, 23, 25, 52, 46, 49, 29, 24, 3, 59, 14]),(true,[25, 56, 45, 22, 0, 2, 67, 43, 6, 13, 6, 31],[72, 64, 17, 72, 45, 58, 57, 15, 37, 39, 2]),(false,[14, 54, 21, 13, 64, 52, 28, 72, 66, 15, 2, 21],[61, 5, 43, 39, 47, 62, 46, 3, 15, 56, 64]),(true,[66, 74, 35, 57, 39, 50, 73, 54, 21, 74, 14, 30],[51, 19, 52, 73, 74, 56, 76, 43, 44, 17, 46]),(false,[10, 43, 68, 46, 59, 54, 29, 61, 3, 66, 14, 70],[30, 38, 1, 13, 46, 44, 7, 57, 78, 73, 39]),(true,[6, 43, 53, 23, 65, 7, 19, 51, 49, 9, 58, 52],[15, 0, 42, 66, 52, 17, 52, 23, 23, 13, 2]),(false,[25, 66, 45, 47, 45, 7, 65, 59, 14, 23, 78, 33],[72, 72, 43, 4, 65, 25, 76, 35, 14, 64, 36])] h4 trace12_5
  have c5 : IsCoprime (ofCoeffs 79 F) (X^(79^5)-X) :=
    coprime_frobenius_of_remainder 79 (79^5) F r5 [25, 65, 45, 47, 45, 7, 65, 59, 14, 23, 78, 33] [10, 63, 19, 6, 4, 73, 62, 61, 58, 56, 45] [66, 59, 49, 54, 53, 16, 74, 7, 73, 63, 13, 13]
      h5 bez12_5 shift12_5
  let r6 : List ℕ := [14, 61, 58, 78, 59, 7, 59, 78, 58, 61, 14, 78]
  have h6 : ofCoeffs 79 F ∣ X^(79^6)-ofCoeffs 79 r6 :=
    next_power_as 79 5 6 (by decide) F r5 r6
      [(true,[62, 0, 2, 60, 23, 27, 77, 62, 35, 42, 24, 27],[10, 43, 74, 66, 50, 71, 63, 7, 18, 12, 62]),(true,[69, 32, 47, 8, 65, 27, 28, 42, 44, 24, 17, 61],[62, 46, 45, 7, 24, 39, 8, 11, 18, 47, 18]),(true,[47, 33, 41, 57, 63, 23, 32, 7, 43, 77, 51, 26],[53, 69, 55, 21, 29, 39, 62, 12, 23, 53, 8]),(false,[34, 50, 23, 24, 41, 26, 6, 58, 70, 32, 71, 3],[35, 22, 75, 57, 41, 48, 48, 16, 75, 2, 68]),(true,[9, 4, 66, 25, 24, 3, 23, 30, 67, 58, 74, 46],[41, 20, 64, 27, 34, 35, 78, 67, 1, 78, 9]),(false,[62, 61, 21, 8, 48, 74, 48, 23, 9, 56, 18, 13],[5, 71, 42, 41, 58, 20, 35, 48, 47, 27, 17]),(true,[6, 47, 53, 69, 17, 19, 30, 46, 0, 8, 51, 67],[46, 24, 13, 57, 19, 21, 51, 30, 20, 69, 11]),(false,[17, 11, 54, 51, 33, 32, 32, 41, 34, 66, 75, 32],[54, 25, 71, 27, 36, 25, 47, 38, 26, 22, 78]),(true,[30, 31, 59, 39, 32, 51, 43, 10, 13, 47, 35, 11],[22, 19, 30, 50, 48, 29, 67, 14, 43, 18, 76]),(false,[14, 61, 58, 78, 59, 7, 59, 78, 58, 61, 14, 78],[25, 42, 53, 26, 12, 53, 47, 20, 2, 64, 47])] h5 trace12_6
  have c6 : IsCoprime (ofCoeffs 79 F) (X^(79^6)-X) :=
    coprime_frobenius_of_remainder 79 (79^6) F r6 [14, 60, 58, 78, 59, 7, 59, 78, 58, 61, 14, 78] [45, 25, 18, 2, 16, 11, 35, 40, 75, 20, 52] [42, 72, 25, 18, 2, 16, 11, 35, 40, 75, 20, 52]
      h6 bez12_6 shift12_6
  rw [source12]
  apply irreducible_rat_of_checks 79 12 (by norm_num) coeffs12 F monic12 degree12
    coeffCheck12 (by decide)
  exact close6 c1 c2 c3 c4 c5 c6

end FibonomialFinite

namespace FibonomialFinite
open FiniteFieldEval FiniteFieldTrace
theorem coeffCheck14 : List.Forall₂ (fun (z : ℤ) (a : ℕ) => z%(13:ℤ)=(a:ℤ)) coeffs14 [1, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 1] := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem trace14_1 : traceCheck 13 [1, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 1] [0, 1] 13 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
    [(true,[0, 0, 1],[]),(false,[0, 0, 0, 1],[]),(true,[0, 0, 0, 0, 0, 0, 1],[]),(true,[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],[]),(false,[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],[])] = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem bez14_1 : bezoutCheck 13 [1, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 1] [0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] [1, 9, 12, 1, 2, 11, 2, 1, 12, 9, 4, 10, 3] [9, 12, 1, 2, 11, 2, 11, 11, 12, 1, 4, 9, 3, 10] = true := by decide +kernel
theorem shift14_1 : equalCheck 13 (addCoeffs 13 [0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] [0,1]) [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem trace14_2 : traceCheck 13 [1, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 1] [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] 13 [0, 3, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0]
    [(true,[0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 8],[0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 1]),(false,[0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 3],[0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 8]),(true,[0, 8, 0, 0, 0, 0, 0, 0, 5],[0, 5, 0, 0, 0, 0, 0, 0, 9]),(true,[0, 0, 0, 0, 0, 0, 0, 0, 0, 12],[0, 0, 12]),(false,[0, 3, 0, 0, 0, 0, 0, 0, 5],[0, 10, 0, 0, 0, 0, 0, 0, 12])] = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem bez14_2 : bezoutCheck 13 [1, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 1] [0, 2, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0] [1, 0, 0, 0, 0, 0, 0, 1] [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5] = true := by decide +kernel
theorem shift14_2 : equalCheck 13 (addCoeffs 13 [0, 2, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0] [0,1]) [0, 3, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0] = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem trace14_3 : traceCheck 13 [1, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 1] [0, 3, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0] 13 [0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 3]
    [(true,[0, 0, 10, 0, 0, 0, 0, 0, 0, 1],[0, 0, 12]),(false,[0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 3],[0, 0, 0, 5]),(true,[0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 8],[0, 0, 0, 0, 0, 0, 9]),(true,[0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 10],[0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 12]),(false,[0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 3],[0, 0, 0, 0, 0, 0, 11])] = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem bez14_3 : bezoutCheck 13 [1, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 1] [0, 12, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 3] [1, 1, 2, 1, 3, 9, 10, 4, 12, 7, 6, 1, 9] [1, 2, 1, 3, 9, 2, 11, 1, 3, 9, 2, 11, 4, 10] = true := by decide +kernel
theorem shift14_3 : equalCheck 13 (addCoeffs 13 [0, 12, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 3] [0,1]) [0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 3] = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem trace14_4 : traceCheck 13 [1, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 1] [0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 3] 13 [0, 10, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0]
    [(true,[0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 5],[0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 9]),(false,[0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 8],[0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 2]),(true,[0, 12],[0, 1, 0, 0, 0, 0, 0, 0, 12]),(true,[0, 0, 1],[]),(false,[0, 10, 0, 0, 0, 0, 0, 0, 1],[0, 3])] = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem bez14_4 : bezoutCheck 13 [1, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 1] [0, 9, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0] [1, 0, 0, 0, 0, 0, 0, 5] [0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 8] = true := by decide +kernel
theorem shift14_4 : equalCheck 13 (addCoeffs 13 [0, 9, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0] [0,1]) [0, 10, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0] = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem trace14_5 : traceCheck 13 [1, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 1] [0, 10, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0] 13 [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 10]
    [(true,[0, 0, 8, 0, 0, 0, 0, 0, 0, 10],[0, 0, 1]),(false,[0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 8],[0, 0, 0, 10]),(true,[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12],[0, 0, 0, 0, 0, 0, 12]),(true,[0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 8],[0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 1]),(false,[0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 10],[0, 0, 0, 0, 0, 0, 8])] = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem bez14_5 : bezoutCheck 13 [1, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 1] [0, 12, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 10] [1, 11, 4, 9, 2, 9, 1, 10, 7, 9, 3, 10, 4] [11, 4, 9, 2, 9, 12, 11, 9, 12, 11, 3, 1, 12, 10] = true := by decide +kernel
theorem shift14_5 : equalCheck 13 (addCoeffs 13 [0, 12, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 10] [0,1]) [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 10] = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem trace14_6 : traceCheck 13 [1, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 1] [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 10] 13 [0, 12, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0]
    [(true,[0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 3],[0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 9]),(false,[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4]),(true,[0, 10, 0, 0, 0, 0, 0, 0, 8],[0, 3, 0, 0, 0, 0, 0, 0, 1]),(true,[0, 0, 10, 0, 0, 0, 0, 0, 0, 1],[0, 0, 12]),(false,[0, 12, 0, 0, 0, 0, 0, 0, 3],[0, 1, 0, 0, 0, 0, 0, 0, 10])] = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem bez14_6 : bezoutCheck 13 [1, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 1] [0, 11, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0] [1, 0, 0, 0, 0, 0, 0, 1] [0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 4] = true := by decide +kernel
theorem shift14_6 : equalCheck 13 (addCoeffs 13 [0, 11, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0] [0,1]) [0, 12, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0] = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem trace14_7 : traceCheck 13 [1, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 1] [0, 12, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0] 13 [0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 12]
    [(true,[0, 0, 5, 0, 0, 0, 0, 0, 0, 8],[0, 0, 9]),(false,[0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 1],[0, 0, 0, 11]),(true,[0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 10],[0, 0, 0, 0, 0, 0, 1]),(true,[0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 5],[0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 9]),(false,[0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 12],[0, 0, 0, 0, 0, 0, 2])] = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem bez14_7 : bezoutCheck 13 [1, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 1] [0, 12, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 12] [1, 11, 4, 11, 4, 11, 10, 2, 10, 2, 10, 2, 10] [11, 4, 11, 4, 11, 4, 11, 10, 2, 10, 2, 10, 2, 10] = true := by decide +kernel
theorem shift14_7 : equalCheck 13 (addCoeffs 13 [0, 12, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 12] [0,1]) [0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 12] = true := by decide +kernel
end FibonomialFinite

namespace FibonomialFinite
open Polynomial FiniteFieldEval FiniteFieldTrace
open OMA.S_oeis_a010048
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem case14 : Irreducible (fibPoly 14) := by
  let F : List ℕ := [1, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 1]
  let xbase : List ℕ := [0,1]
  have h0 : ofCoeffs 13 F ∣ X^1-ofCoeffs 13 xbase := by simp [xbase,ofCoeffs]
  let r1 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
  have h1 : ofCoeffs 13 F ∣ X^(13^1)-ofCoeffs 13 r1 :=
    next_power_as 13 0 1 (by decide) F xbase r1
      [(true,[0, 0, 1],[]),(false,[0, 0, 0, 1],[]),(true,[0, 0, 0, 0, 0, 0, 1],[]),(true,[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],[]),(false,[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],[])] h0 trace14_1
  have c1 : IsCoprime (ofCoeffs 13 F) (X^(13^1)-X) :=
    coprime_frobenius_of_remainder 13 (13^1) F r1 [0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] [1, 9, 12, 1, 2, 11, 2, 1, 12, 9, 4, 10, 3] [9, 12, 1, 2, 11, 2, 11, 11, 12, 1, 4, 9, 3, 10]
      h1 bez14_1 shift14_1
  let r2 : List ℕ := [0, 3, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0]
  have h2 : ofCoeffs 13 F ∣ X^(13^2)-ofCoeffs 13 r2 :=
    next_power_as 13 1 2 (by decide) F r1 r2
      [(true,[0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 8],[0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 1]),(false,[0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 3],[0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 8]),(true,[0, 8, 0, 0, 0, 0, 0, 0, 5],[0, 5, 0, 0, 0, 0, 0, 0, 9]),(true,[0, 0, 0, 0, 0, 0, 0, 0, 0, 12],[0, 0, 12]),(false,[0, 3, 0, 0, 0, 0, 0, 0, 5],[0, 10, 0, 0, 0, 0, 0, 0, 12])] h1 trace14_2
  have c2 : IsCoprime (ofCoeffs 13 F) (X^(13^2)-X) :=
    coprime_frobenius_of_remainder 13 (13^2) F r2 [0, 2, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0] [1, 0, 0, 0, 0, 0, 0, 1] [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5]
      h2 bez14_2 shift14_2
  let r3 : List ℕ := [0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 3]
  have h3 : ofCoeffs 13 F ∣ X^(13^3)-ofCoeffs 13 r3 :=
    next_power_as 13 2 3 (by decide) F r2 r3
      [(true,[0, 0, 10, 0, 0, 0, 0, 0, 0, 1],[0, 0, 12]),(false,[0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 3],[0, 0, 0, 5]),(true,[0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 8],[0, 0, 0, 0, 0, 0, 9]),(true,[0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 10],[0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 12]),(false,[0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 3],[0, 0, 0, 0, 0, 0, 11])] h2 trace14_3
  have c3 : IsCoprime (ofCoeffs 13 F) (X^(13^3)-X) :=
    coprime_frobenius_of_remainder 13 (13^3) F r3 [0, 12, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 3] [1, 1, 2, 1, 3, 9, 10, 4, 12, 7, 6, 1, 9] [1, 2, 1, 3, 9, 2, 11, 1, 3, 9, 2, 11, 4, 10]
      h3 bez14_3 shift14_3
  let r4 : List ℕ := [0, 10, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0]
  have h4 : ofCoeffs 13 F ∣ X^(13^4)-ofCoeffs 13 r4 :=
    next_power_as 13 3 4 (by decide) F r3 r4
      [(true,[0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 5],[0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 9]),(false,[0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 8],[0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 2]),(true,[0, 12],[0, 1, 0, 0, 0, 0, 0, 0, 12]),(true,[0, 0, 1],[]),(false,[0, 10, 0, 0, 0, 0, 0, 0, 1],[0, 3])] h3 trace14_4
  have c4 : IsCoprime (ofCoeffs 13 F) (X^(13^4)-X) :=
    coprime_frobenius_of_remainder 13 (13^4) F r4 [0, 9, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0] [1, 0, 0, 0, 0, 0, 0, 5] [0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 8]
      h4 bez14_4 shift14_4
  let r5 : List ℕ := [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 10]
  have h5 : ofCoeffs 13 F ∣ X^(13^5)-ofCoeffs 13 r5 :=
    next_power_as 13 4 5 (by decide) F r4 r5
      [(true,[0, 0, 8, 0, 0, 0, 0, 0, 0, 10],[0, 0, 1]),(false,[0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 8],[0, 0, 0, 10]),(true,[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12],[0, 0, 0, 0, 0, 0, 12]),(true,[0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 8],[0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 1]),(false,[0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 10],[0, 0, 0, 0, 0, 0, 8])] h4 trace14_5
  have c5 : IsCoprime (ofCoeffs 13 F) (X^(13^5)-X) :=
    coprime_frobenius_of_remainder 13 (13^5) F r5 [0, 12, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 10] [1, 11, 4, 9, 2, 9, 1, 10, 7, 9, 3, 10, 4] [11, 4, 9, 2, 9, 12, 11, 9, 12, 11, 3, 1, 12, 10]
      h5 bez14_5 shift14_5
  let r6 : List ℕ := [0, 12, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0]
  have h6 : ofCoeffs 13 F ∣ X^(13^6)-ofCoeffs 13 r6 :=
    next_power_as 13 5 6 (by decide) F r5 r6
      [(true,[0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 3],[0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 9]),(false,[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4]),(true,[0, 10, 0, 0, 0, 0, 0, 0, 8],[0, 3, 0, 0, 0, 0, 0, 0, 1]),(true,[0, 0, 10, 0, 0, 0, 0, 0, 0, 1],[0, 0, 12]),(false,[0, 12, 0, 0, 0, 0, 0, 0, 3],[0, 1, 0, 0, 0, 0, 0, 0, 10])] h5 trace14_6
  have c6 : IsCoprime (ofCoeffs 13 F) (X^(13^6)-X) :=
    coprime_frobenius_of_remainder 13 (13^6) F r6 [0, 11, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0] [1, 0, 0, 0, 0, 0, 0, 1] [0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 4]
      h6 bez14_6 shift14_6
  let r7 : List ℕ := [0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 12]
  have h7 : ofCoeffs 13 F ∣ X^(13^7)-ofCoeffs 13 r7 :=
    next_power_as 13 6 7 (by decide) F r6 r7
      [(true,[0, 0, 5, 0, 0, 0, 0, 0, 0, 8],[0, 0, 9]),(false,[0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 1],[0, 0, 0, 11]),(true,[0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 10],[0, 0, 0, 0, 0, 0, 1]),(true,[0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 5],[0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 9]),(false,[0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 12],[0, 0, 0, 0, 0, 0, 2])] h6 trace14_7
  have c7 : IsCoprime (ofCoeffs 13 F) (X^(13^7)-X) :=
    coprime_frobenius_of_remainder 13 (13^7) F r7 [0, 12, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 12] [1, 11, 4, 11, 4, 11, 10, 2, 10, 2, 10, 2, 10] [11, 4, 11, 4, 11, 4, 11, 10, 2, 10, 2, 10, 2, 10]
      h7 bez14_7 shift14_7
  rw [source14]
  apply irreducible_rat_of_checks 13 14 (by norm_num) coeffs14 F monic14 degree14
    coeffCheck14 (by decide)
  exact close7 c1 c2 c3 c4 c5 c6 c7

end FibonomialFinite

namespace FibonomialFinite
open FiniteFieldEval FiniteFieldTrace
theorem coeffCheck16 : List.Forall₂ (fun (z : ℤ) (a : ℕ) => z%(5:ℤ)=(a:ℤ)) coeffs16 [1, 2, 0, 0, 0, 1, 3, 0, 0, 0, 3, 1, 0, 0, 0, 2, 1] := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem trace16_1 : traceCheck 5 [1, 2, 0, 0, 0, 1, 3, 0, 0, 0, 3, 1, 0, 0, 0, 2, 1] [0, 1] 5 [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    [(true,[0, 0, 1],[]),(true,[0, 0, 0, 0, 1],[]),(false,[0, 0, 0, 0, 0, 1],[])] = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem bez16_1 : bezoutCheck 5 [1, 2, 0, 0, 0, 1, 3, 0, 0, 0, 3, 1, 0, 0, 0, 2, 1] [0, 4, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [1, 4, 0, 4] [1, 3, 4, 3, 2, 0, 1, 2, 4, 3, 4, 1, 1, 2, 1] = true := by decide +kernel
theorem shift16_1 : equalCheck 5 (addCoeffs 5 [0, 4, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0,1]) [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem trace16_2 : traceCheck 5 [1, 2, 0, 0, 0, 1, 3, 0, 0, 0, 3, 1, 0, 0, 0, 2, 1] [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] 5 [1, 0, 4, 1, 3, 1, 2, 4, 3, 1, 4, 0, 2, 3, 4, 4]
    [(true,[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],[]),(true,[4, 1, 2, 4, 3, 2, 0, 0, 0, 0, 4, 3, 1, 2, 4, 2],[1, 2, 4, 3, 1]),(false,[1, 0, 4, 1, 3, 1, 2, 4, 3, 1, 4, 0, 2, 3, 4, 4],[4, 2, 2, 0, 2])] = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem bez16_2 : bezoutCheck 5 [1, 2, 0, 0, 0, 1, 3, 0, 0, 0, 3, 1, 0, 0, 0, 2, 1] [1, 4, 4, 1, 3, 1, 2, 4, 3, 1, 4, 0, 2, 3, 4, 4] [1, 0, 3, 2, 0, 3, 3, 3, 3, 1, 4, 1, 4, 2, 2] [0, 3, 0, 0, 3, 0, 3, 2, 4, 3, 0, 4, 0, 0, 4, 2] = true := by decide +kernel
theorem shift16_2 : equalCheck 5 (addCoeffs 5 [1, 4, 4, 1, 3, 1, 2, 4, 3, 1, 4, 0, 2, 3, 4, 4] [0,1]) [1, 0, 4, 1, 3, 1, 2, 4, 3, 1, 4, 0, 2, 3, 4, 4] = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem trace16_3 : traceCheck 5 [1, 2, 0, 0, 0, 1, 3, 0, 0, 0, 3, 1, 0, 0, 0, 2, 1] [1, 0, 4, 1, 3, 1, 2, 4, 3, 1, 4, 0, 2, 3, 4, 4] 5 [3, 4, 3, 2, 1, 2, 2, 2, 4, 4, 2, 4, 0, 3, 0, 2]
    [(true,[1, 4, 1, 2, 3, 4, 1, 1, 1, 2, 2, 4, 3, 4, 2, 3],[0, 1, 0, 0, 4, 3, 1, 1, 0, 3, 0, 0, 0, 0, 1]),(true,[2, 4, 2, 0, 3, 0, 4, 4, 2, 3, 3, 2, 4, 4, 2, 2],[4, 1, 4, 4, 2, 3, 1, 2, 0, 0, 4, 4, 0, 4, 4]),(false,[3, 4, 3, 2, 1, 2, 2, 2, 4, 4, 2, 4, 0, 3, 0, 2],[4, 2, 3, 0, 0, 0, 4, 1, 3, 3, 1, 2, 0, 0, 3])] = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem bez16_3 : bezoutCheck 5 [1, 2, 0, 0, 0, 1, 3, 0, 0, 0, 3, 1, 0, 0, 0, 2, 1] [3, 3, 3, 2, 1, 2, 2, 2, 4, 4, 2, 4, 0, 3, 0, 2] [2, 2, 4, 3, 4, 2, 4, 3, 1, 1, 0, 0, 0, 0, 1] [3, 0, 1, 0, 3, 2, 4, 4, 1, 3, 3, 3, 4, 2, 4, 2] = true := by decide +kernel
theorem shift16_3 : equalCheck 5 (addCoeffs 5 [3, 3, 3, 2, 1, 2, 2, 2, 4, 4, 2, 4, 0, 3, 0, 2] [0,1]) [3, 4, 3, 2, 1, 2, 2, 2, 4, 4, 2, 4, 0, 3, 0, 2] = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem trace16_4 : traceCheck 5 [1, 2, 0, 0, 0, 1, 3, 0, 0, 0, 3, 1, 0, 0, 0, 2, 1] [3, 4, 3, 2, 1, 2, 2, 2, 4, 4, 2, 4, 0, 3, 0, 2] 5 [2, 3, 1, 2, 4, 2, 1, 2, 4, 3, 3, 0, 0, 0, 0, 3]
    [(true,[1, 0, 1, 2, 2, 4, 1, 4, 0, 4, 4, 0, 0, 0, 2, 2],[3, 3, 2, 0, 4, 2, 1, 2, 1, 0, 2, 4, 3, 2, 4]),(true,[0, 2, 3, 2, 2, 0, 4, 1, 4, 0, 2, 0, 1],[1, 1, 2, 3, 2, 2, 3, 2, 0, 0, 1, 2, 4, 0, 4]),(false,[2, 3, 1, 2, 4, 2, 1, 2, 4, 3, 3, 0, 0, 0, 0, 3],[3, 2, 2, 3, 2, 3, 1, 3, 0, 0, 1, 2])] = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem bez16_4 : bezoutCheck 5 [1, 2, 0, 0, 0, 1, 3, 0, 0, 0, 3, 1, 0, 0, 0, 2, 1] [2, 2, 1, 2, 4, 2, 1, 2, 4, 3, 3, 0, 0, 0, 0, 3] [2, 4, 1, 1, 0, 4, 4, 1, 3, 4, 4, 0, 4, 0, 4] [2, 4, 3, 4, 3, 4, 1, 3, 1, 3, 1, 2, 4, 2, 4, 2] = true := by decide +kernel
theorem shift16_4 : equalCheck 5 (addCoeffs 5 [2, 2, 1, 2, 4, 2, 1, 2, 4, 3, 3, 0, 0, 0, 0, 3] [0,1]) [2, 3, 1, 2, 4, 2, 1, 2, 4, 3, 3, 0, 0, 0, 0, 3] = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem trace16_5 : traceCheck 5 [1, 2, 0, 0, 0, 1, 3, 0, 0, 0, 3, 1, 0, 0, 0, 2, 1] [2, 3, 1, 2, 4, 2, 1, 2, 4, 3, 3, 0, 0, 0, 0, 3] 5 [3, 0, 0, 0, 4, 0, 0, 0, 0, 2, 2, 0, 0, 0, 1, 3]
    [(true,[3, 1, 3, 3, 0, 2, 0, 2, 3, 4, 1, 2, 4, 3, 1],[1, 4, 2, 2, 0, 3, 0, 3, 2, 1, 4, 3, 1, 2, 4]),(true,[3, 1, 3, 4, 0, 1, 4, 2, 1, 2, 3, 3, 4, 2, 3],[1, 3, 0, 0, 0, 3, 2, 4, 0, 0, 4, 4, 1]),(false,[3, 0, 0, 0, 4, 0, 0, 0, 0, 2, 2, 0, 0, 0, 1, 3],[3, 0, 2, 0, 0, 4, 4, 1, 1, 0, 2, 1, 3, 4])] = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem bez16_5 : bezoutCheck 5 [1, 2, 0, 0, 0, 1, 3, 0, 0, 0, 3, 1, 0, 0, 0, 2, 1] [3, 4, 0, 0, 4, 0, 0, 0, 0, 2, 2, 0, 0, 0, 1, 3] [0, 1, 2, 0, 0, 2, 3, 3, 2, 4, 3, 4, 3, 2] [2, 2, 1, 4, 2, 4, 4, 3, 2, 3, 2, 4, 2, 4, 1] = true := by decide +kernel
theorem shift16_5 : equalCheck 5 (addCoeffs 5 [3, 4, 0, 0, 4, 0, 0, 0, 0, 2, 2, 0, 0, 0, 1, 3] [0,1]) [3, 0, 0, 0, 4, 0, 0, 0, 0, 2, 2, 0, 0, 0, 1, 3] = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem trace16_6 : traceCheck 5 [1, 2, 0, 0, 0, 1, 3, 0, 0, 0, 3, 1, 0, 0, 0, 2, 1] [3, 0, 0, 0, 4, 0, 0, 0, 0, 2, 2, 0, 0, 0, 1, 3] 5 [2, 3, 3, 1, 2, 1, 2, 3, 1, 3, 2, 0, 0, 1, 2, 0]
    [(true,[4, 0, 0, 3, 1, 2, 0, 0, 4, 4, 4, 0, 0, 2, 0, 2],[0, 0, 0, 2, 4, 0, 0, 0, 0, 3, 0, 0, 0, 3, 4]),(true,[1, 2, 4, 2, 4, 1, 1, 1, 3, 2, 2, 3, 0, 2, 3, 3],[0, 3, 0, 2, 0, 0, 0, 1, 3, 2, 0, 2, 4, 2, 4]),(false,[2, 3, 3, 1, 2, 1, 2, 3, 1, 3, 2, 0, 0, 1, 2],[1, 1, 2, 1, 2, 0, 3, 2, 3, 3, 4, 0, 1, 4, 4])] = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem bez16_6 : bezoutCheck 5 [1, 2, 0, 0, 0, 1, 3, 0, 0, 0, 3, 1, 0, 0, 0, 2, 1] [2, 2, 3, 1, 2, 1, 2, 3, 1, 3, 2, 0, 0, 1, 2, 0] [1, 2, 2, 4, 3, 1, 1, 0, 4, 0, 0, 3, 3] [0, 3, 4, 0, 2, 4, 1, 2, 2, 3, 0, 4, 2, 0, 1] = true := by decide +kernel
theorem shift16_6 : equalCheck 5 (addCoeffs 5 [2, 2, 3, 1, 2, 1, 2, 3, 1, 3, 2, 0, 0, 1, 2, 0] [0,1]) [2, 3, 3, 1, 2, 1, 2, 3, 1, 3, 2, 0, 0, 1, 2, 0] = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem trace16_7 : traceCheck 5 [1, 2, 0, 0, 0, 1, 3, 0, 0, 0, 3, 1, 0, 0, 0, 2, 1] [2, 3, 3, 1, 2, 1, 2, 3, 1, 3, 2, 0, 0, 1, 2, 0] 5 [3, 4, 4, 3, 2, 1, 2, 4, 2, 2, 4, 1, 2, 0, 2, 4]
    [(true,[2, 3, 2, 1, 1, 4, 4, 3, 3, 4, 1, 1, 3, 2, 1, 3],[2, 0, 4, 3, 1, 4, 4, 4, 4, 2, 4, 1, 4]),(true,[4, 3, 1, 4, 3, 1, 1, 1, 1, 0, 4, 3, 1, 0, 2, 1],[0, 4, 3, 1, 4, 2, 1, 1, 2, 1, 0, 3, 2, 3, 4]),(false,[3, 4, 4, 3, 2, 1, 2, 4, 2, 2, 4, 1, 2, 0, 2, 4],[0, 4, 1, 4, 2, 4, 2, 2, 1, 0, 2, 0, 1, 2])] = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem bez16_7 : bezoutCheck 5 [1, 2, 0, 0, 0, 1, 3, 0, 0, 0, 3, 1, 0, 0, 0, 2, 1] [3, 3, 4, 3, 2, 1, 2, 4, 2, 2, 4, 1, 2, 0, 2, 4] [2, 2, 1, 3, 2, 4, 0, 3, 4, 4, 3, 3, 0, 1, 2] [3, 0, 1, 1, 3, 2, 0, 1, 0, 3, 0, 3, 2, 0, 4, 2] = true := by decide +kernel
theorem shift16_7 : equalCheck 5 (addCoeffs 5 [3, 3, 4, 3, 2, 1, 2, 4, 2, 2, 4, 1, 2, 0, 2, 4] [0,1]) [3, 4, 4, 3, 2, 1, 2, 4, 2, 2, 4, 1, 2, 0, 2, 4] = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem trace16_8 : traceCheck 5 [1, 2, 0, 0, 0, 1, 3, 0, 0, 0, 3, 1, 0, 0, 0, 2, 1] [3, 4, 4, 3, 2, 1, 2, 4, 2, 2, 4, 1, 2, 0, 2, 4] 5 [3, 0, 0, 0, 4, 2, 0, 0, 0, 2, 4, 0, 0, 0, 3, 4]
    [(true,[4, 2, 4, 2, 1, 0, 4, 1, 3, 0, 4, 1, 2, 1, 4, 3],[0, 2, 2, 4, 3, 0, 4, 3, 1, 4, 3, 4, 1, 4, 1]),(true,[0, 4, 1, 4, 2, 3, 0, 2, 3, 1, 0, 2, 3, 2, 3],[1, 0, 0, 3, 4, 3, 0, 1, 3, 1, 3, 0, 0, 1, 4]),(false,[3, 0, 0, 0, 4, 2, 0, 0, 0, 2, 4, 0, 0, 0, 3, 4],[2, 3, 3, 1, 2, 1, 2, 0, 2, 0, 3, 1, 0, 2])] = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem bez16_8 : bezoutCheck 5 [1, 2, 0, 0, 0, 1, 3, 0, 0, 0, 3, 1, 0, 0, 0, 2, 1] [3, 4, 0, 0, 4, 2, 0, 0, 0, 2, 4, 0, 0, 0, 3, 4] [0, 0, 4, 0, 1, 0, 3, 0, 3, 1, 2, 0, 2, 0, 1] [2, 4, 0, 4, 0, 1, 0, 3, 0, 3, 1, 2, 0, 2, 0, 1] = true := by decide +kernel
theorem shift16_8 : equalCheck 5 (addCoeffs 5 [3, 4, 0, 0, 4, 2, 0, 0, 0, 2, 4, 0, 0, 0, 3, 4] [0,1]) [3, 0, 0, 0, 4, 2, 0, 0, 0, 2, 4, 0, 0, 0, 3, 4] = true := by decide +kernel
end FibonomialFinite

namespace FibonomialFinite
open Polynomial FiniteFieldEval FiniteFieldTrace
open OMA.S_oeis_a010048
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem case16 : Irreducible (fibPoly 16) := by
  let F : List ℕ := [1, 2, 0, 0, 0, 1, 3, 0, 0, 0, 3, 1, 0, 0, 0, 2, 1]
  let xbase : List ℕ := [0,1]
  have h0 : ofCoeffs 5 F ∣ X^1-ofCoeffs 5 xbase := by simp [xbase,ofCoeffs]
  let r1 : List ℕ := [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  have h1 : ofCoeffs 5 F ∣ X^(5^1)-ofCoeffs 5 r1 :=
    next_power_as 5 0 1 (by decide) F xbase r1
      [(true,[0, 0, 1],[]),(true,[0, 0, 0, 0, 1],[]),(false,[0, 0, 0, 0, 0, 1],[])] h0 trace16_1
  have c1 : IsCoprime (ofCoeffs 5 F) (X^(5^1)-X) :=
    coprime_frobenius_of_remainder 5 (5^1) F r1 [0, 4, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [1, 4, 0, 4] [1, 3, 4, 3, 2, 0, 1, 2, 4, 3, 4, 1, 1, 2, 1]
      h1 bez16_1 shift16_1
  let r2 : List ℕ := [1, 0, 4, 1, 3, 1, 2, 4, 3, 1, 4, 0, 2, 3, 4, 4]
  have h2 : ofCoeffs 5 F ∣ X^(5^2)-ofCoeffs 5 r2 :=
    next_power_as 5 1 2 (by decide) F r1 r2
      [(true,[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],[]),(true,[4, 1, 2, 4, 3, 2, 0, 0, 0, 0, 4, 3, 1, 2, 4, 2],[1, 2, 4, 3, 1]),(false,[1, 0, 4, 1, 3, 1, 2, 4, 3, 1, 4, 0, 2, 3, 4, 4],[4, 2, 2, 0, 2])] h1 trace16_2
  have c2 : IsCoprime (ofCoeffs 5 F) (X^(5^2)-X) :=
    coprime_frobenius_of_remainder 5 (5^2) F r2 [1, 4, 4, 1, 3, 1, 2, 4, 3, 1, 4, 0, 2, 3, 4, 4] [1, 0, 3, 2, 0, 3, 3, 3, 3, 1, 4, 1, 4, 2, 2] [0, 3, 0, 0, 3, 0, 3, 2, 4, 3, 0, 4, 0, 0, 4, 2]
      h2 bez16_2 shift16_2
  let r3 : List ℕ := [3, 4, 3, 2, 1, 2, 2, 2, 4, 4, 2, 4, 0, 3, 0, 2]
  have h3 : ofCoeffs 5 F ∣ X^(5^3)-ofCoeffs 5 r3 :=
    next_power_as 5 2 3 (by decide) F r2 r3
      [(true,[1, 4, 1, 2, 3, 4, 1, 1, 1, 2, 2, 4, 3, 4, 2, 3],[0, 1, 0, 0, 4, 3, 1, 1, 0, 3, 0, 0, 0, 0, 1]),(true,[2, 4, 2, 0, 3, 0, 4, 4, 2, 3, 3, 2, 4, 4, 2, 2],[4, 1, 4, 4, 2, 3, 1, 2, 0, 0, 4, 4, 0, 4, 4]),(false,[3, 4, 3, 2, 1, 2, 2, 2, 4, 4, 2, 4, 0, 3, 0, 2],[4, 2, 3, 0, 0, 0, 4, 1, 3, 3, 1, 2, 0, 0, 3])] h2 trace16_3
  have c3 : IsCoprime (ofCoeffs 5 F) (X^(5^3)-X) :=
    coprime_frobenius_of_remainder 5 (5^3) F r3 [3, 3, 3, 2, 1, 2, 2, 2, 4, 4, 2, 4, 0, 3, 0, 2] [2, 2, 4, 3, 4, 2, 4, 3, 1, 1, 0, 0, 0, 0, 1] [3, 0, 1, 0, 3, 2, 4, 4, 1, 3, 3, 3, 4, 2, 4, 2]
      h3 bez16_3 shift16_3
  let r4 : List ℕ := [2, 3, 1, 2, 4, 2, 1, 2, 4, 3, 3, 0, 0, 0, 0, 3]
  have h4 : ofCoeffs 5 F ∣ X^(5^4)-ofCoeffs 5 r4 :=
    next_power_as 5 3 4 (by decide) F r3 r4
      [(true,[1, 0, 1, 2, 2, 4, 1, 4, 0, 4, 4, 0, 0, 0, 2, 2],[3, 3, 2, 0, 4, 2, 1, 2, 1, 0, 2, 4, 3, 2, 4]),(true,[0, 2, 3, 2, 2, 0, 4, 1, 4, 0, 2, 0, 1],[1, 1, 2, 3, 2, 2, 3, 2, 0, 0, 1, 2, 4, 0, 4]),(false,[2, 3, 1, 2, 4, 2, 1, 2, 4, 3, 3, 0, 0, 0, 0, 3],[3, 2, 2, 3, 2, 3, 1, 3, 0, 0, 1, 2])] h3 trace16_4
  have c4 : IsCoprime (ofCoeffs 5 F) (X^(5^4)-X) :=
    coprime_frobenius_of_remainder 5 (5^4) F r4 [2, 2, 1, 2, 4, 2, 1, 2, 4, 3, 3, 0, 0, 0, 0, 3] [2, 4, 1, 1, 0, 4, 4, 1, 3, 4, 4, 0, 4, 0, 4] [2, 4, 3, 4, 3, 4, 1, 3, 1, 3, 1, 2, 4, 2, 4, 2]
      h4 bez16_4 shift16_4
  let r5 : List ℕ := [3, 0, 0, 0, 4, 0, 0, 0, 0, 2, 2, 0, 0, 0, 1, 3]
  have h5 : ofCoeffs 5 F ∣ X^(5^5)-ofCoeffs 5 r5 :=
    next_power_as 5 4 5 (by decide) F r4 r5
      [(true,[3, 1, 3, 3, 0, 2, 0, 2, 3, 4, 1, 2, 4, 3, 1],[1, 4, 2, 2, 0, 3, 0, 3, 2, 1, 4, 3, 1, 2, 4]),(true,[3, 1, 3, 4, 0, 1, 4, 2, 1, 2, 3, 3, 4, 2, 3],[1, 3, 0, 0, 0, 3, 2, 4, 0, 0, 4, 4, 1]),(false,[3, 0, 0, 0, 4, 0, 0, 0, 0, 2, 2, 0, 0, 0, 1, 3],[3, 0, 2, 0, 0, 4, 4, 1, 1, 0, 2, 1, 3, 4])] h4 trace16_5
  have c5 : IsCoprime (ofCoeffs 5 F) (X^(5^5)-X) :=
    coprime_frobenius_of_remainder 5 (5^5) F r5 [3, 4, 0, 0, 4, 0, 0, 0, 0, 2, 2, 0, 0, 0, 1, 3] [0, 1, 2, 0, 0, 2, 3, 3, 2, 4, 3, 4, 3, 2] [2, 2, 1, 4, 2, 4, 4, 3, 2, 3, 2, 4, 2, 4, 1]
      h5 bez16_5 shift16_5
  let r6 : List ℕ := [2, 3, 3, 1, 2, 1, 2, 3, 1, 3, 2, 0, 0, 1, 2, 0]
  have h6 : ofCoeffs 5 F ∣ X^(5^6)-ofCoeffs 5 r6 :=
    next_power_as 5 5 6 (by decide) F r5 r6
      [(true,[4, 0, 0, 3, 1, 2, 0, 0, 4, 4, 4, 0, 0, 2, 0, 2],[0, 0, 0, 2, 4, 0, 0, 0, 0, 3, 0, 0, 0, 3, 4]),(true,[1, 2, 4, 2, 4, 1, 1, 1, 3, 2, 2, 3, 0, 2, 3, 3],[0, 3, 0, 2, 0, 0, 0, 1, 3, 2, 0, 2, 4, 2, 4]),(false,[2, 3, 3, 1, 2, 1, 2, 3, 1, 3, 2, 0, 0, 1, 2],[1, 1, 2, 1, 2, 0, 3, 2, 3, 3, 4, 0, 1, 4, 4])] h5 trace16_6
  have c6 : IsCoprime (ofCoeffs 5 F) (X^(5^6)-X) :=
    coprime_frobenius_of_remainder 5 (5^6) F r6 [2, 2, 3, 1, 2, 1, 2, 3, 1, 3, 2, 0, 0, 1, 2, 0] [1, 2, 2, 4, 3, 1, 1, 0, 4, 0, 0, 3, 3] [0, 3, 4, 0, 2, 4, 1, 2, 2, 3, 0, 4, 2, 0, 1]
      h6 bez16_6 shift16_6
  let r7 : List ℕ := [3, 4, 4, 3, 2, 1, 2, 4, 2, 2, 4, 1, 2, 0, 2, 4]
  have h7 : ofCoeffs 5 F ∣ X^(5^7)-ofCoeffs 5 r7 :=
    next_power_as 5 6 7 (by decide) F r6 r7
      [(true,[2, 3, 2, 1, 1, 4, 4, 3, 3, 4, 1, 1, 3, 2, 1, 3],[2, 0, 4, 3, 1, 4, 4, 4, 4, 2, 4, 1, 4]),(true,[4, 3, 1, 4, 3, 1, 1, 1, 1, 0, 4, 3, 1, 0, 2, 1],[0, 4, 3, 1, 4, 2, 1, 1, 2, 1, 0, 3, 2, 3, 4]),(false,[3, 4, 4, 3, 2, 1, 2, 4, 2, 2, 4, 1, 2, 0, 2, 4],[0, 4, 1, 4, 2, 4, 2, 2, 1, 0, 2, 0, 1, 2])] h6 trace16_7
  have c7 : IsCoprime (ofCoeffs 5 F) (X^(5^7)-X) :=
    coprime_frobenius_of_remainder 5 (5^7) F r7 [3, 3, 4, 3, 2, 1, 2, 4, 2, 2, 4, 1, 2, 0, 2, 4] [2, 2, 1, 3, 2, 4, 0, 3, 4, 4, 3, 3, 0, 1, 2] [3, 0, 1, 1, 3, 2, 0, 1, 0, 3, 0, 3, 2, 0, 4, 2]
      h7 bez16_7 shift16_7
  let r8 : List ℕ := [3, 0, 0, 0, 4, 2, 0, 0, 0, 2, 4, 0, 0, 0, 3, 4]
  have h8 : ofCoeffs 5 F ∣ X^(5^8)-ofCoeffs 5 r8 :=
    next_power_as 5 7 8 (by decide) F r7 r8
      [(true,[4, 2, 4, 2, 1, 0, 4, 1, 3, 0, 4, 1, 2, 1, 4, 3],[0, 2, 2, 4, 3, 0, 4, 3, 1, 4, 3, 4, 1, 4, 1]),(true,[0, 4, 1, 4, 2, 3, 0, 2, 3, 1, 0, 2, 3, 2, 3],[1, 0, 0, 3, 4, 3, 0, 1, 3, 1, 3, 0, 0, 1, 4]),(false,[3, 0, 0, 0, 4, 2, 0, 0, 0, 2, 4, 0, 0, 0, 3, 4],[2, 3, 3, 1, 2, 1, 2, 0, 2, 0, 3, 1, 0, 2])] h7 trace16_8
  have c8 : IsCoprime (ofCoeffs 5 F) (X^(5^8)-X) :=
    coprime_frobenius_of_remainder 5 (5^8) F r8 [3, 4, 0, 0, 4, 2, 0, 0, 0, 2, 4, 0, 0, 0, 3, 4] [0, 0, 4, 0, 1, 0, 3, 0, 3, 1, 2, 0, 2, 0, 1] [2, 4, 0, 4, 0, 1, 0, 3, 0, 3, 1, 2, 0, 2, 0, 1]
      h8 bez16_8 shift16_8
  rw [source16]
  apply irreducible_rat_of_checks 5 16 (by norm_num) coeffs16 F monic16 degree16
    coeffCheck16 (by decide)
  exact close8 c1 c2 c3 c4 c5 c6 c7 c8

end FibonomialFinite

namespace FibonomialFinite
open FiniteFieldEval FiniteFieldTrace
theorem coeffCheck18 : List.Forall₂ (fun (z : ℤ) (a : ℕ) => z%(367:ℤ)=(a:ℤ)) coeffs18 [1, 15, 100, 172, 353, 339, 102, 170, 336, 47, 336, 170, 102, 339, 353, 172, 100, 15, 1] := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem trace18_1 : traceCheck 367 [1, 15, 100, 172, 353, 339, 102, 170, 336, 47, 336, 170, 102, 339, 353, 172, 100, 15, 1] [0, 1] 367 [322, 109, 31, 336, 304, 309, 214, 37, 33, 154, 23, 172, 360, 331, 242, 320, 239, 196]
    [(true,[0, 0, 1],[]),(true,[0, 0, 0, 0, 1],[]),(false,[0, 0, 0, 0, 0, 1],[]),(true,[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],[]),(false,[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],[]),(true,[233, 5, 185, 65, 8, 301, 202, 166, 312, 359, 220, 362, 257, 350, 246, 211, 71, 180],[134, 187, 125, 352, 1]),(true,[141, 192, 236, 32, 132, 215, 347, 205, 364, 123, 105, 346, 210, 9, 301, 101, 233, 265],[199, 254, 266, 52, 283, 305, 218, 321, 244, 353, 40, 68, 82, 365, 164, 145, 104]),(false,[102, 203, 116, 164, 72, 212, 343, 71, 346, 20, 264, 196, 107, 290, 49, 229, 25, 295],[265]),(true,[274, 149, 35, 358, 218, 199, 269, 213, 236, 278, 20, 110, 208, 17, 334, 338, 286, 232],[221, 147, 163, 81, 122, 236, 153, 97, 184, 182, 12, 248, 337, 184, 241, 114, 46]),(false,[135, 97, 70, 134, 303, 108, 23, 98, 65, 342, 130, 216, 301, 98, 329, 66, 259, 109],[232]),(true,[7, 135, 121, 117, 116, 267, 176, 31, 297, 166, 317, 38, 38, 311, 339, 320, 125, 329],[235, 143, 341, 84, 140, 357, 199, 86, 55, 23, 293, 306, 178, 191, 344, 91, 137]),(false,[38, 210, 265, 51, 319, 153, 106, 30, 321, 248, 89, 171, 244, 75, 146, 269, 83, 328],[329]),(true,[50, 127, 2, 41, 150, 33, 347, 106, 67, 96, 115, 179, 172, 346, 353, 335, 137, 45],[293, 61, 259, 71, 176, 26, 248, 342, 149, 19, 254, 278, 60, 226, 94, 71, 53]),(false,[322, 109, 31, 336, 304, 309, 214, 37, 33, 154, 23, 172, 360, 331, 242, 320, 239, 196],[45])] = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem bez18_1 : bezoutCheck 367 [1, 15, 100, 172, 353, 339, 102, 170, 336, 47, 336, 170, 102, 339, 353, 172, 100, 15, 1] [322, 108, 31, 336, 304, 309, 214, 37, 33, 154, 23, 172, 360, 331, 242, 320, 239, 196] [54, 133, 160, 60, 202, 134, 304, 121, 76, 89, 146, 37, 123, 98, 105, 62, 212] [254, 182, 168, 217, 285, 362, 261, 299, 248, 34, 193, 290, 88, 133, 1, 302, 217, 306] = true := by decide +kernel
theorem shift18_1 : equalCheck 367 (addCoeffs 367 [322, 108, 31, 336, 304, 309, 214, 37, 33, 154, 23, 172, 360, 331, 242, 320, 239, 196] [0,1]) [322, 109, 31, 336, 304, 309, 214, 37, 33, 154, 23, 172, 360, 331, 242, 320, 239, 196] = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem trace18_2 : traceCheck 367 [1, 15, 100, 172, 353, 339, 102, 170, 336, 47, 336, 170, 102, 339, 353, 172, 100, 15, 1] [322, 109, 31, 336, 304, 309, 214, 37, 33, 154, 23, 172, 360, 331, 242, 320, 239, 196] 367 [137, 298, 289, 313, 104, 156, 359, 344, 239, 249, 220, 277, 22, 38, 74, 134, 185, 105]
    [(true,[3, 146, 181, 100, 261, 155, 62, 287, 145, 100, 251, 293, 172, 348, 54, 232, 9, 329],[187, 84, 327, 312, 314, 188, 117, 301, 275, 211, 81, 277, 339, 35, 257, 53, 248]),(true,[343, 227, 138, 214, 187, 346, 55, 155, 24, 76, 341, 4, 194, 275, 167, 285, 187, 185],[33, 154, 139, 350, 181, 137, 297, 108, 284, 23, 12, 78, 56, 125, 352, 43, 343]),(false,[298, 80, 254, 56, 14, 128, 128, 53, 121, 5, 203, 317, 16, 54, 130, 63, 270, 55],[48, 315, 303, 31, 208, 270, 309, 313, 58, 190, 21, 93, 257, 174, 88, 121, 294]),(true,[254, 30, 257, 198, 127, 173, 197, 196, 200, 35, 227, 28, 263, 105, 240, 183, 303, 2],[103, 230, 280, 276, 58, 311, 292, 69, 113, 299, 274, 203, 52, 3, 344, 106, 89]),(false,[321, 165, 67, 290, 61, 223, 218, 208, 199, 340, 119, 331, 110, 100, 69, 151, 219, 151],[360, 219, 230, 201, 312, 48, 50, 197, 334, 308, 244, 336, 159, 350, 174, 37, 25]),(true,[268, 68, 231, 15, 74, 21, 145, 139, 47, 13, 159, 237, 84, 95, 26, 254, 129, 202],[13, 338, 147, 113, 336, 90, 181, 183, 115, 122, 364, 168, 110, 149, 279, 107, 47]),(true,[132, 238, 213, 222, 183, 31, 239, 83, 312, 325, 235, 266, 189, 241, 292, 104, 237, 93],[127, 174, 248, 307, 260, 261, 263, 266, 59, 255, 112, 277, 96, 271, 253, 98, 67]),(false,[326, 226, 127, 204, 253, 126, 46, 117, 257, 195, 246, 272, 35, 133, 39, 170, 169, 205],[340, 187, 32, 305, 66, 192, 181, 341, 214, 40, 178, 200, 199, 338, 138, 45, 245]),(true,[289, 112, 59, 9, 143, 225, 141, 146, 114, 272, 305, 297, 124, 74, 224, 348, 236, 214],[291, 112, 281, 156, 347, 40, 39, 341, 44, 268, 15, 253, 341, 161, 153, 58, 187]),(false,[325, 71, 72, 83, 281, 43, 293, 49, 217, 291, 189, 227, 21, 218, 121, 124, 257, 170],[249, 268, 163, 315, 328, 86, 253, 174, 69, 238, 240, 122, 339, 66, 85, 25, 106]),(true,[337, 61, 256, 363, 340, 58, 332, 211, 139, 305, 177, 109, 277, 362, 242, 11, 351, 162],[326, 95, 311, 180, 298, 296, 201, 74, 58, 223, 356, 239, 49, 91, 287, 328, 274]),(false,[238, 102, 281, 351, 197, 224, 222, 96, 98, 284, 22, 168, 264, 259, 102, 73, 69, 292],[11, 324, 69, 365, 22, 27, 9, 159, 91, 211, 262, 175, 64, 247, 43, 69, 190]),(true,[92, 338, 178, 275, 52, 124, 78, 185, 140, 251, 189, 256, 156, 229, 64, 26, 26, 364],[34, 361, 111, 315, 226, 172, 254, 179, 212, 282, 204, 59, 276, 241, 12, 328, 120]),(false,[137, 298, 289, 313, 104, 156, 359, 344, 239, 249, 220, 277, 22, 38, 74, 134, 185, 105],[127, 322, 286, 46, 306, 125, 94, 218, 58, 336, 127, 93, 295, 241, 349, 354, 146])] = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem bez18_2 : bezoutCheck 367 [1, 15, 100, 172, 353, 339, 102, 170, 336, 47, 336, 170, 102, 339, 353, 172, 100, 15, 1] [137, 297, 289, 313, 104, 156, 359, 344, 239, 249, 220, 277, 22, 38, 74, 134, 185, 105] [348, 51, 277, 258, 247, 172, 228, 260, 134, 342, 359, 24, 205, 99, 329, 78, 119] [335, 347, 310, 204, 15, 198, 120, 86, 98, 353, 306, 178, 61, 201, 31, 213, 293, 268] = true := by decide +kernel
theorem shift18_2 : equalCheck 367 (addCoeffs 367 [137, 297, 289, 313, 104, 156, 359, 344, 239, 249, 220, 277, 22, 38, 74, 134, 185, 105] [0,1]) [137, 298, 289, 313, 104, 156, 359, 344, 239, 249, 220, 277, 22, 38, 74, 134, 185, 105] = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem trace18_3 : traceCheck 367 [1, 15, 100, 172, 353, 339, 102, 170, 336, 47, 336, 170, 102, 339, 353, 172, 100, 15, 1] [137, 298, 289, 313, 104, 156, 359, 344, 239, 249, 220, 277, 22, 38, 74, 134, 185, 105] 367 [152, 78, 4, 242, 172, 68, 250, 281, 81, 77, 331, 363, 257, 12, 84, 132, 354, 47]
    [(true,[9, 5, 158, 325, 106, 163, 325, 139, 11, 11, 140, 108, 31, 206, 110, 178, 140, 167],[43, 262, 324, 126, 241, 43, 52, 199, 217, 233, 236, 102, 59, 144, 61, 90, 15]),(true,[273, 35, 286, 29, 248, 140, 264, 76, 27, 234, 157, 134, 66, 177, 187, 262, 274, 263],[175, 366, 145, 182, 219, 56, 109, 155, 111, 147, 18, 276, 350, 296, 76, 196, 364]),(false,[206, 78, 95, 364, 156, 97, 57, 188, 107, 82, 214, 157, 265, 103, 57, 116, 45, 8],[128, 108, 224, 324, 43, 349, 166, 1, 295, 364, 351, 3, 143, 302, 92, 106, 90]),(true,[315, 359, 336, 365, 256, 47, 254, 300, 111, 220, 126, 255, 287, 270, 347, 146, 330, 140],[283, 7, 335, 289, 62, 36, 61, 117, 242, 144, 289, 43, 94, 55, 347, 127, 64]),(false,[201, 62, 155, 119, 274, 210, 117, 276, 18, 265, 274, 250, 18, 245, 113, 128, 184, 13],[15, 3, 129, 363, 148, 110, 194, 58, 247, 143, 319, 306, 362, 193, 93, 62, 20]),(true,[353, 91, 193, 267, 148, 312, 94, 358, 351, 32, 28, 239, 170, 86, 98, 334, 323, 88],[45, 303, 31, 27, 205, 0, 61, 264, 328, 192, 59, 248, 64, 41, 128, 47, 169]),(true,[336, 187, 229, 183, 235, 32, 94, 292, 286, 323, 39, 199, 67, 338, 203, 182, 76, 350],[227, 99, 116, 271, 202, 352, 242, 20, 85, 158, 175, 31, 336, 153, 207, 142, 37]),(false,[254, 74, 11, 31, 81, 131, 174, 273, 48, 161, 130, 31, 284, 311, 94, 261, 17, 337],[270, 146, 128, 161, 200, 282, 106, 231, 204, 225, 26, 13, 201, 295, 216, 48, 50]),(true,[212, 149, 15, 72, 193, 45, 317, 187, 101, 359, 293, 215, 235, 54, 183, 136, 355, 183],[79, 292, 237, 321, 327, 364, 85, 275, 78, 91, 190, 106, 304, 83, 127, 160, 166]),(false,[137, 227, 265, 78, 186, 1, 14, 188, 356, 344, 73, 272, 93, 340, 285, 164, 125, 103],[281, 242, 128, 43, 233, 286, 39, 88, 89, 314, 274, 107, 153, 309, 28, 169, 131]),(true,[267, 171, 265, 277, 145, 49, 182, 202, 250, 140, 350, 239, 85, 352, 291, 110, 94, 217],[152, 293, 51, 52, 282, 193, 124, 311, 110, 13, 247, 199, 282, 132, 219, 203, 333]),(false,[278, 102, 184, 106, 73, 157, 9, 366, 179, 330, 313, 357, 187, 144, 96, 318, 15, 295],[335, 244, 100, 32, 330, 177, 97, 46, 158, 2, 229, 16, 350, 129, 160, 5, 31]),(true,[213, 82, 72, 43, 74, 44, 291, 201, 107, 219, 235, 269, 357, 227, 148, 345, 42, 185],[1, 97, 247, 277, 190, 137, 103, 345, 31, 126, 52, 53, 31, 177, 290, 86, 46]),(false,[152, 78, 4, 242, 172, 68, 250, 281, 81, 77, 331, 363, 257, 12, 84, 132, 354, 47],[36, 323, 62, 246, 40, 263, 110, 269, 44, 109, 363, 39, 136, 120, 177, 123, 341])] = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem bez18_3 : bezoutCheck 367 [1, 15, 100, 172, 353, 339, 102, 170, 336, 47, 336, 170, 102, 339, 353, 172, 100, 15, 1] [152, 77, 4, 242, 172, 68, 250, 281, 81, 77, 331, 363, 257, 12, 84, 132, 354, 47] [349, 91, 26, 314, 127, 80, 196, 58, 252, 1, 125, 71, 305, 115, 27, 149, 67] [46, 299, 48, 343, 56, 39, 266, 241, 27, 75, 85, 40, 162, 100, 46, 33, 44, 22] = true := by decide +kernel
theorem shift18_3 : equalCheck 367 (addCoeffs 367 [152, 77, 4, 242, 172, 68, 250, 281, 81, 77, 331, 363, 257, 12, 84, 132, 354, 47] [0,1]) [152, 78, 4, 242, 172, 68, 250, 281, 81, 77, 331, 363, 257, 12, 84, 132, 354, 47] = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem trace18_4 : traceCheck 367 [1, 15, 100, 172, 353, 339, 102, 170, 336, 47, 336, 170, 102, 339, 353, 172, 100, 15, 1] [152, 78, 4, 242, 172, 68, 250, 281, 81, 77, 331, 363, 257, 12, 84, 132, 354, 47] 367 [315, 86, 85, 234, 49, 42, 131, 149, 147, 35, 250, 262, 338, 359, 320, 46, 9, 329]
    [(true,[165, 284, 153, 2, 13, 64, 120, 225, 196, 93, 141, 352, 221, 117, 165, 255, 268, 263],[185, 101, 344, 319, 110, 319, 324, 244, 276, 112, 286, 199, 282, 173, 220, 141, 7]),(true,[157, 5, 244, 239, 49, 314, 165, 235, 339, 87, 18, 36, 110, 199, 309, 179, 129, 277],[277, 12, 262, 53, 302, 182, 261, 173, 315, 100, 205, 190, 208, 347, 173, 14, 173]),(false,[158, 115, 312, 130, 74, 360, 48, 330, 253, 237, 125, 68, 19, 352, 117, 117, 110, 106],[218, 79, 129, 38, 5, 16, 307, 63, 287, 134, 210, 272, 8, 180, 228, 219, 174]),(true,[96, 88, 319, 168, 292, 308, 157, 181, 347, 269, 296, 79, 119, 205, 322, 312, 230, 226],[279, 138, 54, 162, 98, 235, 73, 6, 273, 178, 79, 266, 124, 117, 146, 112, 226]),(false,[197, 248, 332, 212, 202, 314, 5, 273, 337, 101, 205, 62, 62, 130, 364, 16, 70, 309],[82, 302, 102, 64, 283, 347, 180, 201, 146, 292, 357, 365, 316, 259, 73, 113, 346]),(true,[312, 131, 22, 353, 191, 23, 151, 318, 301, 277, 219, 333, 37, 68, 149, 64, 318, 301],[329, 162, 251, 272, 115, 160, 149, 359, 293, 158, 331, 150, 112, 19, 349, 140, 61]),(true,[69, 290, 342, 316, 37, 239, 57, 78, 207, 344, 1, 237, 314, 126, 348, 279, 104, 1],[20, 47, 317, 332, 281, 343, 138, 68, 264, 107, 133, 191, 252, 4, 299, 215, 319]),(false,[305, 244, 326, 325, 106, 93, 220, 65, 1, 221, 269, 65, 92, 68, 24, 243, 159, 309],[274, 334, 306, 150, 329, 62, 44, 193, 38, 59, 250, 276, 42, 220, 60, 133, 47]),(true,[161, 153, 160, 54, 302, 102, 7, 51, 4, 220, 27, 308, 277, 205, 97, 49, 94, 252],[13, 224, 346, 94, 180, 15, 145, 266, 21, 284, 74, 98, 331, 312, 256, 92, 61]),(false,[4, 27, 117, 324, 148, 317, 170, 77, 261, 243, 273, 363, 178, 127, 81, 86, 358, 120],[246, 168, 119, 142, 242, 7, 85, 57, 189, 298, 148, 283, 320, 127, 355, 9, 100]),(true,[361, 221, 344, 211, 199, 46, 353, 98, 315, 85, 51, 70, 305, 229, 170, 107, 219, 135],[22, 32, 109, 80, 194, 85, 164, 133, 88, 333, 247, 288, 249, 176, 138, 205, 87]),(false,[319, 161, 294, 196, 286, 363, 158, 310, 263, 329, 42, 4, 107, 183, 194, 9, 275, 307],[237, 48, 14, 255, 168, 351, 230, 354, 166, 250, 192, 205, 147, 65, 235, 342, 106]),(true,[339, 184, 161, 129, 110, 20, 227, 362, 360, 199, 185, 321, 159, 240, 150, 159, 80, 159],[130, 26, 294, 111, 185, 98, 27, 123, 147, 199, 104, 306, 6, 296, 19, 346, 297]),(false,[315, 86, 85, 234, 49, 42, 131, 149, 147, 35, 250, 262, 338, 359, 320, 46, 9, 329],[200, 311, 16, 155, 361, 293, 152, 194, 165, 54, 328, 272, 274, 146, 301, 65, 133])] = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem bez18_4 : bezoutCheck 367 [1, 15, 100, 172, 353, 339, 102, 170, 336, 47, 336, 170, 102, 339, 353, 172, 100, 15, 1] [315, 85, 85, 234, 49, 42, 131, 149, 147, 35, 250, 262, 338, 359, 320, 46, 9, 329] [319, 124, 89, 211, 182, 52, 142, 246, 198, 131, 92, 58, 318, 198, 16, 230, 346] [359, 286, 82, 68, 73, 63, 328, 104, 69, 351, 15, 115, 171, 243, 62, 87, 66, 125] = true := by decide +kernel
theorem shift18_4 : equalCheck 367 (addCoeffs 367 [315, 85, 85, 234, 49, 42, 131, 149, 147, 35, 250, 262, 338, 359, 320, 46, 9, 329] [0,1]) [315, 86, 85, 234, 49, 42, 131, 149, 147, 35, 250, 262, 338, 359, 320, 46, 9, 329] = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem trace18_5 : traceCheck 367 [1, 15, 100, 172, 353, 339, 102, 170, 336, 47, 336, 170, 102, 339, 353, 172, 100, 15, 1] [315, 86, 85, 234, 49, 42, 131, 149, 147, 35, 250, 262, 338, 359, 320, 46, 9, 329] 367 [120, 276, 281, 309, 202, 160, 236, 240, 2, 17, 275, 296, 189, 170, 41, 351, 66, 291]
    [(true,[156, 149, 350, 258, 64, 15, 214, 349, 232, 155, 37, 181, 196, 65, 27, 185, 169, 127],[346, 30, 223, 138, 11, 144, 348, 78, 46, 189, 11, 47, 311, 135, 175, 43, 343]),(true,[284, 262, 345, 249, 128, 164, 174, 35, 302, 252, 121, 244, 2, 93, 201, 190, 353, 366],[197, 332, 313, 99, 340, 184, 13, 29, 235, 338, 270, 207, 57, 16, 338, 272, 348]),(false,[322, 322, 155, 1, 42, 290, 113, 296, 139, 321, 37, 125, 212, 336, 4, 240, 347, 128],[324, 113, 354, 79, 252, 143, 308, 12, 221, 332, 330, 26, 99, 309, 156, 320, 38]),(true,[195, 341, 147, 237, 60, 149, 169, 361, 53, 180, 194, 170, 71, 271, 144, 59, 84, 106],[362, 114, 297, 88, 225, 228, 271, 331, 115, 339, 332, 96, 153, 181, 54, 148, 236]),(false,[155, 121, 245, 212, 179, 332, 318, 361, 13, 319, 181, 330, 223, 222, 86, 204, 189, 205],[348, 303, 135, 156, 59, 157, 114, 124, 114, 141, 315, 188, 6, 95, 284, 196, 9]),(true,[307, 118, 270, 63, 74, 339, 191, 320, 355, 33, 129, 3, 92, 74, 285, 344, 324, 334],[230, 178, 59, 275, 140, 231, 331, 263, 74, 247, 332, 134, 256, 4, 279, 184, 187]),(true,[325, 180, 349, 14, 73, 152, 277, 198, 277, 262, 331, 150, 123, 52, 337, 259, 253, 93],[339, 26, 100, 344, 71, 139, 300, 346, 4, 161, 147, 49, 289, 10, 34, 82, 355]),(false,[98, 285, 337, 179, 253, 211, 311, 65, 235, 313, 319, 180, 174, 279, 318, 347, 338, 307],[251, 227, 152, 191, 75, 165, 82, 184, 296, 267, 22, 200, 343, 169, 36, 193, 136]),(true,[163, 302, 296, 305, 201, 27, 285, 309, 53, 22, 57, 252, 49, 307, 282, 234, 43, 19],[266, 188, 121, 123, 27, 158, 198, 314, 15, 165, 65, 280, 140, 123, 277, 126, 297]),(false,[264, 246, 204, 73, 226, 10, 264, 207, 82, 220, 76, 339, 124, 25, 89, 159, 42, 91],[68, 351, 55, 24, 138, 79, 151, 40, 131, 169, 252, 282, 335, 76, 33, 192, 12]),(true,[305, 77, 114, 230, 287, 300, 343, 150, 332, 217, 172, 93, 258, 318, 318, 225, 264, 63],[28, 207, 362, 205, 242, 120, 350, 316, 159, 353, 221, 338, 106, 255, 270, 135, 207]),(false,[296, 294, 57, 101, 16, 25, 295, 41, 183, 260, 208, 153, 230, 265, 209, 257, 302, 69],[359, 32, 91, 170, 133, 9, 284, 147, 270, 227, 55, 135, 8, 332, 195, 21, 175]),(true,[152, 13, 7, 103, 206, 6, 194, 190, 258, 72, 305, 225, 275, 321, 166, 51, 2, 284],[118, 142, 180, 225, 231, 231, 81, 187, 161, 220, 318, 255, 302, 12, 134, 355, 357]),(false,[120, 276, 281, 309, 202, 160, 236, 240, 2, 17, 275, 296, 189, 170, 41, 351, 66, 291],[50, 360, 57, 101, 48, 289, 314, 160, 106, 266, 156, 18, 193, 85, 93, 311, 218])] = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem bez18_5 : bezoutCheck 367 [1, 15, 100, 172, 353, 339, 102, 170, 336, 47, 336, 170, 102, 339, 353, 172, 100, 15, 1] [120, 275, 281, 309, 202, 160, 236, 240, 2, 17, 275, 296, 189, 170, 41, 351, 66, 291] [83, 68, 146, 79, 273, 295, 168, 330, 290, 96, 59, 88, 11, 225, 360, 231, 64] [140, 338, 250, 96, 228, 89, 259, 85, 227, 158, 229, 237, 292, 38, 234, 25, 160, 194] = true := by decide +kernel
theorem shift18_5 : equalCheck 367 (addCoeffs 367 [120, 275, 281, 309, 202, 160, 236, 240, 2, 17, 275, 296, 189, 170, 41, 351, 66, 291] [0,1]) [120, 276, 281, 309, 202, 160, 236, 240, 2, 17, 275, 296, 189, 170, 41, 351, 66, 291] = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem trace18_6 : traceCheck 367 [1, 15, 100, 172, 353, 339, 102, 170, 336, 47, 336, 170, 102, 339, 353, 172, 100, 15, 1] [120, 276, 281, 309, 202, 160, 236, 240, 2, 17, 275, 296, 189, 170, 41, 351, 66, 291] 367 [78, 73, 236, 29, 220, 195, 42, 233, 44, 295, 364, 307, 259, 119, 181, 57, 205, 154]
    [(true,[340, 236, 66, 0, 226, 67, 175, 230, 156, 253, 174, 254, 253, 9, 267, 114, 34, 222],[114, 69, 96, 208, 275, 323, 232, 129, 128, 233, 162, 198, 123, 6, 303, 216, 271]),(true,[12, 45, 247, 83, 117, 305, 33, 3, 115, 173, 83, 245, 173, 315, 203, 68, 23, 127],[350, 311, 109, 157, 285, 9, 228, 264, 212, 48, 134, 142, 305, 301, 62, 294, 106]),(false,[168, 83, 110, 214, 30, 317, 194, 183, 125, 227, 12, 274, 220, 156, 98, 203, 42, 63],[171, 192, 19, 233, 17, 239, 233, 236, 0, 282, 241, 32, 325, 36, 333, 210, 257]),(true,[323, 35, 309, 236, 334, 263, 106, 181, 242, 268, 289, 44, 168, 244, 264, 37, 148, 6],[9, 193, 109, 284, 332, 136, 270, 170, 49, 289, 6, 286, 349, 144, 17, 73, 299]),(false,[355, 199, 36, 294, 333, 5, 55, 349, 287, 123, 318, 15, 227, 183, 8, 320, 157, 21],[237, 46, 41, 79, 260, 212, 163, 63, 20, 224, 114, 109, 54, 105, 338, 25, 278]),(true,[328, 181, 197, 306, 201, 234, 132, 289, 240, 239, 274, 33, 288, 217, 275, 51, 59, 69],[183, 5, 347, 246, 27, 86, 334, 185, 232, 2, 61, 344, 95, 202, 176, 346, 74]),(true,[190, 139, 310, 164, 201, 346, 272, 159, 286, 74, 60, 352, 49, 251, 58, 85, 226, 352],[230, 276, 221, 295, 168, 129, 74, 257, 85, 178, 334, 59, 297, 344, 175, 218, 357]),(false,[256, 302, 248, 97, 73, 163, 22, 196, 274, 219, 309, 285, 286, 221, 267, 338, 256, 232],[157, 36, 164, 294, 88, 203, 285, 4, 62, 284, 250, 291, 255, 318, 168, 333, 39]),(true,[353, 11, 324, 119, 25, 88, 17, 79, 319, 226, 283, 260, 95, 333, 42, 245, 261, 72],[224, 49, 211, 72, 53, 251, 107, 64, 24, 358, 94, 318, 42, 211, 147, 283, 242]),(false,[324, 359, 160, 136, 322, 309, 232, 37, 37, 245, 305, 115, 308, 95, 149, 94, 37, 102],[198, 366, 54, 39, 50, 251, 132, 206, 320, 38, 65, 72, 16, 110, 299, 202, 33]),(true,[10, 275, 117, 120, 358, 197, 180, 219, 102, 198, 265, 208, 247, 258, 23, 342, 271, 92],[4, 353, 310, 36, 62, 272, 219, 233, 133, 42, 162, 7, 225, 47, 28, 123, 128]),(false,[134, 40, 133, 116, 87, 323, 118, 327, 50, 129, 230, 353, 332, 296, 271, 92, 239, 70],[332, 279, 182, 305, 199, 115, 235, 281, 279, 337, 101, 317, 335, 47, 20, 74, 348]),(true,[268, 33, 74, 366, 106, 89, 5, 225, 176, 173, 193, 366, 223, 206, 72, 226, 327, 237],[72, 65, 2, 61, 357, 180, 33, 132, 217, 206, 277, 295, 140, 116, 37, 330, 129]),(false,[78, 73, 236, 29, 220, 195, 42, 233, 44, 295, 364, 307, 259, 119, 181, 57, 205, 154],[153, 325, 219, 347, 340, 299, 133, 283, 350, 264, 328, 118, 55, 59, 83, 33, 338])] = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem bez18_6 : bezoutCheck 367 [1, 15, 100, 172, 353, 339, 102, 170, 336, 47, 336, 170, 102, 339, 353, 172, 100, 15, 1] [78, 72, 236, 29, 220, 195, 42, 233, 44, 295, 364, 307, 259, 119, 181, 57, 205, 154] [84, 264, 158, 149, 56, 297, 224, 266, 242, 191, 209, 294, 165, 29, 106, 322, 218] [333, 153, 27, 338, 32, 185, 65, 293, 65, 210, 344, 18, 188, 47, 161, 142, 33, 194] = true := by decide +kernel
theorem shift18_6 : equalCheck 367 (addCoeffs 367 [78, 72, 236, 29, 220, 195, 42, 233, 44, 295, 364, 307, 259, 119, 181, 57, 205, 154] [0,1]) [78, 73, 236, 29, 220, 195, 42, 233, 44, 295, 364, 307, 259, 119, 181, 57, 205, 154] = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem trace18_7 : traceCheck 367 [1, 15, 100, 172, 353, 339, 102, 170, 336, 47, 336, 170, 102, 339, 353, 172, 100, 15, 1] [78, 73, 236, 29, 220, 195, 42, 233, 44, 295, 364, 307, 259, 119, 181, 57, 205, 154] 367 [59, 9, 66, 222, 26, 266, 40, 47, 314, 56, 366, 80, 235, 38, 124, 342, 322, 342]
    [(true,[6, 182, 157, 257, 188, 211, 0, 208, 163, 285, 266, 55, 45, 76, 269, 19, 177, 62],[206, 42, 206, 38, 290, 256, 66, 164, 240, 314, 335, 190, 323, 5, 128, 266, 228]),(true,[173, 44, 12, 58, 170, 193, 8, 249, 123, 314, 214, 0, 266, 131, 96, 106, 119, 44],[230, 158, 84, 251, 119, 247, 93, 224, 162, 274, 326, 25, 309, 213, 364, 254, 174]),(false,[318, 350, 355, 75, 309, 209, 5, 55, 266, 262, 218, 15, 217, 195, 102, 317, 94, 257],[331, 103, 67, 199, 253, 9, 73, 243, 196, 11, 291, 239, 306, 205, 1, 207, 170]),(true,[33, 165, 48, 71, 366, 180, 108, 287, 136, 163, 40, 188, 109, 204, 76, 132, 294, 318],[166, 112, 19, 293, 229, 2, 170, 177, 82, 220, 72, 307, 156, 112, 196, 37, 356]),(false,[341, 168, 173, 64, 303, 228, 317, 138, 11, 148, 289, 164, 357, 250, 216, 360, 278, 45],[31, 333, 262, 74, 174, 122, 289, 357, 104, 311, 60, 171, 177, 284, 323, 153, 161]),(true,[350, 47, 25, 319, 321, 151, 269, 324, 302, 129, 62, 32, 153, 313, 270, 270, 74, 313],[326, 273, 124, 77, 328, 298, 84, 213, 92, 217, 134, 39, 182, 359, 354, 150, 190]),(true,[92, 209, 308, 176, 58, 229, 182, 284, 190, 126, 300, 123, 108, 202, 77, 249, 287, 223],[197, 9, 300, 121, 44, 26, 326, 159, 329, 261, 259, 14, 263, 65, 111, 15, 347]),(false,[33, 144, 355, 19, 34, 73, 146, 186, 47, 169, 300, 201, 154, 112, 233, 239, 281, 74],[170, 139, 82, 142, 59, 158, 238, 89, 314, 120, 81, 308, 63, 105, 140, 136, 211]),(true,[249, 105, 85, 290, 160, 328, 77, 12, 131, 158, 216, 110, 313, 269, 204, 158, 201, 311],[106, 102, 22, 308, 234, 313, 129, 179, 28, 363, 84, 60, 48, 5, 321, 185, 338]),(false,[143, 275, 38, 59, 233, 140, 227, 112, 35, 299, 192, 192, 54, 15, 269, 27, 296, 30],[195, 46, 350, 128, 204, 362, 120, 204, 203, 225, 239, 252, 18, 325, 223, 199, 184]),(true,[298, 97, 232, 129, 78, 92, 20, 259, 52, 13, 169, 295, 226, 168, 122, 284, 279, 200],[333, 158, 312, 259, 283, 118, 175, 94, 324, 288, 127, 252, 38, 335, 295, 223, 166]),(false,[230, 115, 153, 6, 209, 162, 171, 190, 33, 24, 191, 272, 356, 82, 73, 277, 261, 313],[260, 349, 259, 344, 323, 84, 269, 335, 109, 231, 179, 125, 222, 45, 253, 343, 339]),(true,[301, 51, 197, 319, 308, 130, 336, 40, 124, 345, 33, 11, 366, 79, 182, 38, 28, 29],[118, 66, 154, 351, 341, 165, 94, 232, 349, 256, 146, 300, 237, 362, 142, 4, 347]),(false,[59, 9, 66, 222, 26, 266, 40, 47, 314, 56, 366, 80, 235, 38, 124, 342, 322, 342],[298, 186, 217, 274, 315, 356, 336, 325, 321, 247, 99, 237, 148, 7, 361, 152, 62])] = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem bez18_7 : bezoutCheck 367 [1, 15, 100, 172, 353, 339, 102, 170, 336, 47, 336, 170, 102, 339, 353, 172, 100, 15, 1] [59, 8, 66, 222, 26, 266, 40, 47, 314, 56, 366, 80, 235, 38, 124, 342, 322, 342] [127, 16, 256, 89, 210, 94, 217, 328, 147, 359, 189, 162, 129, 231, 89, 265, 332] [284, 72, 158, 300, 98, 35, 175, 258, 186, 35, 284, 299, 156, 280, 113, 320, 227, 72] = true := by decide +kernel
theorem shift18_7 : equalCheck 367 (addCoeffs 367 [59, 8, 66, 222, 26, 266, 40, 47, 314, 56, 366, 80, 235, 38, 124, 342, 322, 342] [0,1]) [59, 9, 66, 222, 26, 266, 40, 47, 314, 56, 366, 80, 235, 38, 124, 342, 322, 342] = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem trace18_8 : traceCheck 367 [1, 15, 100, 172, 353, 339, 102, 170, 336, 47, 336, 170, 102, 339, 353, 172, 100, 15, 1] [59, 9, 66, 222, 26, 266, 40, 47, 314, 56, 366, 80, 235, 38, 124, 342, 322, 342] 367 [346, 311, 118, 329, 131, 309, 201, 127, 56, 297, 94, 7, 35, 212, 280, 181, 233, 121]
    [(true,[185, 252, 286, 183, 235, 55, 241, 209, 317, 277, 46, 178, 15, 354, 358, 343, 150, 38],[360, 181, 63, 185, 240, 46, 26, 131, 282, 324, 271, 163, 251, 70, 307, 215, 258]),(true,[331, 239, 56, 191, 55, 124, 112, 73, 65, 104, 354, 228, 269, 336, 261, 98, 78, 28],[130, 35, 135, 278, 136, 269, 23, 198, 218, 127, 198, 137, 347, 20, 82, 16, 343]),(false,[266, 47, 165, 234, 58, 108, 100, 77, 121, 225, 134, 3, 329, 145, 357, 238, 358, 167],[179, 35, 270, 67, 212, 214, 286, 204, 296, 61, 241, 209, 302, 205, 232, 317, 34]),(true,[341, 31, 365, 145, 281, 309, 106, 140, 185, 55, 195, 77, 334, 144, 49, 175, 97, 20],[318, 18, 302, 289, 8, 116, 305, 316, 360, 276, 261, 4, 59, 203, 242, 342, 364]),(false,[332, 46, 346, 280, 93, 107, 363, 258, 82, 5, 130, 295, 209, 59, 251, 312, 61, 98],[336, 179, 349, 307, 114, 30, 288, 146, 65, 314, 150, 195, 324, 275, 155, 138, 234]),(true,[47, 213, 223, 236, 103, 18, 14, 165, 40, 352, 344, 191, 290, 83, 309, 254, 319, 49],[77, 183, 258, 70, 141, 336, 357, 220, 85, 263, 172, 309, 27, 29, 80, 16, 62]),(true,[28, 133, 146, 32, 2, 173, 115, 155, 255, 263, 10, 34, 259, 240, 268, 167, 258, 10],[346, 19, 105, 214, 277, 286, 341, 135, 298, 346, 365, 296, 296, 270, 53, 18, 199]),(false,[46, 163, 29, 106, 212, 213, 64, 201, 13, 346, 138, 236, 211, 234, 348, 302, 303, 254],[138, 361, 122, 97, 33, 151, 104, 210, 303, 98, 152, 135, 353, 342, 64, 153, 117]),(true,[222, 260, 303, 97, 183, 280, 326, 107, 30, 328, 232, 236, 277, 321, 35, 344, 260, 210],[59, 272, 237, 226, 20, 39, 335, 57, 212, 311, 191, 333, 64, 94, 48, 190, 291]),(false,[201, 63, 107, 51, 163, 306, 332, 192, 347, 256, 154, 248, 212, 334, 274, 52, 345, 43],[52, 347, 135, 181, 8, 4, 24, 306, 133, 330, 48, 188, 184, 120, 52, 43, 255]),(true,[151, 237, 161, 314, 217, 258, 277, 1, 34, 137, 309, 50, 325, 27, 328, 292, 162, 281],[247, 98, 100, 71, 1, 187, 202, 12, 334, 157, 1, 155, 100, 48, 221, 100, 14]),(false,[356, 217, 70, 318, 217, 153, 81, 277, 187, 361, 256, 292, 116, 219, 10, 201, 230, 202],[112, 233, 227, 98, 82, 171, 106, 11, 178, 223, 357, 181, 264, 148, 275, 233, 315]),(true,[293, 165, 28, 275, 73, 287, 114, 106, 218, 80, 155, 11, 312, 14, 224, 148, 35, 132],[195, 210, 117, 211, 262, 302, 277, 72, 342, 99, 224, 185, 340, 181, 149, 165, 67]),(false,[346, 311, 118, 329, 131, 309, 201, 127, 56, 297, 94, 7, 35, 212, 280, 181, 233, 121],[59, 166, 21, 62, 338, 300, 167, 25, 262, 19, 281, 32, 299, 231, 73, 113, 3])] = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem bez18_8 : bezoutCheck 367 [1, 15, 100, 172, 353, 339, 102, 170, 336, 47, 336, 170, 102, 339, 353, 172, 100, 15, 1] [346, 310, 118, 329, 131, 309, 201, 127, 56, 297, 94, 7, 35, 212, 280, 181, 233, 121] [337, 205, 172, 13, 188, 33, 79, 291, 237, 343, 41, 177, 253, 296, 279, 248, 204] [16, 242, 39, 209, 85, 91, 303, 131, 38, 283, 233, 232, 172, 29, 42, 196, 133, 153] = true := by decide +kernel
theorem shift18_8 : equalCheck 367 (addCoeffs 367 [346, 310, 118, 329, 131, 309, 201, 127, 56, 297, 94, 7, 35, 212, 280, 181, 233, 121] [0,1]) [346, 311, 118, 329, 131, 309, 201, 127, 56, 297, 94, 7, 35, 212, 280, 181, 233, 121] = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem trace18_9 : traceCheck 367 [1, 15, 100, 172, 353, 339, 102, 170, 336, 47, 336, 170, 102, 339, 353, 172, 100, 15, 1] [346, 311, 118, 329, 131, 309, 201, 127, 56, 297, 94, 7, 35, 212, 280, 181, 233, 121] 367 [352, 267, 195, 14, 28, 265, 197, 31, 320, 31, 197, 265, 28, 14, 195, 267, 352, 366]
    [(true,[314, 356, 38, 184, 249, 50, 172, 308, 30, 265, 308, 143, 318, 16, 125, 288, 284, 114],[127, 91, 225, 119, 327, 3, 234, 298, 9, 290, 146, 166, 355, 168, 143, 86, 328]),(true,[358, 323, 87, 331, 112, 202, 285, 350, 276, 297, 38, 279, 339, 198, 33, 356, 219, 220],[249, 44, 173, 337, 237, 99, 202, 363, 316, 126, 84, 9, 269, 163, 214, 97, 151]),(false,[332, 63, 174, 33, 120, 277, 176, 253, 154, 253, 123, 121, 305, 16, 269, 366, 23, 198],[224, 207, 320, 6, 61, 226, 103, 113, 36, 244, 317, 225, 158, 221, 187, 318, 196]),(true,[122, 309, 202, 216, 334, 106, 225, 240, 168, 93, 75, 56, 141, 36, 144, 290, 353, 294],[2, 22, 232, 162, 351, 52, 351, 212, 199, 196, 3, 242, 165, 277, 353, 174, 302]),(false,[150, 204, 8, 164, 297, 365, 181, 279, 221, 201, 2, 82, 42, 1, 32, 141, 86, 337],[224, 364, 214, 66, 207, 280, 172, 324, 82, 116, 116, 159, 313, 70, 233, 22, 342]),(true,[54, 162, 320, 75, 169, 84, 15, 129, 116, 182, 244, 337, 313, 315, 178, 3, 28, 177],[59, 332, 153, 140, 21, 338, 200, 214, 171, 132, 78, 225, 94, 157, 198, 57, 166]),(true,[246, 323, 297, 80, 263, 216, 294, 1, 345, 324, 257, 324, 23, 61, 232, 78, 325, 180],[101, 244, 138, 330, 241, 253, 350, 32, 246, 295, 184, 358, 345, 1, 201, 195, 134]),(false,[161, 188, 70, 331, 337, 90, 246, 224, 260, 144, 221, 148, 172, 106, 40, 214, 3, 8],[178, 71, 81, 185, 208, 25, 58, 266, 22, 119, 75, 276, 178, 282, 229, 88, 127]),(true,[217, 106, 195, 48, 58, 129, 265, 175, 60, 167, 227, 182, 127, 154, 295, 197, 287, 126],[14, 32, 25, 256, 92, 74, 309, 254, 103, 192, 157, 165, 193, 326, 70, 189, 64]),(false,[342, 295, 9, 81, 205, 38, 80, 270, 327, 234, 13, 284, 52, 320, 17, 51, 156, 35],[239, 92, 195, 309, 79, 139, 118, 152, 361, 266, 287, 276, 359, 68, 295, 178, 199]),(true,[327, 188, 113, 195, 280, 95, 208, 77, 98, 263, 152, 60, 199, 319, 159, 169, 74, 124],[298, 43, 233, 0, 174, 61, 366, 231, 303, 143, 170, 31, 282, 204, 349, 252, 124]),(false,[79, 180, 108, 95, 207, 332, 54, 22, 216, 136, 274, 259, 169, 85, 95, 125, 178, 46],[27, 276, 20, 93, 248, 36, 254, 241, 207, 218, 351, 88, 173, 147, 136, 323, 324]),(true,[34, 67, 212, 246, 176, 267, 134, 150, 309, 8, 106, 143, 358, 248, 29, 71, 289, 153],[335, 227, 236, 245, 250, 296, 54, 241, 236, 160, 327, 154, 86, 327, 21, 50, 281]),(false,[352, 267, 195, 14, 28, 265, 197, 31, 320, 31, 197, 265, 28, 14, 195, 267, 352, 366],[35, 301, 76, 12, 274, 329, 104, 129, 146, 361, 228, 290, 300, 79, 209, 278, 163])] = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem bez18_9 : bezoutCheck 367 [1, 15, 100, 172, 353, 339, 102, 170, 336, 47, 336, 170, 102, 339, 353, 172, 100, 15, 1] [352, 266, 195, 14, 28, 265, 197, 31, 320, 31, 197, 265, 28, 14, 195, 267, 352, 366] [227, 68, 171, 112, 18, 9, 215, 38, 220, 180, 23, 280, 26, 93, 195, 93, 353] [64, 241, 68, 171, 112, 18, 9, 215, 38, 220, 180, 23, 280, 26, 93, 195, 93, 353] = true := by decide +kernel
theorem shift18_9 : equalCheck 367 (addCoeffs 367 [352, 266, 195, 14, 28, 265, 197, 31, 320, 31, 197, 265, 28, 14, 195, 267, 352, 366] [0,1]) [352, 267, 195, 14, 28, 265, 197, 31, 320, 31, 197, 265, 28, 14, 195, 267, 352, 366] = true := by decide +kernel
end FibonomialFinite

namespace FibonomialFinite
open Polynomial FiniteFieldEval FiniteFieldTrace
open OMA.S_oeis_a010048
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem case18 : Irreducible (fibPoly 18) := by
  let F : List ℕ := [1, 15, 100, 172, 353, 339, 102, 170, 336, 47, 336, 170, 102, 339, 353, 172, 100, 15, 1]
  let xbase : List ℕ := [0,1]
  have h0 : ofCoeffs 367 F ∣ X^1-ofCoeffs 367 xbase := by simp [xbase,ofCoeffs]
  let r1 : List ℕ := [322, 109, 31, 336, 304, 309, 214, 37, 33, 154, 23, 172, 360, 331, 242, 320, 239, 196]
  have h1 : ofCoeffs 367 F ∣ X^(367^1)-ofCoeffs 367 r1 :=
    next_power_as 367 0 1 (by decide) F xbase r1
      [(true,[0, 0, 1],[]),(true,[0, 0, 0, 0, 1],[]),(false,[0, 0, 0, 0, 0, 1],[]),(true,[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],[]),(false,[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],[]),(true,[233, 5, 185, 65, 8, 301, 202, 166, 312, 359, 220, 362, 257, 350, 246, 211, 71, 180],[134, 187, 125, 352, 1]),(true,[141, 192, 236, 32, 132, 215, 347, 205, 364, 123, 105, 346, 210, 9, 301, 101, 233, 265],[199, 254, 266, 52, 283, 305, 218, 321, 244, 353, 40, 68, 82, 365, 164, 145, 104]),(false,[102, 203, 116, 164, 72, 212, 343, 71, 346, 20, 264, 196, 107, 290, 49, 229, 25, 295],[265]),(true,[274, 149, 35, 358, 218, 199, 269, 213, 236, 278, 20, 110, 208, 17, 334, 338, 286, 232],[221, 147, 163, 81, 122, 236, 153, 97, 184, 182, 12, 248, 337, 184, 241, 114, 46]),(false,[135, 97, 70, 134, 303, 108, 23, 98, 65, 342, 130, 216, 301, 98, 329, 66, 259, 109],[232]),(true,[7, 135, 121, 117, 116, 267, 176, 31, 297, 166, 317, 38, 38, 311, 339, 320, 125, 329],[235, 143, 341, 84, 140, 357, 199, 86, 55, 23, 293, 306, 178, 191, 344, 91, 137]),(false,[38, 210, 265, 51, 319, 153, 106, 30, 321, 248, 89, 171, 244, 75, 146, 269, 83, 328],[329]),(true,[50, 127, 2, 41, 150, 33, 347, 106, 67, 96, 115, 179, 172, 346, 353, 335, 137, 45],[293, 61, 259, 71, 176, 26, 248, 342, 149, 19, 254, 278, 60, 226, 94, 71, 53]),(false,[322, 109, 31, 336, 304, 309, 214, 37, 33, 154, 23, 172, 360, 331, 242, 320, 239, 196],[45])] h0 trace18_1
  have c1 : IsCoprime (ofCoeffs 367 F) (X^(367^1)-X) :=
    coprime_frobenius_of_remainder 367 (367^1) F r1 [322, 108, 31, 336, 304, 309, 214, 37, 33, 154, 23, 172, 360, 331, 242, 320, 239, 196] [54, 133, 160, 60, 202, 134, 304, 121, 76, 89, 146, 37, 123, 98, 105, 62, 212] [254, 182, 168, 217, 285, 362, 261, 299, 248, 34, 193, 290, 88, 133, 1, 302, 217, 306]
      h1 bez18_1 shift18_1
  let r2 : List ℕ := [137, 298, 289, 313, 104, 156, 359, 344, 239, 249, 220, 277, 22, 38, 74, 134, 185, 105]
  have h2 : ofCoeffs 367 F ∣ X^(367^2)-ofCoeffs 367 r2 :=
    next_power_as 367 1 2 (by decide) F r1 r2
      [(true,[3, 146, 181, 100, 261, 155, 62, 287, 145, 100, 251, 293, 172, 348, 54, 232, 9, 329],[187, 84, 327, 312, 314, 188, 117, 301, 275, 211, 81, 277, 339, 35, 257, 53, 248]),(true,[343, 227, 138, 214, 187, 346, 55, 155, 24, 76, 341, 4, 194, 275, 167, 285, 187, 185],[33, 154, 139, 350, 181, 137, 297, 108, 284, 23, 12, 78, 56, 125, 352, 43, 343]),(false,[298, 80, 254, 56, 14, 128, 128, 53, 121, 5, 203, 317, 16, 54, 130, 63, 270, 55],[48, 315, 303, 31, 208, 270, 309, 313, 58, 190, 21, 93, 257, 174, 88, 121, 294]),(true,[254, 30, 257, 198, 127, 173, 197, 196, 200, 35, 227, 28, 263, 105, 240, 183, 303, 2],[103, 230, 280, 276, 58, 311, 292, 69, 113, 299, 274, 203, 52, 3, 344, 106, 89]),(false,[321, 165, 67, 290, 61, 223, 218, 208, 199, 340, 119, 331, 110, 100, 69, 151, 219, 151],[360, 219, 230, 201, 312, 48, 50, 197, 334, 308, 244, 336, 159, 350, 174, 37, 25]),(true,[268, 68, 231, 15, 74, 21, 145, 139, 47, 13, 159, 237, 84, 95, 26, 254, 129, 202],[13, 338, 147, 113, 336, 90, 181, 183, 115, 122, 364, 168, 110, 149, 279, 107, 47]),(true,[132, 238, 213, 222, 183, 31, 239, 83, 312, 325, 235, 266, 189, 241, 292, 104, 237, 93],[127, 174, 248, 307, 260, 261, 263, 266, 59, 255, 112, 277, 96, 271, 253, 98, 67]),(false,[326, 226, 127, 204, 253, 126, 46, 117, 257, 195, 246, 272, 35, 133, 39, 170, 169, 205],[340, 187, 32, 305, 66, 192, 181, 341, 214, 40, 178, 200, 199, 338, 138, 45, 245]),(true,[289, 112, 59, 9, 143, 225, 141, 146, 114, 272, 305, 297, 124, 74, 224, 348, 236, 214],[291, 112, 281, 156, 347, 40, 39, 341, 44, 268, 15, 253, 341, 161, 153, 58, 187]),(false,[325, 71, 72, 83, 281, 43, 293, 49, 217, 291, 189, 227, 21, 218, 121, 124, 257, 170],[249, 268, 163, 315, 328, 86, 253, 174, 69, 238, 240, 122, 339, 66, 85, 25, 106]),(true,[337, 61, 256, 363, 340, 58, 332, 211, 139, 305, 177, 109, 277, 362, 242, 11, 351, 162],[326, 95, 311, 180, 298, 296, 201, 74, 58, 223, 356, 239, 49, 91, 287, 328, 274]),(false,[238, 102, 281, 351, 197, 224, 222, 96, 98, 284, 22, 168, 264, 259, 102, 73, 69, 292],[11, 324, 69, 365, 22, 27, 9, 159, 91, 211, 262, 175, 64, 247, 43, 69, 190]),(true,[92, 338, 178, 275, 52, 124, 78, 185, 140, 251, 189, 256, 156, 229, 64, 26, 26, 364],[34, 361, 111, 315, 226, 172, 254, 179, 212, 282, 204, 59, 276, 241, 12, 328, 120]),(false,[137, 298, 289, 313, 104, 156, 359, 344, 239, 249, 220, 277, 22, 38, 74, 134, 185, 105],[127, 322, 286, 46, 306, 125, 94, 218, 58, 336, 127, 93, 295, 241, 349, 354, 146])] h1 trace18_2
  have c2 : IsCoprime (ofCoeffs 367 F) (X^(367^2)-X) :=
    coprime_frobenius_of_remainder 367 (367^2) F r2 [137, 297, 289, 313, 104, 156, 359, 344, 239, 249, 220, 277, 22, 38, 74, 134, 185, 105] [348, 51, 277, 258, 247, 172, 228, 260, 134, 342, 359, 24, 205, 99, 329, 78, 119] [335, 347, 310, 204, 15, 198, 120, 86, 98, 353, 306, 178, 61, 201, 31, 213, 293, 268]
      h2 bez18_2 shift18_2
  let r3 : List ℕ := [152, 78, 4, 242, 172, 68, 250, 281, 81, 77, 331, 363, 257, 12, 84, 132, 354, 47]
  have h3 : ofCoeffs 367 F ∣ X^(367^3)-ofCoeffs 367 r3 :=
    next_power_as 367 2 3 (by decide) F r2 r3
      [(true,[9, 5, 158, 325, 106, 163, 325, 139, 11, 11, 140, 108, 31, 206, 110, 178, 140, 167],[43, 262, 324, 126, 241, 43, 52, 199, 217, 233, 236, 102, 59, 144, 61, 90, 15]),(true,[273, 35, 286, 29, 248, 140, 264, 76, 27, 234, 157, 134, 66, 177, 187, 262, 274, 263],[175, 366, 145, 182, 219, 56, 109, 155, 111, 147, 18, 276, 350, 296, 76, 196, 364]),(false,[206, 78, 95, 364, 156, 97, 57, 188, 107, 82, 214, 157, 265, 103, 57, 116, 45, 8],[128, 108, 224, 324, 43, 349, 166, 1, 295, 364, 351, 3, 143, 302, 92, 106, 90]),(true,[315, 359, 336, 365, 256, 47, 254, 300, 111, 220, 126, 255, 287, 270, 347, 146, 330, 140],[283, 7, 335, 289, 62, 36, 61, 117, 242, 144, 289, 43, 94, 55, 347, 127, 64]),(false,[201, 62, 155, 119, 274, 210, 117, 276, 18, 265, 274, 250, 18, 245, 113, 128, 184, 13],[15, 3, 129, 363, 148, 110, 194, 58, 247, 143, 319, 306, 362, 193, 93, 62, 20]),(true,[353, 91, 193, 267, 148, 312, 94, 358, 351, 32, 28, 239, 170, 86, 98, 334, 323, 88],[45, 303, 31, 27, 205, 0, 61, 264, 328, 192, 59, 248, 64, 41, 128, 47, 169]),(true,[336, 187, 229, 183, 235, 32, 94, 292, 286, 323, 39, 199, 67, 338, 203, 182, 76, 350],[227, 99, 116, 271, 202, 352, 242, 20, 85, 158, 175, 31, 336, 153, 207, 142, 37]),(false,[254, 74, 11, 31, 81, 131, 174, 273, 48, 161, 130, 31, 284, 311, 94, 261, 17, 337],[270, 146, 128, 161, 200, 282, 106, 231, 204, 225, 26, 13, 201, 295, 216, 48, 50]),(true,[212, 149, 15, 72, 193, 45, 317, 187, 101, 359, 293, 215, 235, 54, 183, 136, 355, 183],[79, 292, 237, 321, 327, 364, 85, 275, 78, 91, 190, 106, 304, 83, 127, 160, 166]),(false,[137, 227, 265, 78, 186, 1, 14, 188, 356, 344, 73, 272, 93, 340, 285, 164, 125, 103],[281, 242, 128, 43, 233, 286, 39, 88, 89, 314, 274, 107, 153, 309, 28, 169, 131]),(true,[267, 171, 265, 277, 145, 49, 182, 202, 250, 140, 350, 239, 85, 352, 291, 110, 94, 217],[152, 293, 51, 52, 282, 193, 124, 311, 110, 13, 247, 199, 282, 132, 219, 203, 333]),(false,[278, 102, 184, 106, 73, 157, 9, 366, 179, 330, 313, 357, 187, 144, 96, 318, 15, 295],[335, 244, 100, 32, 330, 177, 97, 46, 158, 2, 229, 16, 350, 129, 160, 5, 31]),(true,[213, 82, 72, 43, 74, 44, 291, 201, 107, 219, 235, 269, 357, 227, 148, 345, 42, 185],[1, 97, 247, 277, 190, 137, 103, 345, 31, 126, 52, 53, 31, 177, 290, 86, 46]),(false,[152, 78, 4, 242, 172, 68, 250, 281, 81, 77, 331, 363, 257, 12, 84, 132, 354, 47],[36, 323, 62, 246, 40, 263, 110, 269, 44, 109, 363, 39, 136, 120, 177, 123, 341])] h2 trace18_3
  have c3 : IsCoprime (ofCoeffs 367 F) (X^(367^3)-X) :=
    coprime_frobenius_of_remainder 367 (367^3) F r3 [152, 77, 4, 242, 172, 68, 250, 281, 81, 77, 331, 363, 257, 12, 84, 132, 354, 47] [349, 91, 26, 314, 127, 80, 196, 58, 252, 1, 125, 71, 305, 115, 27, 149, 67] [46, 299, 48, 343, 56, 39, 266, 241, 27, 75, 85, 40, 162, 100, 46, 33, 44, 22]
      h3 bez18_3 shift18_3
  let r4 : List ℕ := [315, 86, 85, 234, 49, 42, 131, 149, 147, 35, 250, 262, 338, 359, 320, 46, 9, 329]
  have h4 : ofCoeffs 367 F ∣ X^(367^4)-ofCoeffs 367 r4 :=
    next_power_as 367 3 4 (by decide) F r3 r4
      [(true,[165, 284, 153, 2, 13, 64, 120, 225, 196, 93, 141, 352, 221, 117, 165, 255, 268, 263],[185, 101, 344, 319, 110, 319, 324, 244, 276, 112, 286, 199, 282, 173, 220, 141, 7]),(true,[157, 5, 244, 239, 49, 314, 165, 235, 339, 87, 18, 36, 110, 199, 309, 179, 129, 277],[277, 12, 262, 53, 302, 182, 261, 173, 315, 100, 205, 190, 208, 347, 173, 14, 173]),(false,[158, 115, 312, 130, 74, 360, 48, 330, 253, 237, 125, 68, 19, 352, 117, 117, 110, 106],[218, 79, 129, 38, 5, 16, 307, 63, 287, 134, 210, 272, 8, 180, 228, 219, 174]),(true,[96, 88, 319, 168, 292, 308, 157, 181, 347, 269, 296, 79, 119, 205, 322, 312, 230, 226],[279, 138, 54, 162, 98, 235, 73, 6, 273, 178, 79, 266, 124, 117, 146, 112, 226]),(false,[197, 248, 332, 212, 202, 314, 5, 273, 337, 101, 205, 62, 62, 130, 364, 16, 70, 309],[82, 302, 102, 64, 283, 347, 180, 201, 146, 292, 357, 365, 316, 259, 73, 113, 346]),(true,[312, 131, 22, 353, 191, 23, 151, 318, 301, 277, 219, 333, 37, 68, 149, 64, 318, 301],[329, 162, 251, 272, 115, 160, 149, 359, 293, 158, 331, 150, 112, 19, 349, 140, 61]),(true,[69, 290, 342, 316, 37, 239, 57, 78, 207, 344, 1, 237, 314, 126, 348, 279, 104, 1],[20, 47, 317, 332, 281, 343, 138, 68, 264, 107, 133, 191, 252, 4, 299, 215, 319]),(false,[305, 244, 326, 325, 106, 93, 220, 65, 1, 221, 269, 65, 92, 68, 24, 243, 159, 309],[274, 334, 306, 150, 329, 62, 44, 193, 38, 59, 250, 276, 42, 220, 60, 133, 47]),(true,[161, 153, 160, 54, 302, 102, 7, 51, 4, 220, 27, 308, 277, 205, 97, 49, 94, 252],[13, 224, 346, 94, 180, 15, 145, 266, 21, 284, 74, 98, 331, 312, 256, 92, 61]),(false,[4, 27, 117, 324, 148, 317, 170, 77, 261, 243, 273, 363, 178, 127, 81, 86, 358, 120],[246, 168, 119, 142, 242, 7, 85, 57, 189, 298, 148, 283, 320, 127, 355, 9, 100]),(true,[361, 221, 344, 211, 199, 46, 353, 98, 315, 85, 51, 70, 305, 229, 170, 107, 219, 135],[22, 32, 109, 80, 194, 85, 164, 133, 88, 333, 247, 288, 249, 176, 138, 205, 87]),(false,[319, 161, 294, 196, 286, 363, 158, 310, 263, 329, 42, 4, 107, 183, 194, 9, 275, 307],[237, 48, 14, 255, 168, 351, 230, 354, 166, 250, 192, 205, 147, 65, 235, 342, 106]),(true,[339, 184, 161, 129, 110, 20, 227, 362, 360, 199, 185, 321, 159, 240, 150, 159, 80, 159],[130, 26, 294, 111, 185, 98, 27, 123, 147, 199, 104, 306, 6, 296, 19, 346, 297]),(false,[315, 86, 85, 234, 49, 42, 131, 149, 147, 35, 250, 262, 338, 359, 320, 46, 9, 329],[200, 311, 16, 155, 361, 293, 152, 194, 165, 54, 328, 272, 274, 146, 301, 65, 133])] h3 trace18_4
  have c4 : IsCoprime (ofCoeffs 367 F) (X^(367^4)-X) :=
    coprime_frobenius_of_remainder 367 (367^4) F r4 [315, 85, 85, 234, 49, 42, 131, 149, 147, 35, 250, 262, 338, 359, 320, 46, 9, 329] [319, 124, 89, 211, 182, 52, 142, 246, 198, 131, 92, 58, 318, 198, 16, 230, 346] [359, 286, 82, 68, 73, 63, 328, 104, 69, 351, 15, 115, 171, 243, 62, 87, 66, 125]
      h4 bez18_4 shift18_4
  let r5 : List ℕ := [120, 276, 281, 309, 202, 160, 236, 240, 2, 17, 275, 296, 189, 170, 41, 351, 66, 291]
  have h5 : ofCoeffs 367 F ∣ X^(367^5)-ofCoeffs 367 r5 :=
    next_power_as 367 4 5 (by decide) F r4 r5
      [(true,[156, 149, 350, 258, 64, 15, 214, 349, 232, 155, 37, 181, 196, 65, 27, 185, 169, 127],[346, 30, 223, 138, 11, 144, 348, 78, 46, 189, 11, 47, 311, 135, 175, 43, 343]),(true,[284, 262, 345, 249, 128, 164, 174, 35, 302, 252, 121, 244, 2, 93, 201, 190, 353, 366],[197, 332, 313, 99, 340, 184, 13, 29, 235, 338, 270, 207, 57, 16, 338, 272, 348]),(false,[322, 322, 155, 1, 42, 290, 113, 296, 139, 321, 37, 125, 212, 336, 4, 240, 347, 128],[324, 113, 354, 79, 252, 143, 308, 12, 221, 332, 330, 26, 99, 309, 156, 320, 38]),(true,[195, 341, 147, 237, 60, 149, 169, 361, 53, 180, 194, 170, 71, 271, 144, 59, 84, 106],[362, 114, 297, 88, 225, 228, 271, 331, 115, 339, 332, 96, 153, 181, 54, 148, 236]),(false,[155, 121, 245, 212, 179, 332, 318, 361, 13, 319, 181, 330, 223, 222, 86, 204, 189, 205],[348, 303, 135, 156, 59, 157, 114, 124, 114, 141, 315, 188, 6, 95, 284, 196, 9]),(true,[307, 118, 270, 63, 74, 339, 191, 320, 355, 33, 129, 3, 92, 74, 285, 344, 324, 334],[230, 178, 59, 275, 140, 231, 331, 263, 74, 247, 332, 134, 256, 4, 279, 184, 187]),(true,[325, 180, 349, 14, 73, 152, 277, 198, 277, 262, 331, 150, 123, 52, 337, 259, 253, 93],[339, 26, 100, 344, 71, 139, 300, 346, 4, 161, 147, 49, 289, 10, 34, 82, 355]),(false,[98, 285, 337, 179, 253, 211, 311, 65, 235, 313, 319, 180, 174, 279, 318, 347, 338, 307],[251, 227, 152, 191, 75, 165, 82, 184, 296, 267, 22, 200, 343, 169, 36, 193, 136]),(true,[163, 302, 296, 305, 201, 27, 285, 309, 53, 22, 57, 252, 49, 307, 282, 234, 43, 19],[266, 188, 121, 123, 27, 158, 198, 314, 15, 165, 65, 280, 140, 123, 277, 126, 297]),(false,[264, 246, 204, 73, 226, 10, 264, 207, 82, 220, 76, 339, 124, 25, 89, 159, 42, 91],[68, 351, 55, 24, 138, 79, 151, 40, 131, 169, 252, 282, 335, 76, 33, 192, 12]),(true,[305, 77, 114, 230, 287, 300, 343, 150, 332, 217, 172, 93, 258, 318, 318, 225, 264, 63],[28, 207, 362, 205, 242, 120, 350, 316, 159, 353, 221, 338, 106, 255, 270, 135, 207]),(false,[296, 294, 57, 101, 16, 25, 295, 41, 183, 260, 208, 153, 230, 265, 209, 257, 302, 69],[359, 32, 91, 170, 133, 9, 284, 147, 270, 227, 55, 135, 8, 332, 195, 21, 175]),(true,[152, 13, 7, 103, 206, 6, 194, 190, 258, 72, 305, 225, 275, 321, 166, 51, 2, 284],[118, 142, 180, 225, 231, 231, 81, 187, 161, 220, 318, 255, 302, 12, 134, 355, 357]),(false,[120, 276, 281, 309, 202, 160, 236, 240, 2, 17, 275, 296, 189, 170, 41, 351, 66, 291],[50, 360, 57, 101, 48, 289, 314, 160, 106, 266, 156, 18, 193, 85, 93, 311, 218])] h4 trace18_5
  have c5 : IsCoprime (ofCoeffs 367 F) (X^(367^5)-X) :=
    coprime_frobenius_of_remainder 367 (367^5) F r5 [120, 275, 281, 309, 202, 160, 236, 240, 2, 17, 275, 296, 189, 170, 41, 351, 66, 291] [83, 68, 146, 79, 273, 295, 168, 330, 290, 96, 59, 88, 11, 225, 360, 231, 64] [140, 338, 250, 96, 228, 89, 259, 85, 227, 158, 229, 237, 292, 38, 234, 25, 160, 194]
      h5 bez18_5 shift18_5
  let r6 : List ℕ := [78, 73, 236, 29, 220, 195, 42, 233, 44, 295, 364, 307, 259, 119, 181, 57, 205, 154]
  have h6 : ofCoeffs 367 F ∣ X^(367^6)-ofCoeffs 367 r6 :=
    next_power_as 367 5 6 (by decide) F r5 r6
      [(true,[340, 236, 66, 0, 226, 67, 175, 230, 156, 253, 174, 254, 253, 9, 267, 114, 34, 222],[114, 69, 96, 208, 275, 323, 232, 129, 128, 233, 162, 198, 123, 6, 303, 216, 271]),(true,[12, 45, 247, 83, 117, 305, 33, 3, 115, 173, 83, 245, 173, 315, 203, 68, 23, 127],[350, 311, 109, 157, 285, 9, 228, 264, 212, 48, 134, 142, 305, 301, 62, 294, 106]),(false,[168, 83, 110, 214, 30, 317, 194, 183, 125, 227, 12, 274, 220, 156, 98, 203, 42, 63],[171, 192, 19, 233, 17, 239, 233, 236, 0, 282, 241, 32, 325, 36, 333, 210, 257]),(true,[323, 35, 309, 236, 334, 263, 106, 181, 242, 268, 289, 44, 168, 244, 264, 37, 148, 6],[9, 193, 109, 284, 332, 136, 270, 170, 49, 289, 6, 286, 349, 144, 17, 73, 299]),(false,[355, 199, 36, 294, 333, 5, 55, 349, 287, 123, 318, 15, 227, 183, 8, 320, 157, 21],[237, 46, 41, 79, 260, 212, 163, 63, 20, 224, 114, 109, 54, 105, 338, 25, 278]),(true,[328, 181, 197, 306, 201, 234, 132, 289, 240, 239, 274, 33, 288, 217, 275, 51, 59, 69],[183, 5, 347, 246, 27, 86, 334, 185, 232, 2, 61, 344, 95, 202, 176, 346, 74]),(true,[190, 139, 310, 164, 201, 346, 272, 159, 286, 74, 60, 352, 49, 251, 58, 85, 226, 352],[230, 276, 221, 295, 168, 129, 74, 257, 85, 178, 334, 59, 297, 344, 175, 218, 357]),(false,[256, 302, 248, 97, 73, 163, 22, 196, 274, 219, 309, 285, 286, 221, 267, 338, 256, 232],[157, 36, 164, 294, 88, 203, 285, 4, 62, 284, 250, 291, 255, 318, 168, 333, 39]),(true,[353, 11, 324, 119, 25, 88, 17, 79, 319, 226, 283, 260, 95, 333, 42, 245, 261, 72],[224, 49, 211, 72, 53, 251, 107, 64, 24, 358, 94, 318, 42, 211, 147, 283, 242]),(false,[324, 359, 160, 136, 322, 309, 232, 37, 37, 245, 305, 115, 308, 95, 149, 94, 37, 102],[198, 366, 54, 39, 50, 251, 132, 206, 320, 38, 65, 72, 16, 110, 299, 202, 33]),(true,[10, 275, 117, 120, 358, 197, 180, 219, 102, 198, 265, 208, 247, 258, 23, 342, 271, 92],[4, 353, 310, 36, 62, 272, 219, 233, 133, 42, 162, 7, 225, 47, 28, 123, 128]),(false,[134, 40, 133, 116, 87, 323, 118, 327, 50, 129, 230, 353, 332, 296, 271, 92, 239, 70],[332, 279, 182, 305, 199, 115, 235, 281, 279, 337, 101, 317, 335, 47, 20, 74, 348]),(true,[268, 33, 74, 366, 106, 89, 5, 225, 176, 173, 193, 366, 223, 206, 72, 226, 327, 237],[72, 65, 2, 61, 357, 180, 33, 132, 217, 206, 277, 295, 140, 116, 37, 330, 129]),(false,[78, 73, 236, 29, 220, 195, 42, 233, 44, 295, 364, 307, 259, 119, 181, 57, 205, 154],[153, 325, 219, 347, 340, 299, 133, 283, 350, 264, 328, 118, 55, 59, 83, 33, 338])] h5 trace18_6
  have c6 : IsCoprime (ofCoeffs 367 F) (X^(367^6)-X) :=
    coprime_frobenius_of_remainder 367 (367^6) F r6 [78, 72, 236, 29, 220, 195, 42, 233, 44, 295, 364, 307, 259, 119, 181, 57, 205, 154] [84, 264, 158, 149, 56, 297, 224, 266, 242, 191, 209, 294, 165, 29, 106, 322, 218] [333, 153, 27, 338, 32, 185, 65, 293, 65, 210, 344, 18, 188, 47, 161, 142, 33, 194]
      h6 bez18_6 shift18_6
  let r7 : List ℕ := [59, 9, 66, 222, 26, 266, 40, 47, 314, 56, 366, 80, 235, 38, 124, 342, 322, 342]
  have h7 : ofCoeffs 367 F ∣ X^(367^7)-ofCoeffs 367 r7 :=
    next_power_as 367 6 7 (by decide) F r6 r7
      [(true,[6, 182, 157, 257, 188, 211, 0, 208, 163, 285, 266, 55, 45, 76, 269, 19, 177, 62],[206, 42, 206, 38, 290, 256, 66, 164, 240, 314, 335, 190, 323, 5, 128, 266, 228]),(true,[173, 44, 12, 58, 170, 193, 8, 249, 123, 314, 214, 0, 266, 131, 96, 106, 119, 44],[230, 158, 84, 251, 119, 247, 93, 224, 162, 274, 326, 25, 309, 213, 364, 254, 174]),(false,[318, 350, 355, 75, 309, 209, 5, 55, 266, 262, 218, 15, 217, 195, 102, 317, 94, 257],[331, 103, 67, 199, 253, 9, 73, 243, 196, 11, 291, 239, 306, 205, 1, 207, 170]),(true,[33, 165, 48, 71, 366, 180, 108, 287, 136, 163, 40, 188, 109, 204, 76, 132, 294, 318],[166, 112, 19, 293, 229, 2, 170, 177, 82, 220, 72, 307, 156, 112, 196, 37, 356]),(false,[341, 168, 173, 64, 303, 228, 317, 138, 11, 148, 289, 164, 357, 250, 216, 360, 278, 45],[31, 333, 262, 74, 174, 122, 289, 357, 104, 311, 60, 171, 177, 284, 323, 153, 161]),(true,[350, 47, 25, 319, 321, 151, 269, 324, 302, 129, 62, 32, 153, 313, 270, 270, 74, 313],[326, 273, 124, 77, 328, 298, 84, 213, 92, 217, 134, 39, 182, 359, 354, 150, 190]),(true,[92, 209, 308, 176, 58, 229, 182, 284, 190, 126, 300, 123, 108, 202, 77, 249, 287, 223],[197, 9, 300, 121, 44, 26, 326, 159, 329, 261, 259, 14, 263, 65, 111, 15, 347]),(false,[33, 144, 355, 19, 34, 73, 146, 186, 47, 169, 300, 201, 154, 112, 233, 239, 281, 74],[170, 139, 82, 142, 59, 158, 238, 89, 314, 120, 81, 308, 63, 105, 140, 136, 211]),(true,[249, 105, 85, 290, 160, 328, 77, 12, 131, 158, 216, 110, 313, 269, 204, 158, 201, 311],[106, 102, 22, 308, 234, 313, 129, 179, 28, 363, 84, 60, 48, 5, 321, 185, 338]),(false,[143, 275, 38, 59, 233, 140, 227, 112, 35, 299, 192, 192, 54, 15, 269, 27, 296, 30],[195, 46, 350, 128, 204, 362, 120, 204, 203, 225, 239, 252, 18, 325, 223, 199, 184]),(true,[298, 97, 232, 129, 78, 92, 20, 259, 52, 13, 169, 295, 226, 168, 122, 284, 279, 200],[333, 158, 312, 259, 283, 118, 175, 94, 324, 288, 127, 252, 38, 335, 295, 223, 166]),(false,[230, 115, 153, 6, 209, 162, 171, 190, 33, 24, 191, 272, 356, 82, 73, 277, 261, 313],[260, 349, 259, 344, 323, 84, 269, 335, 109, 231, 179, 125, 222, 45, 253, 343, 339]),(true,[301, 51, 197, 319, 308, 130, 336, 40, 124, 345, 33, 11, 366, 79, 182, 38, 28, 29],[118, 66, 154, 351, 341, 165, 94, 232, 349, 256, 146, 300, 237, 362, 142, 4, 347]),(false,[59, 9, 66, 222, 26, 266, 40, 47, 314, 56, 366, 80, 235, 38, 124, 342, 322, 342],[298, 186, 217, 274, 315, 356, 336, 325, 321, 247, 99, 237, 148, 7, 361, 152, 62])] h6 trace18_7
  have c7 : IsCoprime (ofCoeffs 367 F) (X^(367^7)-X) :=
    coprime_frobenius_of_remainder 367 (367^7) F r7 [59, 8, 66, 222, 26, 266, 40, 47, 314, 56, 366, 80, 235, 38, 124, 342, 322, 342] [127, 16, 256, 89, 210, 94, 217, 328, 147, 359, 189, 162, 129, 231, 89, 265, 332] [284, 72, 158, 300, 98, 35, 175, 258, 186, 35, 284, 299, 156, 280, 113, 320, 227, 72]
      h7 bez18_7 shift18_7
  let r8 : List ℕ := [346, 311, 118, 329, 131, 309, 201, 127, 56, 297, 94, 7, 35, 212, 280, 181, 233, 121]
  have h8 : ofCoeffs 367 F ∣ X^(367^8)-ofCoeffs 367 r8 :=
    next_power_as 367 7 8 (by decide) F r7 r8
      [(true,[185, 252, 286, 183, 235, 55, 241, 209, 317, 277, 46, 178, 15, 354, 358, 343, 150, 38],[360, 181, 63, 185, 240, 46, 26, 131, 282, 324, 271, 163, 251, 70, 307, 215, 258]),(true,[331, 239, 56, 191, 55, 124, 112, 73, 65, 104, 354, 228, 269, 336, 261, 98, 78, 28],[130, 35, 135, 278, 136, 269, 23, 198, 218, 127, 198, 137, 347, 20, 82, 16, 343]),(false,[266, 47, 165, 234, 58, 108, 100, 77, 121, 225, 134, 3, 329, 145, 357, 238, 358, 167],[179, 35, 270, 67, 212, 214, 286, 204, 296, 61, 241, 209, 302, 205, 232, 317, 34]),(true,[341, 31, 365, 145, 281, 309, 106, 140, 185, 55, 195, 77, 334, 144, 49, 175, 97, 20],[318, 18, 302, 289, 8, 116, 305, 316, 360, 276, 261, 4, 59, 203, 242, 342, 364]),(false,[332, 46, 346, 280, 93, 107, 363, 258, 82, 5, 130, 295, 209, 59, 251, 312, 61, 98],[336, 179, 349, 307, 114, 30, 288, 146, 65, 314, 150, 195, 324, 275, 155, 138, 234]),(true,[47, 213, 223, 236, 103, 18, 14, 165, 40, 352, 344, 191, 290, 83, 309, 254, 319, 49],[77, 183, 258, 70, 141, 336, 357, 220, 85, 263, 172, 309, 27, 29, 80, 16, 62]),(true,[28, 133, 146, 32, 2, 173, 115, 155, 255, 263, 10, 34, 259, 240, 268, 167, 258, 10],[346, 19, 105, 214, 277, 286, 341, 135, 298, 346, 365, 296, 296, 270, 53, 18, 199]),(false,[46, 163, 29, 106, 212, 213, 64, 201, 13, 346, 138, 236, 211, 234, 348, 302, 303, 254],[138, 361, 122, 97, 33, 151, 104, 210, 303, 98, 152, 135, 353, 342, 64, 153, 117]),(true,[222, 260, 303, 97, 183, 280, 326, 107, 30, 328, 232, 236, 277, 321, 35, 344, 260, 210],[59, 272, 237, 226, 20, 39, 335, 57, 212, 311, 191, 333, 64, 94, 48, 190, 291]),(false,[201, 63, 107, 51, 163, 306, 332, 192, 347, 256, 154, 248, 212, 334, 274, 52, 345, 43],[52, 347, 135, 181, 8, 4, 24, 306, 133, 330, 48, 188, 184, 120, 52, 43, 255]),(true,[151, 237, 161, 314, 217, 258, 277, 1, 34, 137, 309, 50, 325, 27, 328, 292, 162, 281],[247, 98, 100, 71, 1, 187, 202, 12, 334, 157, 1, 155, 100, 48, 221, 100, 14]),(false,[356, 217, 70, 318, 217, 153, 81, 277, 187, 361, 256, 292, 116, 219, 10, 201, 230, 202],[112, 233, 227, 98, 82, 171, 106, 11, 178, 223, 357, 181, 264, 148, 275, 233, 315]),(true,[293, 165, 28, 275, 73, 287, 114, 106, 218, 80, 155, 11, 312, 14, 224, 148, 35, 132],[195, 210, 117, 211, 262, 302, 277, 72, 342, 99, 224, 185, 340, 181, 149, 165, 67]),(false,[346, 311, 118, 329, 131, 309, 201, 127, 56, 297, 94, 7, 35, 212, 280, 181, 233, 121],[59, 166, 21, 62, 338, 300, 167, 25, 262, 19, 281, 32, 299, 231, 73, 113, 3])] h7 trace18_8
  have c8 : IsCoprime (ofCoeffs 367 F) (X^(367^8)-X) :=
    coprime_frobenius_of_remainder 367 (367^8) F r8 [346, 310, 118, 329, 131, 309, 201, 127, 56, 297, 94, 7, 35, 212, 280, 181, 233, 121] [337, 205, 172, 13, 188, 33, 79, 291, 237, 343, 41, 177, 253, 296, 279, 248, 204] [16, 242, 39, 209, 85, 91, 303, 131, 38, 283, 233, 232, 172, 29, 42, 196, 133, 153]
      h8 bez18_8 shift18_8
  let r9 : List ℕ := [352, 267, 195, 14, 28, 265, 197, 31, 320, 31, 197, 265, 28, 14, 195, 267, 352, 366]
  have h9 : ofCoeffs 367 F ∣ X^(367^9)-ofCoeffs 367 r9 :=
    next_power_as 367 8 9 (by decide) F r8 r9
      [(true,[314, 356, 38, 184, 249, 50, 172, 308, 30, 265, 308, 143, 318, 16, 125, 288, 284, 114],[127, 91, 225, 119, 327, 3, 234, 298, 9, 290, 146, 166, 355, 168, 143, 86, 328]),(true,[358, 323, 87, 331, 112, 202, 285, 350, 276, 297, 38, 279, 339, 198, 33, 356, 219, 220],[249, 44, 173, 337, 237, 99, 202, 363, 316, 126, 84, 9, 269, 163, 214, 97, 151]),(false,[332, 63, 174, 33, 120, 277, 176, 253, 154, 253, 123, 121, 305, 16, 269, 366, 23, 198],[224, 207, 320, 6, 61, 226, 103, 113, 36, 244, 317, 225, 158, 221, 187, 318, 196]),(true,[122, 309, 202, 216, 334, 106, 225, 240, 168, 93, 75, 56, 141, 36, 144, 290, 353, 294],[2, 22, 232, 162, 351, 52, 351, 212, 199, 196, 3, 242, 165, 277, 353, 174, 302]),(false,[150, 204, 8, 164, 297, 365, 181, 279, 221, 201, 2, 82, 42, 1, 32, 141, 86, 337],[224, 364, 214, 66, 207, 280, 172, 324, 82, 116, 116, 159, 313, 70, 233, 22, 342]),(true,[54, 162, 320, 75, 169, 84, 15, 129, 116, 182, 244, 337, 313, 315, 178, 3, 28, 177],[59, 332, 153, 140, 21, 338, 200, 214, 171, 132, 78, 225, 94, 157, 198, 57, 166]),(true,[246, 323, 297, 80, 263, 216, 294, 1, 345, 324, 257, 324, 23, 61, 232, 78, 325, 180],[101, 244, 138, 330, 241, 253, 350, 32, 246, 295, 184, 358, 345, 1, 201, 195, 134]),(false,[161, 188, 70, 331, 337, 90, 246, 224, 260, 144, 221, 148, 172, 106, 40, 214, 3, 8],[178, 71, 81, 185, 208, 25, 58, 266, 22, 119, 75, 276, 178, 282, 229, 88, 127]),(true,[217, 106, 195, 48, 58, 129, 265, 175, 60, 167, 227, 182, 127, 154, 295, 197, 287, 126],[14, 32, 25, 256, 92, 74, 309, 254, 103, 192, 157, 165, 193, 326, 70, 189, 64]),(false,[342, 295, 9, 81, 205, 38, 80, 270, 327, 234, 13, 284, 52, 320, 17, 51, 156, 35],[239, 92, 195, 309, 79, 139, 118, 152, 361, 266, 287, 276, 359, 68, 295, 178, 199]),(true,[327, 188, 113, 195, 280, 95, 208, 77, 98, 263, 152, 60, 199, 319, 159, 169, 74, 124],[298, 43, 233, 0, 174, 61, 366, 231, 303, 143, 170, 31, 282, 204, 349, 252, 124]),(false,[79, 180, 108, 95, 207, 332, 54, 22, 216, 136, 274, 259, 169, 85, 95, 125, 178, 46],[27, 276, 20, 93, 248, 36, 254, 241, 207, 218, 351, 88, 173, 147, 136, 323, 324]),(true,[34, 67, 212, 246, 176, 267, 134, 150, 309, 8, 106, 143, 358, 248, 29, 71, 289, 153],[335, 227, 236, 245, 250, 296, 54, 241, 236, 160, 327, 154, 86, 327, 21, 50, 281]),(false,[352, 267, 195, 14, 28, 265, 197, 31, 320, 31, 197, 265, 28, 14, 195, 267, 352, 366],[35, 301, 76, 12, 274, 329, 104, 129, 146, 361, 228, 290, 300, 79, 209, 278, 163])] h8 trace18_9
  have c9 : IsCoprime (ofCoeffs 367 F) (X^(367^9)-X) :=
    coprime_frobenius_of_remainder 367 (367^9) F r9 [352, 266, 195, 14, 28, 265, 197, 31, 320, 31, 197, 265, 28, 14, 195, 267, 352, 366] [227, 68, 171, 112, 18, 9, 215, 38, 220, 180, 23, 280, 26, 93, 195, 93, 353] [64, 241, 68, 171, 112, 18, 9, 215, 38, 220, 180, 23, 280, 26, 93, 195, 93, 353]
      h9 bez18_9 shift18_9
  rw [source18]
  apply irreducible_rat_of_checks 367 18 (by norm_num) coeffs18 F monic18 degree18
    coeffCheck18 (by decide)
  exact close9 c1 c2 c3 c4 c5 c6 c7 c8 c9

end FibonomialFinite

namespace FibonomialFinite
open FiniteFieldEval FiniteFieldTrace
theorem coeffCheck20 : List.Forall₂ (fun (z : ℤ) (a : ℕ) => z%(13:ℤ)=(a:ℤ)) coeffs20 [1, 5, 1, 5, 1, 5, 1, 3, 11, 3, 11, 3, 11, 3, 1, 5, 1, 5, 1, 5, 1] := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem trace20_1 : traceCheck 13 [1, 5, 1, 5, 1, 5, 1, 3, 11, 3, 11, 3, 11, 3, 1, 5, 1, 5, 1, 5, 1] [0, 1] 13 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0]
    [(true,[0, 0, 1],[]),(false,[0, 0, 0, 1],[]),(true,[0, 0, 0, 0, 0, 0, 1],[]),(true,[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],[]),(false,[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],[])] = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem bez20_1 : bezoutCheck 13 [1, 5, 1, 5, 1, 5, 1, 3, 11, 3, 11, 3, 11, 3, 1, 5, 1, 5, 1, 5, 1] [0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0] [1, 1, 7, 1, 2, 9, 4, 2, 4, 2, 4, 9, 1] [6, 0, 3, 7, 9, 4, 3, 0, 8, 4, 4, 0, 6, 0, 7, 1, 3, 2, 12, 12] = true := by decide +kernel
theorem shift20_1 : equalCheck 13 (addCoeffs 13 [0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0] [0,1]) [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0] = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem trace20_2 : traceCheck 13 [1, 5, 1, 5, 1, 5, 1, 3, 11, 3, 11, 3, 11, 3, 1, 5, 1, 5, 1, 5, 1] [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0] 13 [12, 9, 8, 0, 6, 9, 3, 0, 1, 10, 4, 2, 10, 5, 10, 2, 1, 1, 1, 7]
    [(true,[2, 7, 11, 0, 2, 2, 0, 6, 0, 6, 0, 6, 10, 6, 6, 1, 7, 6, 6, 12],[11, 3, 2, 10, 11, 8, 1]),(false,[2, 6, 5, 2, 10, 0, 4, 2, 0, 5, 0, 2, 3, 2, 5, 0, 5, 8, 4, 5],[11, 4, 3, 2, 11, 12, 11, 4, 12, 7, 4, 11, 12]),(true,[8, 12, 2, 6, 3, 12, 4, 8, 3, 3, 10, 5, 1, 4, 8, 5, 6, 9, 10, 8],[9, 6, 2, 1, 1, 9, 11, 1, 1, 8, 10, 8, 5, 3, 0, 12, 2, 6, 12]),(true,[8, 5, 7, 0, 11, 5, 5, 5, 0, 5, 10, 6, 6, 5, 10, 10, 11, 3, 8, 7],[4, 11, 6, 5, 4, 2, 5, 3, 7, 0, 0, 2, 5, 5, 11, 0, 5, 9, 12]),(false,[12, 9, 8, 0, 6, 9, 3, 0, 1, 10, 4, 2, 10, 5, 10, 2, 1, 1, 1, 7],[1, 12, 9, 3, 0, 4, 9, 5, 4, 11, 1, 12, 7])] = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem bez20_2 : bezoutCheck 13 [1, 5, 1, 5, 1, 5, 1, 3, 11, 3, 11, 3, 11, 3, 1, 5, 1, 5, 1, 5, 1] [12, 8, 8, 0, 6, 9, 3, 0, 1, 10, 4, 2, 10, 5, 10, 2, 1, 1, 1, 7] [5, 0, 10, 12, 7, 9, 12, 2, 6, 10, 11, 8, 12, 0, 3, 1, 12, 7, 1] [4, 5, 9, 4, 2, 11, 3, 12, 1, 6, 11, 8, 4, 4, 11, 10, 2, 0, 6, 11] = true := by decide +kernel
theorem shift20_2 : equalCheck 13 (addCoeffs 13 [12, 8, 8, 0, 6, 9, 3, 0, 1, 10, 4, 2, 10, 5, 10, 2, 1, 1, 1, 7] [0,1]) [12, 9, 8, 0, 6, 9, 3, 0, 1, 10, 4, 2, 10, 5, 10, 2, 1, 1, 1, 7] = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem trace20_3 : traceCheck 13 [1, 5, 1, 5, 1, 5, 1, 3, 11, 3, 11, 3, 11, 3, 1, 5, 1, 5, 1, 5, 1] [12, 9, 8, 0, 6, 9, 3, 0, 1, 10, 4, 2, 10, 5, 10, 2, 1, 1, 1, 7] 13 [10, 1, 9, 7, 9, 9, 5, 12, 5, 10, 4, 12, 8, 4, 2, 9, 10, 1, 4, 5]
    [(true,[8, 11, 3, 2, 4, 4, 2, 1, 10, 10, 2, 10, 12, 7, 6, 12, 0, 4, 4, 11],[6, 6, 0, 2, 2, 12, 12, 11, 5, 9, 8, 3, 9, 11, 3, 0, 3, 3, 10]),(false,[11, 5, 5, 4, 9, 12, 9, 0, 11, 10, 5, 12, 11, 8, 3, 0, 11, 12, 9, 12],[7, 8, 4, 7, 4, 6, 0, 0, 6, 12, 11, 8, 3, 8, 9, 2, 6, 5, 12]),(true,[4, 7, 3, 12, 5, 4, 1, 12, 12, 12, 12, 4, 3, 5, 2, 9, 1, 4, 8],[0, 12, 7, 1, 4, 10, 11, 7, 11, 6, 6, 11, 1, 10, 3, 7, 2, 3, 1]),(true,[9, 11, 2, 5, 9, 8, 5, 9, 12, 5, 10, 4, 2, 2, 1, 12, 3, 2, 0, 1],[7, 10, 1, 5, 8, 6, 8, 1, 0, 0, 1, 3, 10, 10, 0, 4, 12]),(false,[10, 1, 9, 7, 9, 9, 5, 12, 5, 10, 4, 12, 8, 4, 2, 9, 10, 1, 4, 5],[7, 8, 9, 6, 11, 11, 3, 8, 8, 9, 11, 3, 11, 3, 4, 4, 9, 5, 7])] = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem bez20_3 : bezoutCheck 13 [1, 5, 1, 5, 1, 5, 1, 3, 11, 3, 11, 3, 11, 3, 1, 5, 1, 5, 1, 5, 1] [10, 0, 9, 7, 9, 9, 5, 12, 5, 10, 4, 12, 8, 4, 2, 9, 10, 1, 4, 5] [12, 10, 3, 8, 2, 5, 6, 7, 0, 0, 2, 6, 8, 7, 6, 11, 2, 5, 4] [8, 6, 11, 7, 7, 12, 9, 11, 1, 2, 8, 8, 10, 9, 1, 3, 9, 4, 5, 7] = true := by decide +kernel
theorem shift20_3 : equalCheck 13 (addCoeffs 13 [10, 0, 9, 7, 9, 9, 5, 12, 5, 10, 4, 12, 8, 4, 2, 9, 10, 1, 4, 5] [0,1]) [10, 1, 9, 7, 9, 9, 5, 12, 5, 10, 4, 12, 8, 4, 2, 9, 10, 1, 4, 5] = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem trace20_4 : traceCheck 13 [1, 5, 1, 5, 1, 5, 1, 3, 11, 3, 11, 3, 11, 3, 1, 5, 1, 5, 1, 5, 1] [10, 1, 9, 7, 9, 9, 5, 12, 5, 10, 4, 12, 8, 4, 2, 9, 10, 1, 4, 5] 13 [6, 8, 6, 6, 10, 10, 7, 10, 3, 2, 8, 12, 11, 5, 9, 8, 7, 10, 0, 3]
    [(true,[0, 6, 5, 7, 1, 8, 11, 10, 7, 4, 11, 6, 0, 1, 6, 7, 9, 2, 3, 10],[9, 8, 10, 9, 1, 4, 11, 6, 5, 2, 12, 9, 6, 2, 3, 5, 10, 6, 12]),(false,[0, 10, 3, 4, 9, 12, 12, 0, 2, 12, 10, 10, 4, 5, 0, 11, 11, 11, 11],[0, 11, 11, 7, 7, 9, 6, 12, 10, 7, 10, 8, 4, 9, 12, 9, 8, 0, 11]),(true,[4, 7, 3, 7, 2, 4, 0, 3, 2, 10, 1, 3, 7, 11, 1, 8, 4, 7, 3, 6],[9, 0, 10, 10, 5, 5, 3, 2, 6, 3, 9, 5, 9, 6, 3, 1, 4]),(true,[1, 12, 5, 10, 4, 3, 7, 7, 1, 11, 2, 7, 3, 6, 6, 8, 4, 1, 5, 10],[2, 8, 0, 5, 0, 11, 1, 8, 2, 11, 2, 5, 2, 6, 4, 4, 10, 12, 10]),(false,[6, 8, 6, 6, 10, 10, 7, 10, 3, 2, 8, 12, 11, 5, 9, 8, 7, 10, 0, 3],[4, 2, 12, 2, 12, 5, 10, 8, 5, 10, 0, 3, 10, 9, 11, 12, 0, 10, 11])] = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem bez20_4 : bezoutCheck 13 [1, 5, 1, 5, 1, 5, 1, 3, 11, 3, 11, 3, 11, 3, 1, 5, 1, 5, 1, 5, 1] [6, 7, 6, 6, 10, 10, 7, 10, 3, 2, 8, 12, 11, 5, 9, 8, 7, 10, 0, 3] [6, 9, 6, 10, 1, 11, 0, 4, 2, 3, 3, 10, 11, 5, 3, 10, 2, 10, 10] [10, 10, 10, 5, 11, 1, 6, 2, 12, 8, 9, 12, 11, 12, 11, 12, 3, 2, 6, 1] = true := by decide +kernel
theorem shift20_4 : equalCheck 13 (addCoeffs 13 [6, 7, 6, 6, 10, 10, 7, 10, 3, 2, 8, 12, 11, 5, 9, 8, 7, 10, 0, 3] [0,1]) [6, 8, 6, 6, 10, 10, 7, 10, 3, 2, 8, 12, 11, 5, 9, 8, 7, 10, 0, 3] = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem trace20_5 : traceCheck 13 [1, 5, 1, 5, 1, 5, 1, 3, 11, 3, 11, 3, 11, 3, 1, 5, 1, 5, 1, 5, 1] [6, 8, 6, 6, 10, 10, 7, 10, 3, 2, 8, 12, 11, 5, 9, 8, 7, 10, 0, 3] 13 [8, 12, 11, 0, 6, 3, 3, 12, 1, 8, 11, 10, 7, 4, 7, 8, 9, 1, 6, 1]
    [(true,[8, 6, 7, 2, 11, 1, 6, 11, 10, 12, 4, 10, 5, 0, 9, 12, 8, 1, 3, 7],[2, 2, 0, 11, 5, 4, 3, 8, 1, 4, 6, 3, 2, 10, 5, 1, 3, 7, 9]),(false,[12, 9, 3, 11, 10, 5, 5, 0, 4, 8, 11, 12, 4, 12, 11, 8, 0, 3, 11, 5],[10, 2, 11, 8, 3, 10, 10, 7, 2, 0, 8, 0, 0, 9, 10, 8, 12, 8, 8]),(true,[4, 10, 11, 9, 11, 1, 7, 12, 11, 3, 12, 12, 2, 7, 6, 8, 1, 4, 8, 12],[10, 0, 2, 2, 11, 1, 8, 8, 9, 11, 6, 5, 5, 6, 9, 4, 6, 11, 12]),(true,[10, 12, 3, 5, 7, 8, 5, 3, 10, 3, 10, 3, 4, 2, 6, 11, 7, 7, 1, 9],[6, 12, 2, 1, 10, 3, 10, 10, 1, 1, 8, 10, 8, 9, 8, 6, 4, 5, 1]),(false,[8, 12, 11, 0, 6, 3, 3, 12, 1, 8, 11, 10, 7, 4, 7, 8, 9, 1, 6, 1],[0, 10, 9, 1, 7, 5, 1, 0, 11, 2, 8, 8, 2, 0, 3, 11, 3, 11, 1])] = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem bez20_5 : bezoutCheck 13 [1, 5, 1, 5, 1, 5, 1, 3, 11, 3, 11, 3, 11, 3, 1, 5, 1, 5, 1, 5, 1] [8, 11, 11, 0, 6, 3, 3, 12, 1, 8, 11, 10, 7, 4, 7, 8, 9, 1, 6, 1] [6, 3, 8, 11, 9, 2, 2, 8, 8, 9, 9, 11, 4, 0, 4, 6, 3, 8, 6] [1, 1, 5, 4, 11, 9, 2, 0, 2, 0, 6, 4, 7, 7, 1, 8, 1, 8, 11, 7] = true := by decide +kernel
theorem shift20_5 : equalCheck 13 (addCoeffs 13 [8, 11, 11, 0, 6, 3, 3, 12, 1, 8, 11, 10, 7, 4, 7, 8, 9, 1, 6, 1] [0,1]) [8, 12, 11, 0, 6, 3, 3, 12, 1, 8, 11, 10, 7, 4, 7, 8, 9, 1, 6, 1] = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem trace20_6 : traceCheck 13 [1, 5, 1, 5, 1, 5, 1, 3, 11, 3, 11, 3, 11, 3, 1, 5, 1, 5, 1, 5, 1] [8, 12, 11, 0, 6, 3, 3, 12, 1, 8, 11, 10, 7, 4, 7, 8, 9, 1, 6, 1] 13 [9, 8, 2, 12, 2, 6, 0, 9, 9, 4, 4, 9, 11, 4, 0, 0, 4, 5, 10, 9]
    [(true,[2, 3, 10, 4, 8, 2, 7, 4, 12, 2, 7, 6, 8, 6, 1, 2, 5, 0, 4, 6],[10, 9, 8, 5, 4, 1, 5, 1, 10, 0, 3, 2, 8, 6, 8, 8, 2, 7, 1]),(false,[1, 1, 2, 0, 4, 6, 6, 12, 6, 4, 2, 4, 10, 1, 3, 5, 4, 5, 4, 7],[2, 11, 1, 3, 1, 10, 9, 11, 1, 9, 7, 10, 9, 5, 10, 10, 0, 10, 6]),(true,[9, 9, 4, 5, 0, 5, 4, 12, 3, 1, 9, 9, 11, 9, 9, 10, 12, 3, 12],[5, 7, 0, 6, 7, 7, 2, 7, 5, 11, 8, 12, 0, 11, 3, 5, 7, 6, 10]),(true,[6, 3, 8, 6, 11, 0, 6, 7, 12, 2, 4, 12, 7, 6, 11, 1, 3, 2, 8, 12],[10, 5, 6, 6, 11, 10, 10, 5, 5, 4, 2, 6, 2, 6, 0, 2, 1]),(false,[9, 8, 2, 12, 2, 6, 0, 9, 9, 4, 4, 9, 11, 4, 0, 0, 4, 5, 10, 9],[0, 10, 10, 1, 9, 5, 2, 9, 1, 8, 2, 1, 3, 3, 0, 2, 2, 7, 12])] = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem bez20_6 : bezoutCheck 13 [1, 5, 1, 5, 1, 5, 1, 3, 11, 3, 11, 3, 11, 3, 1, 5, 1, 5, 1, 5, 1] [9, 7, 2, 12, 2, 6, 0, 9, 9, 4, 4, 9, 11, 4, 0, 0, 4, 5, 10, 9] [1, 3, 11, 5, 3, 6, 6, 5, 12, 5, 12, 6, 0, 7, 4, 5, 11, 0, 9] [0, 2, 7, 1, 12, 4, 3, 10, 11, 2, 7, 11, 8, 3, 2, 1, 6, 11, 12, 12] = true := by decide +kernel
theorem shift20_6 : equalCheck 13 (addCoeffs 13 [9, 7, 2, 12, 2, 6, 0, 9, 9, 4, 4, 9, 11, 4, 0, 0, 4, 5, 10, 9] [0,1]) [9, 8, 2, 12, 2, 6, 0, 9, 9, 4, 4, 9, 11, 4, 0, 0, 4, 5, 10, 9] = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem trace20_7 : traceCheck 13 [1, 5, 1, 5, 1, 5, 1, 3, 11, 3, 11, 3, 11, 3, 1, 5, 1, 5, 1, 5, 1] [9, 8, 2, 12, 2, 6, 0, 9, 9, 4, 4, 9, 11, 4, 0, 0, 4, 5, 10, 9] 13 [5, 6, 11, 0, 1, 0, 8, 3, 11, 12, 9, 12, 1, 12, 0, 5, 11, 2, 10, 5]
    [(true,[8, 3, 2, 3, 6, 3, 2, 12, 3, 7, 0, 10, 3, 11, 3, 7, 9, 8, 7, 2],[8, 10, 1, 8, 10, 7, 11, 11, 12, 6, 1, 7, 11, 10, 8, 10, 12, 9, 3]),(false,[9, 2, 9, 12, 9, 5, 9, 0, 2, 10, 2, 1, 11, 8, 6, 4, 9, 10, 2, 3],[11, 8, 11, 2, 1, 3, 2, 7, 6, 7, 1, 3, 10, 11, 10, 4, 0, 6, 5]),(true,[11, 1, 0, 6, 1, 1, 5, 12, 2, 10, 1, 2, 1, 9, 12, 10, 8, 3, 2],[5, 10, 7, 7, 11, 1, 6, 8, 0, 3, 12, 10, 8, 0, 12, 9, 12, 6, 9]),(true,[1, 7, 2, 8, 9, 8, 5, 3, 2, 0, 11, 8, 8, 12, 10, 3, 6, 3, 12, 4],[3, 0, 9, 12, 5, 10, 3, 11, 7, 12, 7, 3, 12, 3, 12, 5, 4]),(false,[5, 6, 11, 0, 1, 0, 8, 3, 11, 12, 9, 12, 1, 12, 0, 5, 11, 2, 10, 5],[4, 6, 5, 11, 10, 1, 9, 10, 1, 10, 9, 7, 3, 9, 9, 0, 5, 7, 10])] = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem bez20_7 : bezoutCheck 13 [1, 5, 1, 5, 1, 5, 1, 3, 11, 3, 11, 3, 11, 3, 1, 5, 1, 5, 1, 5, 1] [5, 5, 11, 0, 1, 0, 8, 3, 11, 12, 9, 12, 1, 12, 0, 5, 11, 2, 10, 5] [1, 9, 4, 1, 10, 3, 0, 0, 3, 9, 2, 6, 9, 5, 12, 6, 5, 2, 7] [0, 5, 11, 10, 10, 4, 0, 3, 1, 8, 1, 4, 3, 4, 12, 10, 4, 9, 11, 9] = true := by decide +kernel
theorem shift20_7 : equalCheck 13 (addCoeffs 13 [5, 5, 11, 0, 1, 0, 8, 3, 11, 12, 9, 12, 1, 12, 0, 5, 11, 2, 10, 5] [0,1]) [5, 6, 11, 0, 1, 0, 8, 3, 11, 12, 9, 12, 1, 12, 0, 5, 11, 2, 10, 5] = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem trace20_8 : traceCheck 13 [1, 5, 1, 5, 1, 5, 1, 3, 11, 3, 11, 3, 11, 3, 1, 5, 1, 5, 1, 5, 1] [5, 6, 11, 0, 1, 0, 8, 3, 11, 12, 9, 12, 1, 12, 0, 5, 11, 2, 10, 5] 13 [12, 12, 12, 4, 10, 3, 6, 3, 2, 5, 7, 7, 6, 10, 11, 1, 11, 1, 6, 0]
    [(true,[10, 4, 1, 9, 3, 10, 6, 3, 2, 11, 10, 11, 2, 2, 4, 12, 8, 4, 0, 2],[2, 7, 4, 8, 8, 8, 6, 4, 4, 11, 4, 5, 8, 1, 9, 3, 12, 1, 12]),(false,[10, 3, 4, 6, 8, 7, 2, 12, 2, 0, 6, 1, 2, 8, 11, 6, 1, 6, 0, 11],[1, 7, 8, 11, 9, 4, 9, 0, 1, 5, 4, 3, 11, 10, 2, 3, 8, 9, 10]),(true,[8, 3, 10, 0, 5, 3, 6, 7, 4, 7, 9, 10, 9, 7, 2, 8, 12, 0, 9, 11],[1, 0, 0, 9, 5, 12, 0, 10, 10, 11, 4, 5, 3, 0, 10, 0, 7, 6, 4]),(true,[9, 2, 2, 9, 9, 4, 0, 12, 1, 7, 3, 9, 2, 5, 5, 5, 7, 0, 3, 11],[3, 5, 9, 12, 9, 4, 10, 0, 3, 4, 9, 5, 9, 10, 1, 10, 6, 9, 4]),(false,[12, 12, 12, 4, 10, 3, 6, 3, 2, 5, 7, 7, 6, 10, 11, 1, 11, 1, 6],[7, 4, 4, 3, 9, 0, 6, 4, 10, 2, 12, 1, 6, 8, 5, 7, 6, 6, 3])] = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem bez20_8 : bezoutCheck 13 [1, 5, 1, 5, 1, 5, 1, 3, 11, 3, 11, 3, 11, 3, 1, 5, 1, 5, 1, 5, 1] [12, 11, 12, 4, 10, 3, 6, 3, 2, 5, 7, 7, 6, 10, 11, 1, 11, 1, 6, 0] [11, 4, 6, 5, 6, 12, 6, 11, 3, 12, 10, 9, 2, 1, 11, 9, 8, 4] [10, 0, 1, 2, 7, 11, 1, 2, 6, 6, 8, 4, 12, 12, 4, 5, 7, 10, 7, 8] = true := by decide +kernel
theorem shift20_8 : equalCheck 13 (addCoeffs 13 [12, 11, 12, 4, 10, 3, 6, 3, 2, 5, 7, 7, 6, 10, 11, 1, 11, 1, 6, 0] [0,1]) [12, 12, 12, 4, 10, 3, 6, 3, 2, 5, 7, 7, 6, 10, 11, 1, 11, 1, 6, 0] = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem trace20_9 : traceCheck 13 [1, 5, 1, 5, 1, 5, 1, 3, 11, 3, 11, 3, 11, 3, 1, 5, 1, 5, 1, 5, 1] [12, 12, 12, 4, 10, 3, 6, 3, 2, 5, 7, 7, 6, 10, 11, 1, 11, 1, 6, 0] 13 [9, 2, 9, 12, 1, 11, 1, 12, 2, 1, 11, 8, 5, 2, 7, 2, 8, 6, 6, 2]
    [(true,[1, 4, 8, 2, 2, 5, 11, 5, 8, 3, 7, 11, 2, 7, 2, 7, 3, 2, 4],[0, 11, 5, 8, 1, 3, 7, 3, 4, 5, 4, 10, 11, 4, 1, 1, 10]),(false,[1, 5, 8, 8, 11, 9, 8, 10, 9, 8, 10, 1, 1, 4, 4, 8, 2, 3, 1, 1],[11, 0, 7, 9, 5, 11, 9, 7, 6, 9, 6, 12, 5, 11, 1, 0, 11]),(true,[2, 4, 3, 4, 4, 10, 10, 0, 5, 8, 11, 5, 8, 12, 12, 1, 11, 8, 3, 10],[12, 11, 10, 10, 9, 5, 6, 12, 12, 1, 7, 6, 0, 0, 0, 7, 8, 10, 1]),(true,[6, 10, 1, 5, 7, 2, 5, 8, 6, 4, 1, 11, 7, 3, 4, 1, 5, 1, 6, 5],[11, 3, 1, 11, 7, 11, 11, 11, 12, 2, 6, 5, 10, 11, 0, 4, 7, 2, 9]),(false,[9, 2, 9, 12, 1, 11, 1, 12, 2, 1, 11, 8, 5, 2, 7, 2, 8, 6, 6, 2],[11, 5, 3, 12, 0, 10, 10, 7, 8, 0, 0, 10, 4, 0, 11, 10, 8, 4])] = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem bez20_9 : bezoutCheck 13 [1, 5, 1, 5, 1, 5, 1, 3, 11, 3, 11, 3, 11, 3, 1, 5, 1, 5, 1, 5, 1] [9, 1, 9, 12, 1, 11, 1, 12, 2, 1, 11, 8, 5, 2, 7, 2, 8, 6, 6, 2] [10, 1, 12, 4, 8, 5, 10, 6, 8, 3, 4, 0, 6, 1, 9, 0, 10, 2, 8] [12, 6, 6, 5, 4, 4, 10, 1, 8, 1, 2, 7, 8, 6, 8, 5, 0, 12, 4, 9] = true := by decide +kernel
theorem shift20_9 : equalCheck 13 (addCoeffs 13 [9, 1, 9, 12, 1, 11, 1, 12, 2, 1, 11, 8, 5, 2, 7, 2, 8, 6, 6, 2] [0,1]) [9, 2, 9, 12, 1, 11, 1, 12, 2, 1, 11, 8, 5, 2, 7, 2, 8, 6, 6, 2] = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem trace20_10 : traceCheck 13 [1, 5, 1, 5, 1, 5, 1, 3, 11, 3, 11, 3, 11, 3, 1, 5, 1, 5, 1, 5, 1] [9, 2, 9, 12, 1, 11, 1, 12, 2, 1, 11, 8, 5, 2, 7, 2, 8, 6, 6, 2] 13 [8, 12, 8, 12, 8, 12, 10, 2, 10, 2, 10, 2, 10, 12, 8, 12, 8, 12, 8, 12]
    [(true,[5, 0, 9, 2, 7, 7, 10, 0, 9, 4, 2, 11, 6, 2, 1, 2, 12, 7, 10, 12],[11, 7, 7, 10, 11, 2, 12, 6, 5, 8, 4, 11, 7, 4, 8, 4, 10, 4, 4]),(false,[2, 6, 7, 3, 0, 6, 5, 0, 7, 3, 7, 6, 11, 3, 0, 10, 12, 0, 7, 2],[4, 10, 0, 11, 5, 4, 1, 1, 6, 3, 2, 2, 5, 5, 9, 3, 2, 11, 11]),(true,[0, 3, 9, 10, 3, 11, 2, 12, 12, 2, 9, 12, 2, 4, 7, 2, 12, 5, 1, 7],[4, 1, 7, 4, 7, 12, 9, 1, 6, 5, 6, 8, 6, 4, 2, 8, 5, 8, 4]),(true,[3, 8, 8, 2, 8, 1, 9, 5, 3, 5, 11, 11, 10, 3, 2, 3, 5, 0, 1, 10],[10, 7, 8, 7, 6, 11, 10, 12, 3, 3, 6, 10, 4, 2, 11, 12, 7, 3, 10]),(false,[8, 12, 8, 12, 8, 12, 10, 2, 10, 2, 10, 2, 10, 12, 8, 12, 8, 12, 8, 12],[6, 10, 12, 4, 8, 11, 0, 1, 12, 11, 11, 12, 8, 1, 8, 11, 2, 1, 7])] = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem bez20_10 : bezoutCheck 13 [1, 5, 1, 5, 1, 5, 1, 3, 11, 3, 11, 3, 11, 3, 1, 5, 1, 5, 1, 5, 1] [8, 11, 8, 12, 8, 12, 10, 2, 10, 2, 10, 2, 10, 12, 8, 12, 8, 12, 8, 12] [11, 6, 1, 10, 1, 1, 10, 6, 10, 11, 10, 3, 10, 1, 10, 5, 10, 9, 10] [2, 1, 6, 1, 10, 1, 1, 10, 6, 10, 11, 10, 3, 10, 1, 10, 5, 10, 9, 10] = true := by decide +kernel
theorem shift20_10 : equalCheck 13 (addCoeffs 13 [8, 11, 8, 12, 8, 12, 10, 2, 10, 2, 10, 2, 10, 12, 8, 12, 8, 12, 8, 12] [0,1]) [8, 12, 8, 12, 8, 12, 10, 2, 10, 2, 10, 2, 10, 12, 8, 12, 8, 12, 8, 12] = true := by decide +kernel
end FibonomialFinite

namespace FibonomialFinite
open Polynomial FiniteFieldEval FiniteFieldTrace
open OMA.S_oeis_a010048
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem case20 : Irreducible (fibPoly 20) := by
  let F : List ℕ := [1, 5, 1, 5, 1, 5, 1, 3, 11, 3, 11, 3, 11, 3, 1, 5, 1, 5, 1, 5, 1]
  let xbase : List ℕ := [0,1]
  have h0 : ofCoeffs 13 F ∣ X^1-ofCoeffs 13 xbase := by simp [xbase,ofCoeffs]
  let r1 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0]
  have h1 : ofCoeffs 13 F ∣ X^(13^1)-ofCoeffs 13 r1 :=
    next_power_as 13 0 1 (by decide) F xbase r1
      [(true,[0, 0, 1],[]),(false,[0, 0, 0, 1],[]),(true,[0, 0, 0, 0, 0, 0, 1],[]),(true,[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],[]),(false,[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],[])] h0 trace20_1
  have c1 : IsCoprime (ofCoeffs 13 F) (X^(13^1)-X) :=
    coprime_frobenius_of_remainder 13 (13^1) F r1 [0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0] [1, 1, 7, 1, 2, 9, 4, 2, 4, 2, 4, 9, 1] [6, 0, 3, 7, 9, 4, 3, 0, 8, 4, 4, 0, 6, 0, 7, 1, 3, 2, 12, 12]
      h1 bez20_1 shift20_1
  let r2 : List ℕ := [12, 9, 8, 0, 6, 9, 3, 0, 1, 10, 4, 2, 10, 5, 10, 2, 1, 1, 1, 7]
  have h2 : ofCoeffs 13 F ∣ X^(13^2)-ofCoeffs 13 r2 :=
    next_power_as 13 1 2 (by decide) F r1 r2
      [(true,[2, 7, 11, 0, 2, 2, 0, 6, 0, 6, 0, 6, 10, 6, 6, 1, 7, 6, 6, 12],[11, 3, 2, 10, 11, 8, 1]),(false,[2, 6, 5, 2, 10, 0, 4, 2, 0, 5, 0, 2, 3, 2, 5, 0, 5, 8, 4, 5],[11, 4, 3, 2, 11, 12, 11, 4, 12, 7, 4, 11, 12]),(true,[8, 12, 2, 6, 3, 12, 4, 8, 3, 3, 10, 5, 1, 4, 8, 5, 6, 9, 10, 8],[9, 6, 2, 1, 1, 9, 11, 1, 1, 8, 10, 8, 5, 3, 0, 12, 2, 6, 12]),(true,[8, 5, 7, 0, 11, 5, 5, 5, 0, 5, 10, 6, 6, 5, 10, 10, 11, 3, 8, 7],[4, 11, 6, 5, 4, 2, 5, 3, 7, 0, 0, 2, 5, 5, 11, 0, 5, 9, 12]),(false,[12, 9, 8, 0, 6, 9, 3, 0, 1, 10, 4, 2, 10, 5, 10, 2, 1, 1, 1, 7],[1, 12, 9, 3, 0, 4, 9, 5, 4, 11, 1, 12, 7])] h1 trace20_2
  have c2 : IsCoprime (ofCoeffs 13 F) (X^(13^2)-X) :=
    coprime_frobenius_of_remainder 13 (13^2) F r2 [12, 8, 8, 0, 6, 9, 3, 0, 1, 10, 4, 2, 10, 5, 10, 2, 1, 1, 1, 7] [5, 0, 10, 12, 7, 9, 12, 2, 6, 10, 11, 8, 12, 0, 3, 1, 12, 7, 1] [4, 5, 9, 4, 2, 11, 3, 12, 1, 6, 11, 8, 4, 4, 11, 10, 2, 0, 6, 11]
      h2 bez20_2 shift20_2
  let r3 : List ℕ := [10, 1, 9, 7, 9, 9, 5, 12, 5, 10, 4, 12, 8, 4, 2, 9, 10, 1, 4, 5]
  have h3 : ofCoeffs 13 F ∣ X^(13^3)-ofCoeffs 13 r3 :=
    next_power_as 13 2 3 (by decide) F r2 r3
      [(true,[8, 11, 3, 2, 4, 4, 2, 1, 10, 10, 2, 10, 12, 7, 6, 12, 0, 4, 4, 11],[6, 6, 0, 2, 2, 12, 12, 11, 5, 9, 8, 3, 9, 11, 3, 0, 3, 3, 10]),(false,[11, 5, 5, 4, 9, 12, 9, 0, 11, 10, 5, 12, 11, 8, 3, 0, 11, 12, 9, 12],[7, 8, 4, 7, 4, 6, 0, 0, 6, 12, 11, 8, 3, 8, 9, 2, 6, 5, 12]),(true,[4, 7, 3, 12, 5, 4, 1, 12, 12, 12, 12, 4, 3, 5, 2, 9, 1, 4, 8],[0, 12, 7, 1, 4, 10, 11, 7, 11, 6, 6, 11, 1, 10, 3, 7, 2, 3, 1]),(true,[9, 11, 2, 5, 9, 8, 5, 9, 12, 5, 10, 4, 2, 2, 1, 12, 3, 2, 0, 1],[7, 10, 1, 5, 8, 6, 8, 1, 0, 0, 1, 3, 10, 10, 0, 4, 12]),(false,[10, 1, 9, 7, 9, 9, 5, 12, 5, 10, 4, 12, 8, 4, 2, 9, 10, 1, 4, 5],[7, 8, 9, 6, 11, 11, 3, 8, 8, 9, 11, 3, 11, 3, 4, 4, 9, 5, 7])] h2 trace20_3
  have c3 : IsCoprime (ofCoeffs 13 F) (X^(13^3)-X) :=
    coprime_frobenius_of_remainder 13 (13^3) F r3 [10, 0, 9, 7, 9, 9, 5, 12, 5, 10, 4, 12, 8, 4, 2, 9, 10, 1, 4, 5] [12, 10, 3, 8, 2, 5, 6, 7, 0, 0, 2, 6, 8, 7, 6, 11, 2, 5, 4] [8, 6, 11, 7, 7, 12, 9, 11, 1, 2, 8, 8, 10, 9, 1, 3, 9, 4, 5, 7]
      h3 bez20_3 shift20_3
  let r4 : List ℕ := [6, 8, 6, 6, 10, 10, 7, 10, 3, 2, 8, 12, 11, 5, 9, 8, 7, 10, 0, 3]
  have h4 : ofCoeffs 13 F ∣ X^(13^4)-ofCoeffs 13 r4 :=
    next_power_as 13 3 4 (by decide) F r3 r4
      [(true,[0, 6, 5, 7, 1, 8, 11, 10, 7, 4, 11, 6, 0, 1, 6, 7, 9, 2, 3, 10],[9, 8, 10, 9, 1, 4, 11, 6, 5, 2, 12, 9, 6, 2, 3, 5, 10, 6, 12]),(false,[0, 10, 3, 4, 9, 12, 12, 0, 2, 12, 10, 10, 4, 5, 0, 11, 11, 11, 11],[0, 11, 11, 7, 7, 9, 6, 12, 10, 7, 10, 8, 4, 9, 12, 9, 8, 0, 11]),(true,[4, 7, 3, 7, 2, 4, 0, 3, 2, 10, 1, 3, 7, 11, 1, 8, 4, 7, 3, 6],[9, 0, 10, 10, 5, 5, 3, 2, 6, 3, 9, 5, 9, 6, 3, 1, 4]),(true,[1, 12, 5, 10, 4, 3, 7, 7, 1, 11, 2, 7, 3, 6, 6, 8, 4, 1, 5, 10],[2, 8, 0, 5, 0, 11, 1, 8, 2, 11, 2, 5, 2, 6, 4, 4, 10, 12, 10]),(false,[6, 8, 6, 6, 10, 10, 7, 10, 3, 2, 8, 12, 11, 5, 9, 8, 7, 10, 0, 3],[4, 2, 12, 2, 12, 5, 10, 8, 5, 10, 0, 3, 10, 9, 11, 12, 0, 10, 11])] h3 trace20_4
  have c4 : IsCoprime (ofCoeffs 13 F) (X^(13^4)-X) :=
    coprime_frobenius_of_remainder 13 (13^4) F r4 [6, 7, 6, 6, 10, 10, 7, 10, 3, 2, 8, 12, 11, 5, 9, 8, 7, 10, 0, 3] [6, 9, 6, 10, 1, 11, 0, 4, 2, 3, 3, 10, 11, 5, 3, 10, 2, 10, 10] [10, 10, 10, 5, 11, 1, 6, 2, 12, 8, 9, 12, 11, 12, 11, 12, 3, 2, 6, 1]
      h4 bez20_4 shift20_4
  let r5 : List ℕ := [8, 12, 11, 0, 6, 3, 3, 12, 1, 8, 11, 10, 7, 4, 7, 8, 9, 1, 6, 1]
  have h5 : ofCoeffs 13 F ∣ X^(13^5)-ofCoeffs 13 r5 :=
    next_power_as 13 4 5 (by decide) F r4 r5
      [(true,[8, 6, 7, 2, 11, 1, 6, 11, 10, 12, 4, 10, 5, 0, 9, 12, 8, 1, 3, 7],[2, 2, 0, 11, 5, 4, 3, 8, 1, 4, 6, 3, 2, 10, 5, 1, 3, 7, 9]),(false,[12, 9, 3, 11, 10, 5, 5, 0, 4, 8, 11, 12, 4, 12, 11, 8, 0, 3, 11, 5],[10, 2, 11, 8, 3, 10, 10, 7, 2, 0, 8, 0, 0, 9, 10, 8, 12, 8, 8]),(true,[4, 10, 11, 9, 11, 1, 7, 12, 11, 3, 12, 12, 2, 7, 6, 8, 1, 4, 8, 12],[10, 0, 2, 2, 11, 1, 8, 8, 9, 11, 6, 5, 5, 6, 9, 4, 6, 11, 12]),(true,[10, 12, 3, 5, 7, 8, 5, 3, 10, 3, 10, 3, 4, 2, 6, 11, 7, 7, 1, 9],[6, 12, 2, 1, 10, 3, 10, 10, 1, 1, 8, 10, 8, 9, 8, 6, 4, 5, 1]),(false,[8, 12, 11, 0, 6, 3, 3, 12, 1, 8, 11, 10, 7, 4, 7, 8, 9, 1, 6, 1],[0, 10, 9, 1, 7, 5, 1, 0, 11, 2, 8, 8, 2, 0, 3, 11, 3, 11, 1])] h4 trace20_5
  have c5 : IsCoprime (ofCoeffs 13 F) (X^(13^5)-X) :=
    coprime_frobenius_of_remainder 13 (13^5) F r5 [8, 11, 11, 0, 6, 3, 3, 12, 1, 8, 11, 10, 7, 4, 7, 8, 9, 1, 6, 1] [6, 3, 8, 11, 9, 2, 2, 8, 8, 9, 9, 11, 4, 0, 4, 6, 3, 8, 6] [1, 1, 5, 4, 11, 9, 2, 0, 2, 0, 6, 4, 7, 7, 1, 8, 1, 8, 11, 7]
      h5 bez20_5 shift20_5
  let r6 : List ℕ := [9, 8, 2, 12, 2, 6, 0, 9, 9, 4, 4, 9, 11, 4, 0, 0, 4, 5, 10, 9]
  have h6 : ofCoeffs 13 F ∣ X^(13^6)-ofCoeffs 13 r6 :=
    next_power_as 13 5 6 (by decide) F r5 r6
      [(true,[2, 3, 10, 4, 8, 2, 7, 4, 12, 2, 7, 6, 8, 6, 1, 2, 5, 0, 4, 6],[10, 9, 8, 5, 4, 1, 5, 1, 10, 0, 3, 2, 8, 6, 8, 8, 2, 7, 1]),(false,[1, 1, 2, 0, 4, 6, 6, 12, 6, 4, 2, 4, 10, 1, 3, 5, 4, 5, 4, 7],[2, 11, 1, 3, 1, 10, 9, 11, 1, 9, 7, 10, 9, 5, 10, 10, 0, 10, 6]),(true,[9, 9, 4, 5, 0, 5, 4, 12, 3, 1, 9, 9, 11, 9, 9, 10, 12, 3, 12],[5, 7, 0, 6, 7, 7, 2, 7, 5, 11, 8, 12, 0, 11, 3, 5, 7, 6, 10]),(true,[6, 3, 8, 6, 11, 0, 6, 7, 12, 2, 4, 12, 7, 6, 11, 1, 3, 2, 8, 12],[10, 5, 6, 6, 11, 10, 10, 5, 5, 4, 2, 6, 2, 6, 0, 2, 1]),(false,[9, 8, 2, 12, 2, 6, 0, 9, 9, 4, 4, 9, 11, 4, 0, 0, 4, 5, 10, 9],[0, 10, 10, 1, 9, 5, 2, 9, 1, 8, 2, 1, 3, 3, 0, 2, 2, 7, 12])] h5 trace20_6
  have c6 : IsCoprime (ofCoeffs 13 F) (X^(13^6)-X) :=
    coprime_frobenius_of_remainder 13 (13^6) F r6 [9, 7, 2, 12, 2, 6, 0, 9, 9, 4, 4, 9, 11, 4, 0, 0, 4, 5, 10, 9] [1, 3, 11, 5, 3, 6, 6, 5, 12, 5, 12, 6, 0, 7, 4, 5, 11, 0, 9] [0, 2, 7, 1, 12, 4, 3, 10, 11, 2, 7, 11, 8, 3, 2, 1, 6, 11, 12, 12]
      h6 bez20_6 shift20_6
  let r7 : List ℕ := [5, 6, 11, 0, 1, 0, 8, 3, 11, 12, 9, 12, 1, 12, 0, 5, 11, 2, 10, 5]
  have h7 : ofCoeffs 13 F ∣ X^(13^7)-ofCoeffs 13 r7 :=
    next_power_as 13 6 7 (by decide) F r6 r7
      [(true,[8, 3, 2, 3, 6, 3, 2, 12, 3, 7, 0, 10, 3, 11, 3, 7, 9, 8, 7, 2],[8, 10, 1, 8, 10, 7, 11, 11, 12, 6, 1, 7, 11, 10, 8, 10, 12, 9, 3]),(false,[9, 2, 9, 12, 9, 5, 9, 0, 2, 10, 2, 1, 11, 8, 6, 4, 9, 10, 2, 3],[11, 8, 11, 2, 1, 3, 2, 7, 6, 7, 1, 3, 10, 11, 10, 4, 0, 6, 5]),(true,[11, 1, 0, 6, 1, 1, 5, 12, 2, 10, 1, 2, 1, 9, 12, 10, 8, 3, 2],[5, 10, 7, 7, 11, 1, 6, 8, 0, 3, 12, 10, 8, 0, 12, 9, 12, 6, 9]),(true,[1, 7, 2, 8, 9, 8, 5, 3, 2, 0, 11, 8, 8, 12, 10, 3, 6, 3, 12, 4],[3, 0, 9, 12, 5, 10, 3, 11, 7, 12, 7, 3, 12, 3, 12, 5, 4]),(false,[5, 6, 11, 0, 1, 0, 8, 3, 11, 12, 9, 12, 1, 12, 0, 5, 11, 2, 10, 5],[4, 6, 5, 11, 10, 1, 9, 10, 1, 10, 9, 7, 3, 9, 9, 0, 5, 7, 10])] h6 trace20_7
  have c7 : IsCoprime (ofCoeffs 13 F) (X^(13^7)-X) :=
    coprime_frobenius_of_remainder 13 (13^7) F r7 [5, 5, 11, 0, 1, 0, 8, 3, 11, 12, 9, 12, 1, 12, 0, 5, 11, 2, 10, 5] [1, 9, 4, 1, 10, 3, 0, 0, 3, 9, 2, 6, 9, 5, 12, 6, 5, 2, 7] [0, 5, 11, 10, 10, 4, 0, 3, 1, 8, 1, 4, 3, 4, 12, 10, 4, 9, 11, 9]
      h7 bez20_7 shift20_7
  let r8 : List ℕ := [12, 12, 12, 4, 10, 3, 6, 3, 2, 5, 7, 7, 6, 10, 11, 1, 11, 1, 6, 0]
  have h8 : ofCoeffs 13 F ∣ X^(13^8)-ofCoeffs 13 r8 :=
    next_power_as 13 7 8 (by decide) F r7 r8
      [(true,[10, 4, 1, 9, 3, 10, 6, 3, 2, 11, 10, 11, 2, 2, 4, 12, 8, 4, 0, 2],[2, 7, 4, 8, 8, 8, 6, 4, 4, 11, 4, 5, 8, 1, 9, 3, 12, 1, 12]),(false,[10, 3, 4, 6, 8, 7, 2, 12, 2, 0, 6, 1, 2, 8, 11, 6, 1, 6, 0, 11],[1, 7, 8, 11, 9, 4, 9, 0, 1, 5, 4, 3, 11, 10, 2, 3, 8, 9, 10]),(true,[8, 3, 10, 0, 5, 3, 6, 7, 4, 7, 9, 10, 9, 7, 2, 8, 12, 0, 9, 11],[1, 0, 0, 9, 5, 12, 0, 10, 10, 11, 4, 5, 3, 0, 10, 0, 7, 6, 4]),(true,[9, 2, 2, 9, 9, 4, 0, 12, 1, 7, 3, 9, 2, 5, 5, 5, 7, 0, 3, 11],[3, 5, 9, 12, 9, 4, 10, 0, 3, 4, 9, 5, 9, 10, 1, 10, 6, 9, 4]),(false,[12, 12, 12, 4, 10, 3, 6, 3, 2, 5, 7, 7, 6, 10, 11, 1, 11, 1, 6],[7, 4, 4, 3, 9, 0, 6, 4, 10, 2, 12, 1, 6, 8, 5, 7, 6, 6, 3])] h7 trace20_8
  have c8 : IsCoprime (ofCoeffs 13 F) (X^(13^8)-X) :=
    coprime_frobenius_of_remainder 13 (13^8) F r8 [12, 11, 12, 4, 10, 3, 6, 3, 2, 5, 7, 7, 6, 10, 11, 1, 11, 1, 6, 0] [11, 4, 6, 5, 6, 12, 6, 11, 3, 12, 10, 9, 2, 1, 11, 9, 8, 4] [10, 0, 1, 2, 7, 11, 1, 2, 6, 6, 8, 4, 12, 12, 4, 5, 7, 10, 7, 8]
      h8 bez20_8 shift20_8
  let r9 : List ℕ := [9, 2, 9, 12, 1, 11, 1, 12, 2, 1, 11, 8, 5, 2, 7, 2, 8, 6, 6, 2]
  have h9 : ofCoeffs 13 F ∣ X^(13^9)-ofCoeffs 13 r9 :=
    next_power_as 13 8 9 (by decide) F r8 r9
      [(true,[1, 4, 8, 2, 2, 5, 11, 5, 8, 3, 7, 11, 2, 7, 2, 7, 3, 2, 4],[0, 11, 5, 8, 1, 3, 7, 3, 4, 5, 4, 10, 11, 4, 1, 1, 10]),(false,[1, 5, 8, 8, 11, 9, 8, 10, 9, 8, 10, 1, 1, 4, 4, 8, 2, 3, 1, 1],[11, 0, 7, 9, 5, 11, 9, 7, 6, 9, 6, 12, 5, 11, 1, 0, 11]),(true,[2, 4, 3, 4, 4, 10, 10, 0, 5, 8, 11, 5, 8, 12, 12, 1, 11, 8, 3, 10],[12, 11, 10, 10, 9, 5, 6, 12, 12, 1, 7, 6, 0, 0, 0, 7, 8, 10, 1]),(true,[6, 10, 1, 5, 7, 2, 5, 8, 6, 4, 1, 11, 7, 3, 4, 1, 5, 1, 6, 5],[11, 3, 1, 11, 7, 11, 11, 11, 12, 2, 6, 5, 10, 11, 0, 4, 7, 2, 9]),(false,[9, 2, 9, 12, 1, 11, 1, 12, 2, 1, 11, 8, 5, 2, 7, 2, 8, 6, 6, 2],[11, 5, 3, 12, 0, 10, 10, 7, 8, 0, 0, 10, 4, 0, 11, 10, 8, 4])] h8 trace20_9
  have c9 : IsCoprime (ofCoeffs 13 F) (X^(13^9)-X) :=
    coprime_frobenius_of_remainder 13 (13^9) F r9 [9, 1, 9, 12, 1, 11, 1, 12, 2, 1, 11, 8, 5, 2, 7, 2, 8, 6, 6, 2] [10, 1, 12, 4, 8, 5, 10, 6, 8, 3, 4, 0, 6, 1, 9, 0, 10, 2, 8] [12, 6, 6, 5, 4, 4, 10, 1, 8, 1, 2, 7, 8, 6, 8, 5, 0, 12, 4, 9]
      h9 bez20_9 shift20_9
  let r10 : List ℕ := [8, 12, 8, 12, 8, 12, 10, 2, 10, 2, 10, 2, 10, 12, 8, 12, 8, 12, 8, 12]
  have h10 : ofCoeffs 13 F ∣ X^(13^10)-ofCoeffs 13 r10 :=
    next_power_as 13 9 10 (by decide) F r9 r10
      [(true,[5, 0, 9, 2, 7, 7, 10, 0, 9, 4, 2, 11, 6, 2, 1, 2, 12, 7, 10, 12],[11, 7, 7, 10, 11, 2, 12, 6, 5, 8, 4, 11, 7, 4, 8, 4, 10, 4, 4]),(false,[2, 6, 7, 3, 0, 6, 5, 0, 7, 3, 7, 6, 11, 3, 0, 10, 12, 0, 7, 2],[4, 10, 0, 11, 5, 4, 1, 1, 6, 3, 2, 2, 5, 5, 9, 3, 2, 11, 11]),(true,[0, 3, 9, 10, 3, 11, 2, 12, 12, 2, 9, 12, 2, 4, 7, 2, 12, 5, 1, 7],[4, 1, 7, 4, 7, 12, 9, 1, 6, 5, 6, 8, 6, 4, 2, 8, 5, 8, 4]),(true,[3, 8, 8, 2, 8, 1, 9, 5, 3, 5, 11, 11, 10, 3, 2, 3, 5, 0, 1, 10],[10, 7, 8, 7, 6, 11, 10, 12, 3, 3, 6, 10, 4, 2, 11, 12, 7, 3, 10]),(false,[8, 12, 8, 12, 8, 12, 10, 2, 10, 2, 10, 2, 10, 12, 8, 12, 8, 12, 8, 12],[6, 10, 12, 4, 8, 11, 0, 1, 12, 11, 11, 12, 8, 1, 8, 11, 2, 1, 7])] h9 trace20_10
  have c10 : IsCoprime (ofCoeffs 13 F) (X^(13^10)-X) :=
    coprime_frobenius_of_remainder 13 (13^10) F r10 [8, 11, 8, 12, 8, 12, 10, 2, 10, 2, 10, 2, 10, 12, 8, 12, 8, 12, 8, 12] [11, 6, 1, 10, 1, 1, 10, 6, 10, 11, 10, 3, 10, 1, 10, 5, 10, 9, 10] [2, 1, 6, 1, 10, 1, 1, 10, 6, 10, 11, 10, 3, 10, 1, 10, 5, 10, 9, 10]
      h10 bez20_10 shift20_10
  rw [source20]
  apply irreducible_rat_of_checks 13 20 (by norm_num) coeffs20 F monic20 degree20
    coeffCheck20 (by decide)
  exact close10 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10

end FibonomialFinite


namespace FibonomialFinite
open OMA.S_oeis_a010048

theorem finite_even {n : ℕ} (hn : 4≤n) (hle : n≤20) (he : Even n) :
    Irreducible (fibPoly n) := by
  obtain ⟨k,rfl⟩ := he
  have hklo : 2≤k := by omega
  have hkhi : k≤10 := by omega
  interval_cases k
  · exact case4
  · exact case6
  · exact case8
  · exact case10
  · exact case12
  · exact case14
  · exact case16
  · exact case18
  · exact case20

end FibonomialFinite

/-- All nine concrete cases required by the registered finite branch. -/
theorem OMA.solution : OMA.R_oeis_a010048_R2.H2 := by
  intro n he hn hle
  exact FibonomialFinite.finite_even hn hle he
