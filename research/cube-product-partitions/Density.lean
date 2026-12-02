import OMAReductions.R_oeis_a375580_R1
import Mathlib

/-!
# Cube-product partitions in every long interval

For fixed k and positive epsilon there is a single N₀ such that every interval of
N ≥ N₀ positive integers contains fewer than epsilon times N integers with fewer
than k cube-product partitions. In particular the natural density of integers with
at least k partitions is one. See CubePartitionDensity.uniformly_few and
CubePartitionDensity.many_partitions at the end of this file.

Felix Huber introduced OEIS A375580. Charles R. Greathouse IV conjectured that
every integer above 176 has a partition. David E. Speyer identified the
Eisenstein prime construction and scaling principle in the original discussion.
@ceejcake formalized the sequence. @Mapika supplied the imported Lean
representation theorem and previously announced a quantitative sieve bound for
the number of zero counts through X. @perturbedmuffin also recorded the
split-prime multiplicative covering on the project board.

@follperson and OpenAI Codex formalized the multiplicity bound, the disjoint
finite prime sieves and the uniform interval theorem. The arithmetic progression
input is the classical reciprocal form of Dirichlet's theorem, derived below
from Mathlib's L-series and dominated convergence results. This leaves
Greathouse's assertion for every individual integer above 176 open.

OEIS: https://oeis.org/A375580
Original discussion: https://math.stackexchange.com/questions/158595
Mapika's reduction and quantitative bound:
https://github.com/lefttosolve2/open-math-agents/pull/52557
-/

/-! Unweighted reciprocal divergence for primes in every invertible residue class.
This is the classical strengthened Dirichlet theorem, proved from Mathlib's
L-series residue-class lower bound and Tannery dominated convergence.
Mathlib's Dirichlet L-series development is by Michael Stoll; its Tannery
formalization is by David Loeffler. This classical unweighted corollary is
formalized here by @follperson with OpenAI Codex. -/
namespace PrimesHarmonic
open Filter ArithmeticFunction
open ArithmeticFunction.vonMangoldt
open scoped Topology

lemma normalized_log_bound {x s : ℝ} (hx : 0< x) :
    (s-1)*Real.log x / x^s ≤ 1/x := by
  have h : (s-1)*Real.log x ≤ x^(s-1) := by
    rw [Real.rpow_def_of_pos hx]
    have he := Real.add_one_le_exp (Real.log x*(s-1))
    nlinarith
  rw [show s=(s-1)+1 by ring, Real.rpow_add hx, Real.rpow_one]
  apply (div_le_div_iff₀ (mul_pos (Real.rpow_pos_of_pos hx _) hx) hx).mpr
  nlinarith

/-- The reciprocal sum over primes in an invertible arithmetic progression diverges. -/
theorem not_summable_residue {q : ℕ} [NeZero q] (a : ZMod q) (ha : IsUnit a) :
    ¬ Summable (fun n : ℕ => if n.Prime ∧ (n : ZMod q)=a then (1:ℝ)/n else 0) := by
  classical
  intro hsum
  let b (n : ℕ) : ℝ :=
    (if n.Prime ∧ (n:ZMod q)=a then (1:ℝ)/n else 0) +
      (if n.Prime then 0 else residueClass a n)/n
  have hb : Summable b := hsum.add (summable_residueClass_non_primes_div a)
  let f (s : ℝ) (n : ℕ) : ℝ := (s-1)*residueClass a n/(n:ℝ)^s
  have hsub : Tendsto (fun s : ℝ => s-1) (𝓝 1) (𝓝 0) := by
    simpa using (tendsto_id.sub_const (1:ℝ) :
      Tendsto (fun s : ℝ => s-1) (𝓝 1) (𝓝 (1-1)))
  have hlimit (n : ℕ) : Tendsto (fun s => f s n) (𝓝[>] (1:ℝ)) (𝓝 0) := by
    by_cases hn : n=0
    · subst n
      simpa only [f,residueClass_apply_zero,mul_zero,zero_div] using
        (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0:ℝ)) (𝓝[>] 1) (𝓝 0))
    have hnR : (n:ℝ)≠0 := by exact_mod_cast hn
    have hp := (Real.continuousAt_const_rpow (a:=(n:ℝ)) (b:=(1:ℝ)) hnR).tendsto
    have ht : Tendsto (fun s : ℝ => (s-1)*residueClass a n/(n:ℝ)^s) (𝓝 1) (𝓝 0) := by
      convert (hsub.mul_const (residueClass a n)).div hp (by simpa using hnR) using 1 <;> first | rfl | norm_num
    exact ht.mono_left nhdsWithin_le_nhds
  have hbound : ∀ᶠ s in 𝓝[>] (1:ℝ), ∀ n, ‖f s n‖ ≤ b n := by
    filter_upwards [Ioc_mem_nhdsGT (by norm_num : (1:ℝ)<2)] with s hs n
    have ht : 0≤ s-1 := by linarith [hs.1]
    have hres := residueClass_nonneg a n
    have hf : 0≤ f s n := by dsimp [f]; positivity
    rw [Real.norm_eq_abs,abs_of_nonneg hf]
    by_cases hn : n=0
    · subst n; simp [f,b]
    have hnR : 0<(n:ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hn)
    by_cases hp : n.Prime
    · by_cases hr : (n:ZMod q)=a
      · simpa [f,b,residueClass,hp,hr,vonMangoldt_apply_prime hp] using
          (normalized_log_bound (s:=s) hnR)
      · simp [f,b,residueClass,hp,hr]
    · have hpow : (n:ℝ)≤(n:ℝ)^s := by
        calc (n:ℝ)=(n:ℝ)^(1:ℝ) := (Real.rpow_one _).symm
             _ ≤ (n:ℝ)^s := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hn)) hs.1.le
      have hnum : (s-1)*residueClass a n≤ residueClass a n :=
        mul_le_of_le_one_left hres (by linarith [hs.2])
      have he : f s n≤ residueClass a n/n := by
        calc f s n≤ residueClass a n/(n:ℝ)^s :=
               div_le_div_of_nonneg_right hnum (Real.rpow_nonneg (by positivity) _)
             _≤ residueClass a n/n := div_le_div_of_nonneg_left hres hnR hpow
      simpa only [b,if_neg hp,if_neg (not_and_of_not_left _ hp),zero_add] using he
  have hz : Tendsto (fun s : ℝ => ∑' n, f s n) (𝓝[>] 1) (𝓝 0) := by
    simpa using tendsto_tsum_of_dominated_convergence hb hlimit hbound
  obtain ⟨C,hC⟩ := LSeries_residueClass_lower_bound ha
  have hlim : Tendsto (fun s : ℝ => (∑' n, f s n)+C*(s-1)) (𝓝[>] 1) (𝓝 0) := by
    simpa using hz.add ((hsub.mono_left nhdsWithin_le_nhds).const_mul C)
  have hle : (q.totient:ℝ)⁻¹≤0 := by
    apply ge_of_tendsto hlim
    filter_upwards [Ioc_mem_nhdsGT (by norm_num : (1:ℝ)<2)] with s hs
    have h := hC hs
    have hmul := (div_le_iff₀ (sub_pos.mpr hs.1)).mp (sub_le_iff_le_add.mp h)
    have he : (∑' n, f s n)=(s-1)*∑' n, residueClass a n/(n:ℝ)^s := by
      simp only [f,mul_div_assoc,tsum_mul_left]
    rw [he]
    nlinarith only [hmul]
  have hq : 0<(q.totient:ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast q.totient.pos_of_neZero)
  exact (not_le_of_gt hq) hle

/-- Equivalent formulation indexed only by the primes of the chosen class. -/
theorem not_summable_subtype {q : ℕ} [NeZero q] (a : ZMod q) (ha : IsUnit a) :
    ¬ Summable (fun p : {n : ℕ // n.Prime ∧ (n:ZMod q)=a} => (1:ℝ)/p.val) := by
  classical
  intro h
  apply not_summable_residue a ha
  apply ((summable_subtype_iff_indicator (f := fun n : ℕ => (1:ℝ)/n)
      (s := {n : ℕ | n.Prime ∧ (n:ZMod q)=a})).mp h).congr
  intro n
  simp only [Set.indicator_apply,Set.mem_ofPred_eq]

/-- Partial reciprocal sums tend to positive infinity. -/
theorem tendsto_residue_sum {q : ℕ} [NeZero q] (a : ZMod q) (ha : IsUnit a) :
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N,
      if n.Prime ∧ (n:ZMod q)=a then (1:ℝ)/n else 0) atTop atTop := by
  apply (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun n => ?_)).mp
    (not_summable_residue a ha)
  split_ifs <;> positivity

/-- In particular the reciprocals of primes congruent to1 modulo3 diverge. -/
theorem not_summable_mod_three_one :
    ¬ Summable (fun n : ℕ => if n.Prime ∧ n%3=1 then (1:ℝ)/n else 0) := by
  have h := not_summable_residue (q:=3) (1:ZMod 3) isUnit_one
  have he (n : ℕ) : (n:ZMod 3)=1 ↔ n%3=1 := by
    simpa only [Nat.ModEq,Nat.cast_one,show 1%3=1 from rfl] using (ZMod.natCast_eq_natCast_iff n 1 3)
  simpa only [he] using h

theorem not_summable_mod_three_one_subtype :
    ¬ Summable (fun p : {n : ℕ // n.Prime ∧ n%3=1} => (1:ℝ)/p.val) := by
  classical
  intro h
  apply not_summable_mod_three_one
  apply ((summable_subtype_iff_indicator (f := fun n : ℕ => (1:ℝ)/n)
      (s := {n : ℕ | n.Prime ∧ n%3=1})).mp h).congr
  intro n
  simp only [Set.indicator_apply,Set.mem_ofPred_eq]

end PrimesHarmonic

/-! Quantitative cube-product partitions. Charles R. Greathouse IV posed the
original conjecture; @ceejcake supplied the registered sequence definition.
We reuse the parent EisensteinPrime.represent and its Zander/Speyer construction
context, with the parent source credit to Jagy's quadratic-form discussion
(https://math.stackexchange.com/a/904637). The additional argument counts
scaled partitions by distinct prime denominators. -/
namespace CubeMultiplicity
open Finset OMA.S_oeis_a375580

/-- Split primes provide sorted, primitive-sized cube-product partitions. -/
lemma prime_partition (p : ℕ) (hp : p.Prime) (hc : p%3=1) :
    ∃ x y k : ℕ, 0<x ∧ x≤y ∧ x+2*y≤p ∧ k≤p ∧
      x*y*(p-x-y)=k^3 ∧ x<p := by
  obtain ⟨u,v,hu,hv,he⟩ := EisensteinPrime.represent p hp hc
  by_cases h : u≤v
  · refine ⟨u^2,u*v,u*v,by positivity,?_,?_,?_,?_,?_⟩
    · nlinarith
    · nlinarith
    · nlinarith
    · rw [show p-u^2-u*v=v^2 by omega]
      ring
    · nlinarith [Nat.mul_pos hu hv]
  · have h' : v≤u := by omega
    refine ⟨v^2,u*v,u*v,by positivity,?_,?_,?_,?_,?_⟩
    · nlinarith
    · nlinarith
    · nlinarith
    · rw [show p-v^2-u*v=u^2 by omega]
      ring
    · nlinarith [Nat.mul_pos hu hv]

/-- A checked partition contributes at least one at its smallest-part summand. -/
lemma summand (n x y k : ℕ) (hx : 0<x) (hxy : x≤y) (hs : x+2*y≤n)
    (hk : k≤n) (hc : x*y*(n-x-y)=k^3) :
    x ∈ Icc 1 (n/3) ∧ 1≤((Icc x ((n-x)/2)).filter
      (fun y => ∃ k≤n, x*y*(n-x-y)=k^3)).card := by
  constructor
  · exact mem_Icc.mpr ⟨hx,by omega⟩
  · apply card_pos.mpr
    exact ⟨y,mem_filter.mpr ⟨mem_Icc.mpr ⟨hxy,by omega⟩,k,hk,hc⟩⟩

/-- Distinct prime denominators cannot produce the same scaled first part. -/
lemma distinct_scaled (n p q x y : ℕ) (hn : 0<n) (hp : p.Prime) (hq : q.Prime)
    (hpn : p∣n) (hqn : q∣n) (hx : 0<x) (hxp : x<p)
    (he : x*(n/p)=y*(n/q)) : p=q := by
  have hpN : p*(n/p)=n := Nat.mul_div_cancel' hpn
  have hqN : q*(n/q)=n := Nat.mul_div_cancel' hqn
  have hcross : n*(x*q)=n*(y*p) := by
    calc
      n*(x*q) = (p*(n/p))*(x*q) := by rw [hpN]
      _ = (x*(n/p))*(p*q) := by ring
      _ = (y*(n/q))*(p*q) := by rw [he]
      _ = (q*(n/q))*(y*p) := by ring
      _ = n*(y*p) := by rw [hqN]
  have hxy : x*q=y*p := Nat.eq_of_mul_eq_mul_left hn hcross
  have hd : p∣x*q := by rw [hxy]; exact dvd_mul_left _ _
  rcases hp.dvd_mul.mp hd with hd | hd
  · have := Nat.le_of_dvd hx hd
    omega
  · exact (Nat.prime_dvd_prime_iff_eq hp hq).mp hd

/-- Every distinct prime divisor congruent to1 modulo3 supplies a distinct partition. -/
theorem prime_set_card_le (n : ℕ) (hn : 0<n) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p∣n ∧ p%3=1) : S.card ≤ a n := by
  classical
  choose x y k hx hxy hs hk hc hxp using fun p : {p // p∈S} =>
    prime_partition p.val (hS p.val p.property).1 (hS p.val p.property).2.2
  let M := fun p : {p // p∈S} => x p*(n/p.val)
  let T := S.attach.image M
  have cert (p : {p // p∈S}) :
      M p ∈ Icc 1 (n/3) ∧ 1≤((Icc (M p) ((n-M p)/2)).filter
        (fun z => ∃ k≤n, M p*z*(n-M p-z)=k^3)).card := by
    have hpr := (hS p.val p.property).1
    have hpn := (hS p.val p.property).2.1
    have he : p.val*(n/p.val)=n := Nat.mul_div_cancel' hpn
    have hpos : 0<n/p.val := Nat.div_pos (Nat.le_of_dvd hn hpn) hpr.pos
    apply summand n (M p) (y p*(n/p.val)) (k p*(n/p.val))
    · exact Nat.mul_pos (hx p) hpos
    · exact Nat.mul_le_mul_right _ (hxy p)
    · dsimp only [M]
      nlinarith [Nat.mul_le_mul_right (n/p.val) (hs p)]
    · nlinarith [Nat.mul_le_mul_right (n/p.val) (hk p)]
    · have hz : n-M p-y p*(n/p.val) = (p.val-x p-y p)*(n/p.val) := by
        dsimp only [M]
        calc
          n-x p*(n/p.val)-y p*(n/p.val) =
              p.val*(n/p.val)-x p*(n/p.val)-y p*(n/p.val) := by rw [he]
          _ = (p.val-x p-y p)*(n/p.val) := by simp only [Nat.sub_mul]
      rw [hz]
      dsimp only [M]
      rw [mul_pow,← hc p]
      ring
  have inj : Function.Injective M := by
    intro p q he
    apply Subtype.ext
    exact distinct_scaled n p.val q.val (x p) (x q) hn
      (hS p.val p.property).1 (hS q.val q.property).1
      (hS p.val p.property).2.1 (hS q.val q.property).2.1 (hx p) (hxp p) he
  have hcard : T.card=S.card := by
    rw [Finset.card_image_of_injective _ inj,card_attach]
  have hsub : T ⊆ Icc 1 (n/3) := by
    intro z hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    exact (cert p).1
  calc
    S.card = ∑ z ∈ T, (1:ℕ) := by simp [hcard]
    _ ≤ ∑ z ∈ T, ((Icc z ((n-z)/2)).filter
        (fun y => ∃ k≤n, z*y*(n-z-y)=k^3)).card := by
      apply sum_le_sum
      intro z hz
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
      exact (cert p).2
    _ ≤ a n := by
      unfold a
      exact sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)

/-- Arbitrary finite sets may be filtered to count their relevant prime divisors. -/
theorem filtered_prime_count_le (n : ℕ) (hn : 0<n) (S : Finset ℕ) :
    (S.filter (fun p => p.Prime ∧ p∣n ∧ p%3=1)).card ≤ a n := by
  apply prime_set_card_le n hn
  intro p hp
  exact (mem_filter.mp hp).2
/-- The actual count dominates the number of its split prime factors. -/
theorem split_prime_factors_le (n : ℕ) (hn : 0<n) :
    (n.primeFactors.filter (fun p => p%3=1)).card ≤ a n := by
  apply prime_set_card_le n hn
  intro p hp
  obtain ⟨hpn,hmod⟩ := mem_filter.mp hp
  exact ⟨Nat.prime_of_mem_primeFactors hpn,Nat.dvd_of_mem_primeFactors hpn,hmod⟩
end CubeMultiplicity

open Finset Filter
open scoped BigOperators Topology

namespace CubePartitionSieve

theorem totient_ratio (s : Finset ℕ) (hp : ∀ p ∈ s, Nat.Prime p) :
    ((∏ p ∈ s, p).totient : ℝ) / (∏ p ∈ s, (p : ℝ)) =
      ∏ p ∈ s, (1 - 1 / (p : ℝ)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hn ih =>
    have hprime := hp p (mem_insert_self p s)
    have hs : ∀ q ∈ s, Nat.Prime q := fun q hq => hp q (mem_insert_of_mem hq)
    have hcop : p.Coprime (∏ q ∈ s, q) := Nat.coprime_prod_right_iff.mpr fun q hq =>
      (Nat.coprime_primes hprime (hs q hq)).mpr (fun h => hn (h ▸ hq))
    rw [prod_insert hn, prod_insert hn, prod_insert hn, Nat.totient_mul hcop, Nat.cast_mul,
      Nat.totient_prime hprime, Nat.cast_sub hprime.one_le, Nat.cast_one, mul_div_mul_comm, ih hs]
    congr 1
    rw [sub_div, div_self (by exact_mod_cast hprime.ne_zero)]

theorem small_block (G : ℕ → Prop) [DecidablePred G] (prime : ∀ p, G p → Nat.Prime p)
    (diverges : ¬ Summable (fun n : ℕ => if G n then 1 / (n : ℝ) else 0))
    (seen : Finset ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset ℕ, (∀ p ∈ s, G p) ∧ Disjoint seen s ∧
      ((∏ p ∈ s, p).totient : ℝ) / (∏ p ∈ s, (p : ℝ)) < ε := by
  classical
  let weight := fun n : ℕ => if G n then 1 / (n : ℝ) else 0
  have hp : ∀ n, 0 ≤ weight n := by intro n; dsimp [weight]; split <;> positivity
  have large : ∃ u : Finset ℕ, -Real.log ε + ∑ p ∈ seen, weight p < ∑ p ∈ u, weight p := by
    by_contra! h
    exact diverges (summable_of_sum_le hp h)
  obtain ⟨u,hu⟩ := large
  let s := (u \ seen).filter G
  have hG : ∀ p ∈ s, G p := fun p h => (mem_filter.mp h).2
  have hd : Disjoint seen s := Finset.disjoint_left.mpr fun p hx hy =>
    (mem_sdiff.mp (mem_filter.mp hy).1).2 hx
  have hsplit : ∑ p ∈ u, weight p ≤ (∑ p ∈ s, 1 / (p : ℝ)) + ∑ p ∈ seen, weight p := by
    have hsub : u ⊆ (u \ seen) ∪ seen := by
      intro p h; by_cases h' : p ∈ seen <;> simp [h, h']
    calc
      ∑ p ∈ u, weight p ≤ ∑ p ∈ (u \ seen) ∪ seen, weight p := sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => hp p)
      _ = _ := by
        rw [sum_union (Finset.sdiff_disjoint : Disjoint (u \ seen) seen)]
        simp only [s, sum_filter,weight]
  refine ⟨s,hG,hd,?_⟩
  rw [totient_ratio s (fun p h => prime p (hG p h))]
  calc
    ∏ p ∈ s, (1 - 1 / (p : ℝ)) ≤ ∏ p ∈ s, Real.exp (-(1 / (p : ℝ))) := by
      apply Finset.prod_le_prod
      · intro p h
        have h1 : (1 : ℝ) ≤ p := by exact_mod_cast (prime p (hG p h)).one_le
        exact sub_nonneg.mpr ((div_le_one (by linarith : 0 < (p : ℝ))).mpr h1)
      · intro p _
        linarith [Real.add_one_le_exp (-(1 / (p : ℝ)))]
    _ = Real.exp (-(∑ p ∈ s, 1 / (p : ℝ))) := by rw [← Real.exp_sum, sum_neg_distrib]
    _ < ε := by rw [← Real.exp_log hε]; exact Real.exp_lt_exp.mpr (by linarith)
end CubePartitionSieve

open Filter Finset
open scoped Topology BigOperators

namespace CubePartitionSieve

theorem coprime_eventually (m : ℕ) (hm : 0 < m) {ε : ℝ}
    (hε : (m.totient : ℝ) / m < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ M : ℕ, (((Ico M (M + N)).filter (m.Coprime ·)).card : ℝ) / N < ε := by
  have slim := (tendsto_const_div_atTop_nhds_zero_nat (m.totient : ℝ)).const_add
    ((m.totient : ℝ) / m)
  have hev := slim.eventually_lt_const (by simpa using hε)
  filter_upwards [hev, eventually_ge_atTop 1] with N hN hn
  intro M
  have hp : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hc := Nat.Ico_filter_coprime_le M N hm.ne'
  calc
    _ ≤ ((m.totient : ℝ) * (↑(N / m : ℕ) + 1)) / N := by
      apply div_le_div_of_nonneg_right _ hp.le
      exact_mod_cast hc
    _ ≤ ((m.totient : ℝ) * ((N : ℝ) / m + 1)) / N := by
      gcongr; exact Nat.cast_div_le
    _ = (m.totient : ℝ) / m + m.totient / N := by field_simp
    _ < ε := hN

theorem plentiful (G : ℕ → Prop) [DecidablePred G] (prime : ∀ p, G p → Nat.Prime p)
    (diverges : ¬ Summable (fun n : ℕ => if G n then 1 / (n : ℝ) else 0))
    (k : ℕ) : ∀ {ε : ℝ}, 0 < ε → ∃ s : Finset ℕ, (∀ p ∈ s, G p) ∧
      ∀ᶠ N : ℕ in atTop, ∀ M : ℕ,
        (((Ico M (M + N)).filter (fun n => (s.filter (· ∣ n)).card < k)).card : ℝ) / N < ε := by
  classical
  induction k with
  | zero =>
    intro ε hε
    exact ⟨∅,by simp,Eventually.of_forall fun N M => by simpa using hε⟩
  | succ k ih =>
    intro ε hε
    obtain ⟨s,hs,huse⟩ := ih (half_pos hε)
    obtain ⟨t,ht,hd,hr⟩ := small_block G prime diverges s (ε := ε / 2) (half_pos hε)
    let m := ∏ p ∈ t, p
    have hm : 0 < m := Finset.prod_pos (fun p h => (prime p (ht p h)).pos)
    have hmR : (m.totient : ℝ) / m < ε / 2 := by simpa [m] using hr
    refine ⟨s ∪ t,fun p h => (mem_union.mp h).elim (hs p) (ht p),?_⟩
    filter_upwards [huse,coprime_eventually m hm hmR, eventually_ge_atTop 1] with N hu hv hN
    intro M
    specialize hu M
    specialize hv M
    let a := (Ico M (M + N)).filter (fun n => (s.filter (· ∣ n)).card < k)
    let b := (Ico M (M + N)).filter (m.Coprime ·)
    let c := (Ico M (M + N)).filter (fun n => ((s ∪ t).filter (· ∣ n)).card < k+1)
    have sub : c ⊆ a ∪ b := by
      intro n hn
      obtain ⟨hnN,hnk⟩ := mem_filter.mp hn
      by_cases low : (s.filter (· ∣ n)).card < k
      · exact mem_union_left _ (mem_filter.mpr ⟨hnN,low⟩)
      apply mem_union_right
      refine mem_filter.mpr ⟨hnN,Nat.coprime_prod_left_iff.mpr ?_⟩
      intro p hp
      apply (prime p (ht p hp)).coprime_iff_not_dvd.mpr
      intro hpn
      have he : (t.filter (· ∣ n)).Nonempty := ⟨p,mem_filter.mpr ⟨hp,hpn⟩⟩
      have hpos := card_pos.mpr he
      rw [filter_union, card_union_of_disjoint (hd.mono (filter_subset _ _) (filter_subset _ _))] at hnk
      omega
    have hc : (c.card : ℝ) ≤ a.card + b.card := by
      exact_mod_cast ((card_le_card sub).trans (card_union_le a b))
    have hN' : 0 ≤ (N : ℝ) := by positivity
    have sum := div_le_div_of_nonneg_right hc hN'
    rw [add_div] at sum
    change (c.card : ℝ)/N < ε
    change (a.card : ℝ)/N < ε/2 at hu
    change (b.card : ℝ)/N < ε/2 at hv
    linarith

end CubePartitionSieve

open Filter Finset
open scoped Topology
open OMA.S_oeis_a375580

namespace CubePartitionDensity

/-- Integers with fewer than k cube-product partitions have upper Banach density zero
in the positive integers. The interval length works for all starting points at once. -/
theorem uniformly_few (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ M : ℕ, 0 < M →
      (((Ico M (M+N)).filter (fun n => a n < k)).card : ℝ) / N < ε := by
  classical
  obtain ⟨s,hs,hu⟩ := CubePartitionSieve.plentiful
    (fun p => p.Prime ∧ p%3=1) (fun _ h => h.1) PrimesHarmonic.not_summable_mod_three_one k hε
  filter_upwards [hu] with N h
  intro M hM
  refine lt_of_le_of_lt ?_ (h M)
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Finset.card_le_card (show
    (Ico M (M+N)).filter (fun n => a n < k) ⊆
      (Ico M (M+N)).filter (fun n => (s.filter (· ∣ n)).card < k) from by
    intro n hn
    obtain ⟨hI,ha⟩ := mem_filter.mp hn
    refine mem_filter.mpr ⟨hI, lt_of_le_of_lt ?_ ha⟩
    apply CubeMultiplicity.prime_set_card_le n (lt_of_lt_of_le hM (mem_Ico.mp hI).1)
    intro p hmem
    obtain ⟨hps,hd⟩ := mem_filter.mp hmem
    exact ⟨(hs p hps).1,hd,(hs p hps).2⟩)

/-- For each fixed k the proportion failing the threshold converges to zero. -/
theorem exceptions_tendsto_zero (k : ℕ) :
    Tendsto (fun N : ℕ => (((Ico 1 (1+N)).filter (fun n => a n < k)).card : ℝ) / N)
      atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [uniformly_few k hε] with N hN
  simpa [Real.dist_eq, abs_of_nonneg (by positivity :
    0 ≤ (((Ico 1 (1+N)).filter (fun n => a n < k)).card : ℝ) / N)] using hN 1 Nat.one_pos

/-- Almost all positive integers have at least k partitions, for every fixed k. -/
theorem many_partitions (k : ℕ) :
    Tendsto (fun N : ℕ => (((Ico 1 (1+N)).filter (fun n => k ≤ a n)).card : ℝ) / N)
      atTop (𝓝 1) := by
  have hlim : Tendsto (fun N : ℕ => 1 - (((Ico 1 (1+N)).filter (fun n => a n < k)).card : ℝ) / N)
        atTop (𝓝 1) := by simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub (exceptions_tendsto_zero k)
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop 1] with N hn
  have h := Finset.card_filter_add_card_filter_not (s:=Ico 1 (1+N)) (fun n => a n < k)
  simp only [not_lt, Nat.card_Ico] at h
  have ht : ((Ico 1 (1+N)).filter (fun n => a n < k)).card +
      ((Ico 1 (1+N)).filter (fun n => k ≤ a n)).card = N := by omega
  have htR := congrArg (fun n : ℕ => (n : ℝ)) ht
  push_cast at htR
  have hN : (N:ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  field_simp
  linarith

end CubePartitionDensity
