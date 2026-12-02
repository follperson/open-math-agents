import OMAReductions.R_Erdos50_erdos_50_R1_H2_R1
import Mathlib.NumberTheory.SumPrimeReciprocals

/-! Formalization by @follperson and OpenAI Codex. The reduction by @DataCraftsmanAU
asks about interior gaps in the closure of the totient ratios. The density property, known to Euler and recalled in the introduction
of On the proportion of numbers coprime to a given integer, shows that the premise of this child never occurs. -/

/- Finite products of prime totient factors approximate every number in (0,1).
The proof uses Euler's divergence of prime reciprocals and a first-crossing argument. -/
namespace TotientDense
open scoped BigOperators

private lemma product_sum_bound {ι : Type*} (S : Finset ι) (u : ι → ℝ)
    (hu : ∀ i ∈ S, 0 ≤ u i ∧ u i ≤ 1) :
    (∏ i ∈ S, (1 - u i)) * (1 + ∑ i ∈ S, u i) ≤ 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have hs : ∀ i ∈ S, 0 ≤ u i ∧ u i ≤ 1 := fun i hi => hu i (by simp [hi])
    have ha' := hu a (by simp)
    have hp : 0 ≤ ∏ i ∈ S, (1 - u i) := Finset.prod_nonneg fun i hi => by linarith [(hs i hi).2]
    have hsum : 0 ≤ ∑ i ∈ S, u i := Finset.sum_nonneg fun i hi => (hs i hi).1
    have hcross : 0 ≤ (∏ i ∈ S, (1 - u i)) * (u a * (∑ i ∈ S, u i) + u a ^ 2) :=
      mul_nonneg hp (add_nonneg (mul_nonneg ha'.1 hsum) (sq_nonneg _))
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    nlinarith [ih hs]

private lemma reciprocal_bounds (p : Nat.Primes) : 0 < (1 : ℝ) / (p : ℕ) ∧
    (1 : ℝ) / (p : ℕ) < 1 := by
  have hp : (1 : ℝ) < (p : ℕ) := by exact_mod_cast p.prop.one_lt
  constructor
  · positivity
  · exact (div_lt_one (by linarith : (0 : ℝ) < (p : ℕ))).2 hp

private lemma exists_small_product (K : ℕ) {x : ℝ} (hx : 0 < x) :
    ∃ S : Finset Nat.Primes, (∀ p ∈ S, K ≤ (p : ℕ)) ∧
      (∏ p ∈ S, (1 - (1 : ℝ) / (p : ℕ))) < x := by
  classical
  by_contra h
  push Not at h
  let B : Finset Nat.Primes := (Finset.range K).subtype Nat.Prime
  apply Nat.Primes.not_summable_one_div
  apply summable_of_sum_le (c := 1 / x + ∑ p ∈ B, (1 : ℝ) / (p : ℕ))
    (fun p => (reciprocal_bounds p).1.le)
  intro S
  have hlarge : ∀ p ∈ S \ B, K ≤ (p : ℕ) := by
    intro p hp
    have hnot := (Finset.mem_sdiff.mp hp).2
    by_contra hlt
    apply hnot
    exact Finset.mem_subtype.mpr (Finset.mem_range.mpr (by omega))
  have hprod := h (S \ B) hlarge
  have hbound := product_sum_bound (S \ B) (fun p : Nat.Primes => (1 : ℝ) / (p : ℕ))
    (fun p _ => ⟨(reciprocal_bounds p).1.le, (reciprocal_bounds p).2.le⟩)
  have hsum : 0 ≤ ∑ p ∈ S \ B, (1 : ℝ) / (p : ℕ) :=
    Finset.sum_nonneg fun p _ => (reciprocal_bounds p).1.le
  have hs : (∑ p ∈ S \ B, (1 : ℝ) / (p : ℕ)) ≤ 1 / x := by
    apply (le_div_iff₀ hx).2
    nlinarith [mul_le_mul_of_nonneg_right hprod (by linarith : 0 ≤ 1 + ∑ p ∈ S \ B, (1 : ℝ) / (p : ℕ))]
  have hi : (∑ p ∈ S ∩ B, (1 : ℝ) / (p : ℕ)) ≤ ∑ p ∈ B, (1 : ℝ) / (p : ℕ) :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun p _ _ => (reciprocal_bounds p).1.le)
  have he := Finset.sum_sdiff (f := fun p : Nat.Primes => (1 : ℝ) / (p : ℕ))
    (Finset.inter_subset_left : S ∩ B ⊆ S)
  rw [Finset.sdiff_inter_self_left] at he
  linarith

private lemma first_crossing {ι : Type*} (S : Finset ι) (u : ι → ℝ) {x ε : ℝ}
    (_hx : 0 < x) (hx1 : x < 1) (_hε : 0 < ε)
    (hu : ∀ i ∈ S, 0 ≤ u i ∧ u i ≤ 1 ∧ u i < ε)
    (hprod : (∏ i ∈ S, (1 - u i)) < x) :
    ∃ T : Finset ι, |(∏ i ∈ T, (1 - u i)) - x| < ε := by
  classical
  induction S using Finset.induction_on with
  | empty => simp at hprod; linarith
  | @insert a S ha ih =>
    have hs : ∀ i ∈ S, 0 ≤ u i ∧ u i ≤ 1 ∧ u i < ε := fun i hi => hu i (by simp [hi])
    by_cases hS : (∏ i ∈ S, (1 - u i)) < x
    · exact ih hs hS
    · have ha' := hu a (by simp)
      have hp0 : 0 ≤ ∏ i ∈ S, (1 - u i) :=
        Finset.prod_nonneg fun i hi => sub_nonneg.mpr (hs i hi).2.1
      have hp1 : (∏ i ∈ S, (1 - u i)) ≤ 1 :=
        Finset.prod_le_one (fun i hi => sub_nonneg.mpr (hs i hi).2.1)
          (fun i hi => by linarith [(hs i hi).1])
      refine ⟨insert a S, ?_⟩
      rw [Finset.prod_insert ha] at hprod ⊢
      rw [abs_of_neg (sub_neg.mpr hprod)]
      have hstep := mul_le_mul_of_nonneg_right hp1 ha'.1
      push Not at hS
      nlinarith

/-- Uniform approximation by finite products of the prime totient factors. -/
theorem exists_prime_product {x ε : ℝ} (hx : 0 < x) (hx1 : x < 1) (hε : 0 < ε) :
    ∃ S : Finset Nat.Primes, |(∏ p ∈ S, (1 - (1 : ℝ) / (p : ℕ))) - x| < ε := by
  obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
  obtain ⟨S, hlarge, hprod⟩ := exists_small_product (K + 1) hx
  apply first_crossing S (fun p : Nat.Primes => (1 : ℝ) / (p : ℕ)) hx hx1 hε
  · intro p hp
    refine ⟨(reciprocal_bounds p).1.le, (reciprocal_bounds p).2.le, ?_⟩
    apply lt_of_le_of_lt _ hK
    apply one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (K : ℝ) + 1)
    exact_mod_cast hlarge p hp
  · exact hprod

end TotientDense

open Set
namespace TotientDense

/-- A product of distinct prime Euler factors is realized at their squarefree product. -/
theorem realize_prime_product (S : Finset Nat.Primes) :
    (∏ p ∈ S, (1 - (1 : ℝ) / (p : ℕ))) =
      (Nat.totient (∏ p ∈ S, (p : ℕ)) : ℝ) / (∏ p ∈ S, (p : ℕ)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    have hcop : (p : ℕ).Coprime (∏ q ∈ S, (q : ℕ)) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      exact (Nat.coprime_primes p.property q.property).mpr fun h => hp (Subtype.ext h ▸ hq)
    have hnon : (p : ℝ) ≠ 0 := by exact_mod_cast p.property.ne_zero
    have hpos : 1 ≤ (p : ℕ) := p.property.one_lt.le
    simp only [Finset.prod_insert hp, Nat.totient_mul hcop, Nat.totient_prime p.property, Nat.cast_mul,
      Nat.cast_sub hpos, Nat.cast_one, ih]
    rw [mul_div_mul_comm]
    congr 1
    field_simp

/-- The totient ratios are dense throughout the closed unit interval, including both endpoints. -/
theorem closure_totient_ratios :
    closure {r : ℝ | ∃ n : ℕ, r = (Nat.totient n : ℝ) / n} = Icc (0 : ℝ) 1 := by
  apply Set.Subset.antisymm
  · refine closure_minimal ?_ isClosed_Icc
    rintro r ⟨n, rfl⟩
    refine ⟨by positivity, ?_⟩
    by_cases hn : n = 0
    · simp [hn]
    · have hp : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
      rw [div_le_iff₀ hp, one_mul]
      exact_mod_cast n.totient_le
  · rw [← closure_Ioo (zero_ne_one : (0 : ℝ) ≠ 1)]
    apply closure_minimal _ isClosed_closure
    intro x hx
    apply Real.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨S, hS⟩ := exists_prime_product hx.1 hx.2 hε
    exact ⟨_, ⟨∏ p ∈ S, (p : ℕ), realize_prime_product S⟩, hS⟩

end TotientDense

theorem OMA.solution : OMA.R_Erdos50_erdos_50_R1_H2_R1.H2 := by
  intro f hf x hx hgap
  exact (hgap (TotientDense.closure_totient_ratios.symm ▸ Set.Ioo_subset_Icc_self hx)).elim
