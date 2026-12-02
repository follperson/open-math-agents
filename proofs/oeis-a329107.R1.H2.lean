import OMAReductions.R_oeis_a329107_R1

/-!
Positivity of the A329107 numerator for every positive index.
The coefficient recurrence bounds the full tail and certifies the first eight indices.
-/

namespace SunPos
noncomputable def co (k : ℕ) (b c : ℤ) : ℤ :=
  ((Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c) ^ k).coeff k

noncomputable def term (k : ℕ) : ℤ :=
  (840 * (k : ℤ) + 197) * (-1 : ℤ) ^ k * co k 8 1 * co k 5 (-5) ^ 2

noncomputable def num (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range n, term k * 2430 ^ (n - 1 - k)
end SunPos

open Polynomial
namespace SunPos

set_option maxHeartbeats 1000000 in
/-- A coefficient of a power of a monic quadratic is bounded by its coefficient sum. -/
theorem quadratic_coeff_bound (b c : ℤ) (k i : ℕ) :
    |((X ^ 2 + C b * X + C c : ℤ[X]) ^ k).coeff i| ≤ (1 + |b| + |c|) ^ k := by
  induction k generalizing i with
  | zero =>
      simp only [pow_zero, coeff_one]
      split_ifs <;> norm_num
  | succ k ih =>
      let P : ℤ[X] := (X ^ 2 + C b * X + C c) ^ k
      let B : ℤ := (1 + |b| + |c|) ^ k
      have hB : 0 ≤ B := pow_nonneg (by positivity) _
      have hP (j : ℕ) : |P.coeff j| ≤ B := ih j
      have hshift (j d : ℕ) : |(P * X ^ d).coeff j| ≤ B := by
        rw [coeff_mul_X_pow']
        split_ifs
        · exact hP _
        · simpa using hB
      have heq : P * (X ^ 2 + C b * X + C c) =
          P * X ^ 2 + (P * X) * C b + P * C c := by ring
      rw [pow_succ]
      change |(P * (X ^ 2 + C b * X + C c)).coeff i| ≤ _
      rw [heq, coeff_add, coeff_add, coeff_mul_C, coeff_mul_C]
      have triangle (x y z : ℤ) : |x+y+z| ≤ |x|+|y|+|z| :=
        (abs_add_le (x+y) z).trans (add_le_add (abs_add_le x y) (le_refl |z|))
      calc
        |(P * X ^ 2).coeff i + (P * X).coeff i * b + P.coeff i * c| ≤
            |(P * X ^ 2).coeff i| + |(P * X).coeff i * b| + |P.coeff i * c| :=
          triangle ((P * X ^ 2).coeff i) ((P * X).coeff i * b) (P.coeff i * c)
        _ ≤ B + B * |b| + B * |c| := by
          rw [abs_mul, abs_mul]
          exact add_le_add
            (add_le_add (hshift i 2)
              (mul_le_mul_of_nonneg_right (by simpa using hshift i 1) (abs_nonneg b)))
            (mul_le_mul_of_nonneg_right (hP i) (abs_nonneg c))
        _ = B * (1 + |b| + |c|) := by ring
        _ = (1 + |b| + |c|) ^ (k + 1) := by rw [pow_succ]

end SunPos

/-! Small exact numerator inequalities, evaluated through a proved quadratic
coefficient recurrence rather than noncomputable polynomial equality. -/
namespace SunPos
open Polynomial

def coeffRec (b c : ℤ) : ℕ → ℕ → ℤ
  | 0, i => if i=0 then 1 else 0
  | k+1, 0 => c*coeffRec b c k 0
  | k+1, 1 => b*coeffRec b c k 0+c*coeffRec b c k 1
  | k+1, i+2 => coeffRec b c k i+b*coeffRec b c k (i+1)+c*coeffRec b c k (i+2)

theorem coeffRec_spec (b c : ℤ) (k i : ℕ) :
    ((X^2+C b*X+C c : ℤ[X])^k).coeff i=coeffRec b c k i := by
  induction k generalizing i with
  | zero => simp [coeffRec,coeff_one]
  | succ k ih =>
    rw [pow_succ,mul_add,mul_add,← mul_assoc]
    rcases i with _ | _ | i
    · simp only [coeff_add,coeff_mul_X_pow',coeff_mul_X_zero,coeff_mul_C,
        show ¬2≤0 by omega, if_false,zero_add,coeffRec,ih]
      ring
    · simp only [coeff_add,coeff_mul_X_pow',coeff_mul_X,coeff_mul_C,
        show ¬2≤1 by omega, if_false,zero_add,coeffRec,ih]
      ring
    · simp only [coeff_add,coeff_mul_X_pow,coeff_mul_X,coeff_mul_C,coeffRec,ih]
      ring

theorem co_eq_coeffRec (k : ℕ) (b c : ℤ) : co k b c=coeffRec b c k k :=
  coeffRec_spec b c k k

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem num_pos_small (n : ℕ) (hn : 1 ≤ n) (hn7 : n ≤ 7) : 0 < num n := by
  interval_cases n <;>
    norm_num [num,Finset.sum_range_succ,term,co_eq_coeffRec,coeffRec]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem num_eight_lower : (8+1 : ℤ)*1210^8 ≤ num 8 := by
  norm_num [num,Finset.sum_range_succ,term,co_eq_coeffRec,coeffRec]

end SunPos

/-! Integer bounds for the positive partial numerators in A329107. -/
namespace SunPos

theorem term_bound (hb : ∀ k, |co k 8 1| ≤ (10 : ℤ) ^ k)
    (hc : ∀ k, |co k 5 (-5)| ≤ (11 : ℤ) ^ k) (k : ℕ) :
    |term k| ≤ (840 * (k : ℤ) + 197) * 1210 ^ k := by
  have hn : 0 ≤ 840 * (k : ℤ) + 197 := by positivity
  have hprod : (10 : ℤ) ^ k * (11 ^ k) ^ 2 = 1210 ^ k := by
    rw [pow_right_comm (11 : ℤ) k 2, ← mul_pow]
    norm_num
  rw [term, abs_mul, abs_mul, abs_mul, abs_pow, abs_pow, abs_of_nonneg hn]
  simp only [abs_neg, abs_one, one_pow, mul_one]
  calc
    _ ≤ (840 * (k : ℤ) + 197) * 10 ^ k * (11 ^ k) ^ 2 := by
      gcongr
      · exact hb k
      · exact hc k
    _ = _ := by rw [mul_assoc, hprod]

theorem num_succ (n : ℕ) : num (n + 1) = 2430 * num n + term n := by
  simp only [num, Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
  rw [Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  have hkn := Finset.mem_range.mp hk
  rw [show n - k = n - 1 - k + 1 by omega, pow_succ]
  ring

theorem numerator_pos (hb : ∀ k, |term k| ≤ (840 * (k : ℤ) + 197) * 1210 ^ k)
    (hsmall : ∀ n : ℕ, 1 ≤ n → n < 8 → 0 < num n)
    (h8 : (9 : ℤ) * 1210 ^ 8 ≤ num 8) (n : ℕ) (hn : 1 ≤ n) : 0 < num n := by
  by_cases h : n < 8
  · exact hsmall n hn h
  have hn8 : 8 ≤ n := by omega
  have lower : ((n : ℤ) + 1) * 1210 ^ n ≤ num n := by
    induction n, hn8 using Nat.le_induction with
    | base => exact h8
    | succ n hn8 ih =>
      have ht := neg_le_of_abs_le (hb n)
      have hn' : (8 : ℤ) ≤ n := by exact_mod_cast hn8
      have grow : (((n : ℤ) + 1 + 1) * 1210 + (840 * n + 197)) ≤ 2430 * (n + 1 : ℤ) := by
        linarith
      have hg := mul_le_mul_of_nonneg_right grow (show (0 : ℤ) ≤ 1210 ^ n by positivity)
      rw [num_succ, Nat.cast_succ, pow_succ]
      linarith only [hg, ht, ih (by omega) (by omega)]
  exact lt_of_lt_of_le (by positivity) lower
end SunPos

/-! Positivity for the generalized central trinomial sum in OEIS A329107. -/

theorem OMA.solution : OMA.R_oeis_a329107_R1.H2 := by
  intro n hn
  have hb (k : ℕ) : |SunPos.co k 8 1| ≤ (10 : ℤ) ^ k := by
    simpa [SunPos.co] using SunPos.quadratic_coeff_bound (8 : ℤ) 1 k k
  have hc (k : ℕ) : |SunPos.co k 5 (-5)| ≤ (11 : ℤ) ^ k := by
    simpa [SunPos.co] using SunPos.quadratic_coeff_bound (5 : ℤ) (-5) k k
  have h := SunPos.numerator_pos (SunPos.term_bound hb hc)
    (fun j hj hj' => SunPos.num_pos_small j hj (by omega)) SunPos.num_eight_lower n hn
  apply lt_of_lt_of_eq h
  unfold SunPos.num
  apply Finset.sum_congr rfl
  intro k _
  unfold SunPos.term SunPos.co OMA.S_oeis_a329107.T
  push_cast
  ring
