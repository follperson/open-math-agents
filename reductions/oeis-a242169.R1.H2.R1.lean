import OMAReductions.R_oeis_a242169_R1

/-!
# Testing the small prime factors of a Franel number

Zhi-Wei Sun proposed the primitive-divisor conjecture. @azmiozgen formalized
it; @julianibarz reduced it to three steps and supplied the telescoping
certificate for Franel's recurrence in PR #131209. The reflection argument
is due to Frazer Jarvis and Helena Verrill. The digit congruence specializes
Lucas's theorem. Additional proofs and this reduction are by @follperson
with OpenAI Codex.

The small-prime test H1 is proved here. The open estimate H2 bounds the
product of the full prime powers from its local tests. The final equivalence
proves that this estimate holds exactly when the parent large-prime claim
holds. The proof also shows every primitive prime at index n > 1 exceeds 2n.
-/
namespace OMA.R_oeis_a242169_R1_H2_R1

namespace FranelLocal
open OMA.S_oeis_a242169

theorem recurrence (j : ℕ) : (j+2)^2 * franel (j+2) =
    (7*j^2+21*j+16)*franel (j+1) + 8*(j+1)^2*franel j := by
  let Pc (n k : ℚ) : ℚ :=
    k ^ 3 * (72 + 272 * n + 402 * n ^ 2 + 290 * n ^ 3 + 102 * n ^ 4 + 14 * n ^ 5) -
    k ^ 4 * (78 + 249 * n + 291 * n ^ 2 + 147 * n ^ 3 + 27 * n ^ 4) +
    k ^ 5 * (30 + 78 * n + 66 * n ^ 2 + 18 * n ^ 3) -
    k ^ 6 * (4 + 8 * n + 4 * n ^ 2)

  let H (n k : ℕ) : ℚ := Pc n k * ((n + 2).choose k : ℚ) ^ 3 / (((n : ℚ) + 1) * ((n : ℚ) + 2)) ^ 3

  have c1 (n k : ℕ) (hk : k ≤ n + 2) :
      ((n + 1).choose k : ℚ) = ((n + 2).choose k : ℚ) * ((n : ℚ) + 2 - k) / ((n : ℚ) + 2) := by
    have h := Nat.choose_mul_succ_eq (n + 1) k
    have h' : ((n + 1).choose k : ℚ) * ((n : ℚ) + 2) = ((n + 2).choose k : ℚ) * ((n : ℚ) + 2 - k) := by
      have : ((n + 1 + 1 - k : ℕ) : ℚ) = (n : ℚ) + 2 - k := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [← this]; exact_mod_cast h
    have : ((n : ℚ) + 2) ≠ 0 := by positivity
    field_simp; linarith

  have c0 (n k : ℕ) (hk : k ≤ n + 2) :
      (n.choose k : ℚ) = ((n + 2).choose k : ℚ) * ((n : ℚ) + 2 - k) * ((n : ℚ) + 1 - k) /
        (((n : ℚ) + 1) * ((n : ℚ) + 2)) := by
    rcases Nat.lt_or_ge (n + 1) k with h | h
    · have hk2 : k = n + 2 := by omega
      subst hk2
      rw [Nat.choose_eq_zero_of_lt (by omega)]
      push_cast; ring
    · have h1 := Nat.choose_mul_succ_eq n k
      have h' : (n.choose k : ℚ) * ((n : ℚ) + 1) = ((n + 1).choose k : ℚ) * ((n : ℚ) + 1 - k) := by
        have : ((n + 1 - k : ℕ) : ℚ) = (n : ℚ) + 1 - k := by
          rw [Nat.cast_sub h]; push_cast; ring
        rw [← this]; exact_mod_cast h1
      rw [c1 n k hk] at h'
      have : ((n : ℚ) + 1) ≠ 0 := by positivity
      have : ((n : ℚ) + 2) ≠ 0 := by positivity
      field_simp at h' ⊢; linear_combination h'

  have cs (n k : ℕ) (hk : k ≤ n + 2) :
      ((n + 2).choose (k + 1) : ℚ) = ((n + 2).choose k : ℚ) * ((n : ℚ) + 2 - k) / ((k : ℚ) + 1) := by
    have h := Nat.choose_succ_right_eq (n + 2) k
    have h' : ((n + 2).choose (k + 1) : ℚ) * ((k : ℚ) + 1) = ((n + 2).choose k : ℚ) * ((n : ℚ) + 2 - k) := by
      have : ((n + 2 - k : ℕ) : ℚ) = (n : ℚ) + 2 - k := by
        rw [Nat.cast_sub hk]; push_cast; ring
      rw [← this]; exact_mod_cast h
    have : ((k : ℚ) + 1) ≠ 0 := by positivity
    field_simp; linarith

  have term (n k : ℕ) (hk : k ≤ n + 2) :
      8 * ((n : ℚ) + 1) ^ 2 * (n.choose k : ℚ) ^ 3 + (7 * (n : ℚ) ^ 2 + 21 * n + 16) * ((n + 1).choose k : ℚ) ^ 3
        - ((n : ℚ) + 2) ^ 2 * ((n + 2).choose k : ℚ) ^ 3 = H n (k + 1) - H n k := by
    unfold H
    rw [cs n k hk, c0 n k hk, c1 n k hk]
    have : ((n : ℚ) + 1) ≠ 0 := by positivity
    have : ((n : ℚ) + 2) ≠ 0 := by positivity
    have : ((k : ℚ) + 1) ≠ 0 := by positivity
    unfold Pc
    push_cast
    field_simp
    ring

  have ext_sum (n e : ℕ) : (franel n : ℚ) = ∑ k ∈ Finset.range (n + 1 + e), ((n.choose k : ℚ)) ^ 3 := by
    induction e with
    | zero => unfold franel; push_cast; rfl
    | succ e ih =>
      rw [← add_assoc, Finset.sum_range_succ, ← ih, Nat.choose_eq_zero_of_lt (by omega)]
      simp

  have frec (n : ℕ) : ((n : ℚ) + 2) ^ 2 * franel (n + 2) =
      (7 * (n : ℚ) ^ 2 + 21 * n + 16) * franel (n + 1) + 8 * ((n : ℚ) + 1) ^ 2 * franel n := by
    have htel := Finset.sum_range_sub (H n) (n + 3)
    have hsum : ∑ k ∈ Finset.range (n + 3), (8 * ((n : ℚ) + 1) ^ 2 * (n.choose k : ℚ) ^ 3
        + (7 * (n : ℚ) ^ 2 + 21 * n + 16) * ((n + 1).choose k : ℚ) ^ 3
        - ((n : ℚ) + 2) ^ 2 * ((n + 2).choose k : ℚ) ^ 3) = H n (n + 3) - H n 0 := by
      rw [← htel]
      exact Finset.sum_congr rfl (fun k hk => term n k (by simp at hk; omega))
    have h0 : H n 0 = 0 := by simp [H, Pc]
    have h3 : H n (n + 3) = 0 := by simp [H]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, h0, h3] at hsum
    rw [ext_sum n 2, ext_sum (n + 1) 1, ext_sum (n + 2) 0]
    rw [show n + 1 + 2 = n + 3 by omega, show n + 1 + 1 + 1 = n + 3 by omega,
      show n + 2 + 1 + 0 = n + 3 by omega]
    linarith

  exact_mod_cast frec j

end FranelLocal

namespace FranelLocal
open Finset OMA.S_oeis_a242169

lemma sum_blocks {R : Type*} [AddCommMonoid R] (f : ℕ → R) (p m : ℕ) :
    ∑ k ∈ range (p*m), f k = ∑ i ∈ range m, ∑ j ∈ range p, f (p*i+j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]

lemma franel_extend (n N : ℕ) (h : n+1 ≤ N) :
    franel n = ∑ k ∈ range N, n.choose k ^ 3 := by
  unfold franel
  apply sum_subset (range_mono h)
  intro k hk hn
  simp only [mem_range, not_lt] at hn
  simp [Nat.choose_eq_zero_of_lt (by omega : n < k)]

theorem franel_lucas {p : ℕ} (hp : p.Prime) (a b : ℕ) (hb : b < p) :
    Nat.ModEq p (franel (p*a+b)) (franel a * franel b) := by
  let : Fact p.Prime := ⟨hp⟩
  apply (ZMod.natCast_eq_natCast_iff _ _ p).mp
  rw [franel_extend (p*a+b) (p*(a+1)) (by nlinarith [hp.pos])]
  push_cast
  rw [sum_blocks]
  have term (i j : ℕ) (hj : j < p) :
      ((p*a+b).choose (p*i+j) : ZMod p) = (b.choose j : ZMod p) * (a.choose i : ZMod p) := by
    have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat
      (n := p*a+b) (k := p*i+j) (p := p)
    have h' := (ZMod.natCast_eq_natCast_iff _ _ p).mpr h
    simpa [Nat.add_mod, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hj,
      Nat.mul_add_div hp.pos, Nat.div_eq_of_lt hb, Nat.div_eq_of_lt hj, hp.ne_zero] using h'
  calc
    ∑ i ∈ range (a+1), ∑ j ∈ range p,
        (((p*a+b).choose (p*i+j) : ZMod p) ^ 3) =
        ∑ i ∈ range (a+1), ∑ j ∈ range p,
          (a.choose i : ZMod p)^3 * (b.choose j : ZMod p)^3 := by
      apply sum_congr rfl
      intro i hi
      apply sum_congr rfl
      intro j hj
      rw [term i j (mem_range.mp hj), mul_pow, mul_comm]
    _ = (franel a : ZMod p) * (franel b : ZMod p) := by
      rw [franel_extend b p (by omega)]
      simp only [franel, Nat.cast_sum, Nat.cast_pow]
      rw [sum_mul]
      apply sum_congr rfl
      intro i hi
      rw [mul_sum]

theorem smaller_divisor {p n : ℕ} (hp : p.Prime) (hn : p ≤ n)
    (hd : p ∣ franel n) : ∃ m < n, p ∣ franel m := by
  have h := franel_lucas hp (n/p) (n%p) (Nat.mod_lt _ hp.pos)
  rw [Nat.div_add_mod] at h
  have hd' : p ∣ franel (n/p) * franel (n%p) :=
    (h.dvd_iff (dvd_refl p)).mp hd
  rcases hp.dvd_mul.mp hd' with h | h
  · exact ⟨n/p, Nat.div_lt_self (lt_of_lt_of_le hp.pos hn) hp.one_lt, h⟩
  · exact ⟨n%p, lt_of_lt_of_le (Nat.mod_lt _ hp.pos) hn, h⟩
end FranelLocal

namespace FranelLocal
open OMA.S_oeis_a242169

theorem reflection_from_recurrence
    (rec : ∀ j : ℕ, (j+2)^2 * franel (j+2) =
      (7*j^2 + 21*j + 16) * franel (j+1) + 8*(j+1)^2 * franel j)
    (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : n < p) :
    (franel (p-1) : ZMod p) * franel n =
      (-8 : ZMod p)^n * franel (p-1-n) := by
  let F := fun i : ℕ => (franel i : ZMod p)
  have R (j : ℕ) : ((j : ZMod p)+2)^2 * F (j+2) =
      (7*(j:ZMod p)^2 + 21*j + 16)*F (j+1) + 8*((j:ZMod p)+1)^2*F j := by
    dsimp [F]
    have hz := congrArg (fun t : ℕ => (t : ZMod p)) (rec j)
    push_cast at hz
    exact hz
  have hp0 : (p : ZMod p) = 0 := ZMod.natCast_self p
  have hp := (Fact.out : Nat.Prime p).two_le
  change F (p-1) * F n = (-8 : ZMod p)^n * F (p-1-n)
  induction n using Nat.twoStepInduction with
  | zero => simp [F, franel]
  | one =>
    have h := R (p-2)
    have hc : ((p-2 : ℕ) : ZMod p) = -2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ p),hp0]; norm_num
    rw [hc, show p-2+2=p by omega, show p-2+1=p-1 by omega] at h
    have F1 : F 1 = 2 := by norm_num [F, franel, Finset.sum_range_succ]
    rw [F1, pow_one, show p-1-1 = p-2 by omega]
    linear_combination -h
  | more j h₀ h₁ =>
    have eq₀ := h₀ (by omega)
    have eq₁ := h₁ (by omega)
    let x : ZMod p := j
    let a : ZMod p := 7*x^2 + 21*x + 16
    have direct : (x+2)^2*F (j+2) = a*F (j+1) + 8*(x+1)^2*F j := R j
    have hc : ((p - (j+3) : ℕ) : ZMod p) = -(x+3) := by
      rw [Nat.cast_sub (by omega : j+3 ≤ p),Nat.cast_add,hp0]
      simp [x]
    have reverse := R (p - (j+3))
    rw [hc, show p-(j+3)+2=p-1-j by omega,
      show p-(j+3)+1=p-1-(j+1) by omega,
      show p-(j+3)=p-1-(j+2) by omega] at reverse
    have back : (x+1)^2 * F (p-1-j) = a*F (p-1-(j+1)) +
        8*(x+2)^2*F (p-1-(j+2)) := by
      dsimp [a]
      linear_combination reverse
    have hx : (x+2) ≠ 0 := by
      have hnat : ((j+2 : ℕ) : ZMod p) ≠ 0 := by
        intro hz
        have := Nat.le_of_dvd (by omega : 0 < j+2) ((ZMod.natCast_eq_zero_iff _ p).mp hz)
        omega
      simpa [x] using hnat
    apply mul_left_cancel₀ (pow_ne_zero 2 hx)
    rw [pow_succ] at eq₁
    rw [pow_succ, pow_succ]
    linear_combination F (p-1) * direct + a * eq₁ +
      8*(x+1)^2 * eq₀ + 8*(-8 : ZMod p)^j * back

end FranelLocal

namespace FranelLocal
open OMA.S_oeis_a242169

theorem prime_support {n p : ℕ} (hn : 1 < n) (hp : p.Prime)
    (hd : p ∣ franel n) (hpn : p ≤ 2*n) :
    (p ≤ n ∧ (p ∣ franel (n%p) ∨ p ∣ franel (n/p))) ∨
      (n < p ∧ p ∣ franel (p-1-n)) := by
  rcases le_or_gt p n with h | h
  · left
    refine ⟨h, ?_⟩
    have hl := franel_lucas hp (n/p) (n%p) (Nat.mod_lt _ hp.pos)
    rw [Nat.div_add_mod] at hl
    have hm := (hl.dvd_iff (dvd_refl p)).mp hd
    exact (hp.dvd_mul.mp hm).symm
  · right
    refine ⟨h, ?_⟩
    let : Fact p.Prime := ⟨hp⟩
    have he := reflection_from_recurrence recurrence p n h
    have hz : (franel n : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    have h8 : (8 : ZMod p) ≠ 0 := by
      intro hzero
      have hd8 : p ∣ 8 := (ZMod.natCast_eq_zero_iff 8 p).mp hzero
      have hd2 : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2^3 by norm_num; exact hd8)
      have := Nat.le_of_dvd (by decide : 0 < 2) hd2
      omega
    rw [hz, mul_zero] at he
    have hf := (mul_eq_zero.mp he.symm).resolve_left (pow_ne_zero n (neg_ne_zero.mpr h8))
    exact (ZMod.natCast_eq_zero_iff _ _).mp hf

theorem primitive_prime_gt_twice {n p : ℕ} (hn : 1 < n) (hp : p.Prime)
    (hd : p ∣ franel n) (hprimitive : ∀ k < n, ¬ p ∣ franel k) : 2*n < p := by
  by_contra h
  rcases prime_support hn hp hd (by omega) with ⟨hpn, _⟩ | ⟨hpn, hreflection⟩
  · obtain ⟨m, hm, hdiv⟩ := smaller_divisor hp hpn hd
    exact hprimitive m hm hdiv
  · exact hprimitive (p-1-n) (by omega) hreflection

end FranelLocal

namespace FranelSize
open Finset OMA.S_oeis_a242169

/-- Finite power mean, applied to a binomial row. -/
theorem lower_bound (n : ℕ) : 8^n ≤ (n+1)^2 * franel n := by
  have h := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg
    (s := Finset.range (n+1)) (f := fun k => (n.choose k : ℝ))
    (p := 3) (by norm_num) (fun _ _ => by positivity)
  norm_num only [show (3:ℝ)-1=2 by norm_num, Real.rpow_ofNat, Finset.card_range] at h
  have hs : (∑ k ∈ range (n+1), (n.choose k : ℝ)) = (2:ℝ)^n := by
    exact_mod_cast Nat.sum_range_choose n
  rw [hs, ← pow_mul] at h
  have he : (2:ℝ)^(n*3) = (8:ℝ)^n := by rw [Nat.mul_comm, pow_mul]; norm_num
  rw [he] at h
  unfold franel
  exact_mod_cast h

/-- A squared Wallis bound, with an entirely algebraic two-step induction. -/
theorem central_even (m : ℕ) : (2*m+1) * m.centralBinom^2 ≤ 16^m := by
  induction m with
  | zero => norm_num [Nat.centralBinom]
  | succ m ih =>
    have hr := Nat.succ_mul_centralBinom_succ m
    have hp :
        (m+1)^2 * ((2*(m+1)+1)*(m+1).centralBinom^2) ≤ (m+1)^2*16^(m+1) := by
      calc
        _ = (2*m+3)*((m+1)*(m+1).centralBinom)^2 := by ring
        _ = (2*m+3)*(2*(2*m+1)*m.centralBinom)^2 := by rw [hr]
        _ = (4*(2*m+3)*(2*m+1))*((2*m+1)*m.centralBinom^2) := by ring
        _ ≤ (4*(2*m+3)*(2*m+1))*16^m := Nat.mul_le_mul_left _ ih
        _ ≤ ((m+1)^2*16)*16^m :=
          Nat.mul_le_mul_right _ (by nlinarith : 4*(2*m+3)*(2*m+1) ≤ (m+1)^2*16)
        _ = _ := by rw [pow_succ]; ring
    exact Nat.le_of_mul_le_mul_left hp (by positivity)

/-- Every binomial row has squared maximum at most `4^n/(n+1)`. -/
theorem central_bound (n : ℕ) : (n+1) * (n.choose (n/2))^2 ≤ 4^n := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · simpa [Nat.centralBinom, pow_mul] using central_even m
  · have hr : (m+1)*((2*m+1).choose m) = (2*m+1)*m.centralBinom := by
      have hh := Nat.choose_mul_succ_eq (2*m) m
      rw [show 2*m+1-m=m+1 by omega] at hh
      simpa only [Nat.centralBinom, mul_comm] using hh.symm
    have hp :
        (m+1)^2*((2*m+2)*((2*m+1).choose m)^2) ≤ (m+1)^2*4^(2*m+1) := by
      calc
        _ = (2*m+2)*((m+1)*((2*m+1).choose m))^2 := by ring
        _ = (2*m+2)*((2*m+1)*m.centralBinom)^2 := by rw [hr]
        _ = ((2*m+2)*(2*m+1))*((2*m+1)*m.centralBinom^2) := by ring
        _ ≤ ((2*m+2)*(2*m+1))*16^m := Nat.mul_le_mul_left _ (central_even m)
        _ ≤ ((m+1)^2*4)*16^m :=
          Nat.mul_le_mul_right _ (by nlinarith : (2*m+2)*(2*m+1) ≤ (m+1)^2*4)
        _ = _ := by
          have he : (4:ℕ)^(2*m+1) = 16^m*4 := by rw [pow_add, pow_mul]; norm_num
          rw [he]; ring
    have hh := Nat.le_of_mul_le_mul_left hp (by positivity)
    simpa [show (2*m+1)/2=m by omega] using hh

/-- Cubes are bounded by the binomial coefficient times the squared row maximum. -/
theorem upper_bound (n : ℕ) : (n+1)*franel n ≤ 8^n := by
  have hf : franel n ≤ (n.choose (n/2))^2 * 2^n := by
    calc
      franel n ≤ ∑ k ∈ range (n+1), (n.choose (n/2))^2 * n.choose k := by
        apply Finset.sum_le_sum
        intro k hk
        have hh := Nat.choose_le_middle k n
        calc
          (n.choose k)^3 = (n.choose k)^2 * n.choose k := by ring
          _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hh 2)
      _ = _ := by rw [← Finset.mul_sum, Nat.sum_range_choose]
  calc
    (n+1)*franel n ≤ (n+1)*((n.choose (n/2))^2*2^n) := Nat.mul_le_mul_left _ hf
    _ = 2^n*((n+1)*(n.choose (n/2))^2) := by ring
    _ ≤ 2^n*4^n := Nat.mul_le_mul_left _ (central_bound n)
    _ = 8^n := by rw [← mul_pow]; norm_num

end FranelSize

open OMA.S_oeis_a242169 Finset

/-- Every small prime divisor is detected at one of two base-p indices
or at a reflected index in the first prime interval. -/
def H1 : Prop := ∀ n : ℕ, 1 < n → ∀ p : ℕ, p.Prime → p ≤ 2*n → p ∣ franel n →
  (p ≤ n ∧ (p ∣ franel (n % p) ∨ p ∣ franel (n / p))) ∨
  (n < p ∧ p ∣ franel (p-1-n))

/-- The entire contribution from the small primes detected by those tests,
including their full multiplicities, is below a binomial threshold. -/
def H2 : Prop := ∀ n : ℕ, 1 < n →
  let primes := (Icc 2 (2*n)).filter fun p => p.Prime ∧
    ((p ≤ n ∧ (p ∣ franel (n % p) ∨ p ∣ franel (n / p))) ∨
     (n < p ∧ p ∣ franel (p-1-n)))
  (n+1)^2 * (∏ p ∈ primes, p ^ (franel n).factorization p) < 8^n

private theorem product_on_support (m : ℕ) (s : Finset ℕ) :
    (∏ p ∈ s, p ^ m.factorization p) =
    ∏ p ∈ m.primeFactors.filter (· ∈ s), p ^ m.factorization p := by
  symm
  apply Finset.prod_subset
  · intro p hp
    exact (mem_filter.mp hp).2
  · intro p hps hp
    have hnot : p ∉ m.primeFactors := fun h => hp (mem_filter.mpr ⟨h,hps⟩)
    have hz : m.factorization p = 0 := Finsupp.notMem_support_iff.mp (by simpa using hnot)
    rw [hz, pow_zero]

private theorem franel_pos (n : ℕ) : 0 < franel n := by
  have h := FranelSize.lower_bound n
  by_contra! hz
  rw [Nat.eq_zero_of_le_zero hz, mul_zero] at h
  exact (Nat.not_le_of_gt (by positivity : 0 < 8^n)) h

theorem main : H1 → H2 → OMA.R_oeis_a242169_R1.H2 := by
  intro localTest bound n hn
  by_contra! noLarge
  let s := (Icc 2 (2*n)).filter fun p => p.Prime ∧
    ((p ≤ n ∧ (p ∣ franel (n % p) ∨ p ∣ franel (n / p))) ∨
     (n < p ∧ p ∣ franel (p-1-n)))
  have all : ∀ p ∈ (franel n).primeFactors, p ∈ s := by
    intro p hp
    have prime := Nat.prime_of_mem_primeFactors hp
    have divides := Nat.dvd_of_mem_primeFactors hp
    have small : p ≤ 2*n := by
      by_contra! large
      exact noLarge p prime large divides
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨prime.two_le,small⟩,prime,localTest n hn p prime small divides⟩
  have hsum : (∏ p ∈ s, p ^ (franel n).factorization p) = franel n := by
    rw [product_on_support, filter_eq_self.mpr all]
    exact (Nat.prod_primeFactors_pow_factorization (franel_pos n).ne').symm
  have h := bound n hn
  change (n+1)^2 * (∏ p ∈ s, p ^ (franel n).factorization p) < 8^n at h
  rw [hsum] at h
  exact (FranelSize.lower_bound n).not_gt h

/-- Conversely, a large prime factor forces precisely the proposed bound.
The binomial threshold loses no cases. -/
theorem large_prime_forces_bound : OMA.R_oeis_a242169_R1.H2 → H2 := by
  intro large n hn
  obtain ⟨q,hq,hlarge,hdiv⟩ := large n hn
  let s := (Icc 2 (2*n)).filter fun p => p.Prime ∧
    ((p ≤ n ∧ (p ∣ franel (n % p) ∨ p ∣ franel (n / p))) ∨
     (n < p ∧ p ∣ franel (p-1-n)))
  let m := franel n
  let t := m.primeFactors.filter (· ∈ s)
  let prod := ∏ p ∈ t, p ^ m.factorization p
  have hqmem : q ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hq,hdiv,(franel_pos n).ne'⟩
  have hqnot : q ∉ t := by
    intro h
    have hs : q ∈ s := (mem_filter.mp h).2
    exact (not_le_of_gt hlarge) (mem_Icc.mp (mem_filter.mp hs).1).2
  have sub : insert q t ⊆ m.primeFactors := by
    exact insert_subset hqmem (filter_subset _ _)
  have hd : (∏ p ∈ insert q t, p ^ m.factorization p) ∣ m := by
    have hprod := Finset.prod_dvd_prod_of_subset (insert q t) m.primeFactors
      (fun p => p ^ m.factorization p) sub
    rwa [← Nat.prod_primeFactors_pow_factorization (show m≠0 from (franel_pos n).ne')] at hprod
  rw [prod_insert hqnot] at hd
  have hqpos : 0 < m.factorization q := hq.factorization_pos_of_dvd (franel_pos n).ne' hdiv
  have hpow : q ≤ q ^ m.factorization q := by
    simpa using Nat.pow_le_pow_right hq.pos (show 1 ≤ m.factorization q from hqpos)
  have hqp : q * prod ≤ m :=
    (Nat.mul_le_mul_right prod hpow).trans (Nat.le_of_dvd (franel_pos n) hd)
  have prodpos : 0 < prod := Finset.prod_pos fun p hp =>
    pow_pos (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos _
  have strict : (n+1) * prod < q * prod :=
    Nat.mul_lt_mul_of_pos_right (by omega) prodpos
  change (n+1)^2 * (∏ p ∈ s, p ^ m.factorization p) < 8^n
  rw [product_on_support]
  change (n+1)^2 * prod < 8^n
  calc
    _ = (n+1) * ((n+1) * prod) := by ring
    _ < (n+1) * m := Nat.mul_lt_mul_of_pos_left (strict.trans_le hqp) (by omega)
    _ ≤ 8^n := FranelSize.upper_bound n

theorem local_support : H1 := by
  intro n hn p hp hpn hd
  exact FranelLocal.prime_support hn hp hd hpn

theorem size_criterion : OMA.R_oeis_a242169_R1.H2 ↔ H2 :=
  ⟨large_prime_forces_bound, main local_support⟩

end OMA.R_oeis_a242169_R1_H2_R1
