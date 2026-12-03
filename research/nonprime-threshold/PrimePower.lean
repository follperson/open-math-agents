import OMAReductions.R_oeis_a349093_R1
import Mathlib

/-!
# Prime-power bounds for Pell indices

Lechoslaw Ratajczak posed OEIS A349093. @JeremyDevs formalized the registered
statement, and @perturbedmuffin established the accepted critical-prime
criterion and the m=201 split used by the parent reduction. The Pell
development in Mathlib is due to Michael Geißer and Michael Stoll; Aaron
Anderson formalized the squarefree decomposition used by the surrounding
argument. The prime-power Lucas quotient, matrix, and orbit lemmas and this
assembly were formalized by @follperson with OpenAI Codex using Mathlib.
OpenAI Codex used gpt-6.2-astra with gpt-6-luna collaborators. Parent reduction:
https://github.com/lefttosolve2/open-math-agents/pull/133326.

For each odd prime power p^(a+1), the source constructs a prime factor of the
last Lucas quotient that does not divide the preceding quotient. Its
projective order is p^(a+1), so p^(a+1) ≤ r+1. The Pell y-coordinate carries
r into the nonprime product and yields 2*p^(a+1) ≤ m+2. The companion theorem
bounds every p^a dividing an admissible odd Pell index. The index therefore divides the least common multiple of the positive integers
through ⌊(m+2)/2⌋. The three unrestricted cases of the parent reduction remain open.
-/


section
/-! Elementary Pell power bounds and the even-power square identity.
These use Mathlib's norm-one group law and fundamental-solution positivity
(Michael Geißer and Michael Stoll). Formal helpers: @follperson with OpenAI Codex. -/

namespace NonprimePell

/-- Fundamental positive solutions have exponentially growing x coordinates. -/
theorem two_pow_le_x {d : ℤ} {u : Pell.Solution₁ d} (hu : Pell.IsFundamental u)
    (k : ℕ) : (2 : ℤ)^k ≤ (u^k).x := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hx : 0 ≤ (u^k).x := (Pell.Solution₁.x_pow_pos hu.x_pos k).le
    have hy : 0 ≤ (u^k).y := by
      cases k with
      | zero => simp
      | succ k => exact (Pell.Solution₁.y_pow_succ_pos hu.x_pos hu.2.1 k).le
    have hux : (2 : ℤ) ≤ u.x := by have := hu.1; omega
    rw [pow_succ (2 : ℤ), pow_succ u, Pell.Solution₁.x_mul]
    calc
      (2 : ℤ)^k * 2 ≤ (u^k).x * 2 := mul_le_mul_of_nonneg_right ih (by norm_num)
      _ ≤ (u^k).x * u.x := mul_le_mul_of_nonneg_left hux hx
      _ ≤ (u^k).x * u.x + d * ((u^k).y * u.y) := by
        exact le_add_of_nonneg_right (mul_nonneg hu.d_pos.le (mul_nonneg hy hu.2.1.le))

/-- Norm one gives the usual Pell/Chebyshev doubling identity. -/
theorem x_double {d : ℤ} (u : Pell.Solution₁ d) (j : ℕ) :
    (u^(2*j)).x + 1 = 2 * (u^j).x^2 := by
  have he : u^(2*j) = (u^j)*(u^j) := by rw [mul_comm 2 j, pow_mul, pow_two]
  rw [he, Pell.Solution₁.x_mul]
  have hp := (u^j).prop
  nlinarith

/-- Every even positive Pell power produces a square after adding one and halving. -/
theorem even_x_half_succ_of_pos {d : ℤ} {u : Pell.Solution₁ d} (hu : 0 < u.x)
    (j : ℕ) : ((u^(2*j)).x.toNat + 1) / 2 = ((u^j).x.toNat)^2 := by
  have hx := Pell.Solution₁.x_pow_pos hu j
  have hxx := Pell.Solution₁.x_pow_pos hu (2*j)
  have hnat : (u^(2*j)).x.toNat + 1 = 2 * ((u^j).x.toNat)^2 := by
    have hi := x_double u j
    have hc1 := Int.toNat_of_nonneg hx.le
    have hc2 := Int.toNat_of_nonneg hxx.le
    exact_mod_cast (show ((u^(2*j)).x.toNat : ℤ) + 1 =
      2 * ((u^j).x.toNat : ℤ)^2 by simpa only [hc1, hc2] using hi)
  rw [hnat, Nat.mul_div_right]
  norm_num

/-- The fundamental-solution specialization used by the reduction. -/
theorem even_x_half_succ {d : ℤ} {u : Pell.Solution₁ d} (hu : Pell.IsFundamental u)
    (j : ℕ) : ((u^(2*j)).x.toNat + 1) / 2 = ((u^j).x.toNat)^2 :=
  even_x_half_succ_of_pos hu.x_pos j

/-- The same exponential bound with natural coordinates. -/
theorem two_pow_le_x_toNat {d : ℤ} {u : Pell.Solution₁ d} (hu : Pell.IsFundamental u)
    (k : ℕ) : 2^k ≤ (u^k).x.toNat := by
  have h := two_pow_le_x hu k
  have hx := Int.toNat_of_nonneg (Pell.Solution₁.x_pow_pos hu.x_pos k).le
  exact_mod_cast (show (2 : ℤ)^k ≤ ((u^k).x.toNat : ℤ) by simpa only [hx] using h)

/-- Dividing a known multiple D*s² by D preserves the square factor. -/
theorem square_dvd_quotient {D P n s : ℕ} (hD : D ∣ P)
    (heq : n*(n+1) = D*s^2) (hprod : n*(n+1) ∣ P) : s^2 ∣ P/D := by
  apply (Nat.dvd_div_iff_mul_dvd hD).mpr
  rwa [← heq]

end NonprimePell
end


section
namespace NonprimePell

/-- The y coordinate satisfies the second-order recurrence of the companion matrix. -/
theorem pell_y_recurrence {d : ℤ} (v : Pell.Solution₁ d) (j : ℕ) :
    (v^(j+2)).y = 2*v.x*(v^(j+1)).y - (v^j).y := by
  have he : v^(j+1)*v⁻¹ = v^j := by
    rw [pow_succ, mul_assoc, mul_inv_cancel, mul_one]
  have hm := Pell.Solution₁.y_mul (v^(j+1)) v⁻¹
  rw [he, Pell.Solution₁.x_inv, Pell.Solution₁.y_inv] at hm
  have hs : v^(j+2) = v^(j+1)*v := by rw [show j+2 = (j+1)+1 by omega, pow_succ]
  rw [hs, Pell.Solution₁.y_mul]
  nlinarith

/-- Chebyshev's second-kind polynomials furnish the normalized integer sequence. -/
theorem lucas_sequence_exists (a : ℤ) :
    ∃ U : ℕ → ℤ, U 0 = 0 ∧ U 1 = 1 ∧
      ∀ j : ℕ, U (j+2) = 2*a*U (j+1)-U j := by
  let U : ℕ → ℤ := fun j =>
    (Polynomial.Chebyshev.S ℤ ((j : ℤ)-1)).eval (2*a)
  refine ⟨U, ?_, ?_, ?_⟩
  · simp [U]
  · simp [U]
  · intro j
    dsimp only [U]
    have hleft : ((j+2 : ℕ) : ℤ)-1 = ((j : ℤ)-1)+2 := by omega
    have hmid : ((j+1 : ℕ) : ℤ)-1 = ((j : ℤ)-1)+1 := by omega
    rw [hleft, hmid, Polynomial.Chebyshev.S_add_two]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X]

/-- Any sequence with this normalization is the Pell y coefficient. -/
theorem pell_y_eq_mul {d : ℤ} (v : Pell.Solution₁ d) (U : ℕ → ℤ)
    (h0 : U 0 = 0) (h1 : U 1 = 1)
    (hrec : ∀ j : ℕ, U (j+2) = 2*v.x*U (j+1)-U j) (j : ℕ) :
    (v^j).y = v.y * U j := by
  induction j using Nat.twoStepInduction with
  | zero => simp [h0]
  | one => simp [h1]
  | more j hj hj1 =>
    rw [pell_y_recurrence, hj, hj1, hrec]
    ring

/-- The normalized sequence grows at least linearly, with positive increments. -/
theorem lucas_growth (a : ℤ) (ha : 1 ≤ a) (U : ℕ → ℤ)
    (h0 : U 0 = 0) (h1 : U 1 = 1)
    (hrec : ∀ j : ℕ, U (j+2) = 2*a*U (j+1)-U j) (j : ℕ) :
    (j : ℤ) ≤ U j ∧ U j + 1 ≤ U (j+1) := by
  induction j with
  | zero => simp [h0,h1]
  | succ j ih =>
    have hpos : 0 ≤ U (j+1) := by
      have hj : (0 : ℤ) ≤ j := by positivity
      omega
    have hm := mul_nonneg (show 0 ≤ 2*a-2 by omega) hpos
    have hr := hrec j
    constructor
    · push_cast
      omega
    · change U (j+1)+1 ≤ U (j+2)
      nlinarith

/-- For every index at least two, the coefficient has a prime divisor. -/
theorem prime_dvd_pell_y {d : ℤ} (v : Pell.Solution₁ d) (hx : 2 ≤ v.x)
    (hy : 0 < v.y) (U : ℕ → ℤ) (h0 : U 0 = 0) (h1 : U 1 = 1)
    (hrec : ∀ j : ℕ, U (j+2) = 2*v.x*U (j+1)-U j)
    {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    ∃ r : ℕ, r.Prime ∧ (r : ℤ) ∣ U ℓ ∧ r ∣ (v^ℓ).y.toNat := by
  have hg := (lucas_growth v.x (by omega) U h0 h1 hrec ℓ).1
  have hℓZ : (2 : ℤ) ≤ ℓ := by exact_mod_cast hℓ
  have hU : 2 ≤ U ℓ := hℓZ.trans hg
  have hUn : 2 ≤ (U ℓ).toNat := by omega
  obtain ⟨r, hr, hd⟩ := Nat.exists_prime_and_dvd (show (U ℓ).toNat ≠ 1 by omega)
  have hcast : ((U ℓ).toNat : ℤ) = U ℓ := Int.toNat_of_nonneg (by omega)
  have hdZ : (r : ℤ) ∣ U ℓ := by
    rw [← hcast]
    exact_mod_cast hd
  have hpell := pell_y_eq_mul v U h0 h1 hrec ℓ
  have hyℓ : 0 ≤ (v^ℓ).y := by
    rw [hpell]
    positivity
  have hdY : (r : ℤ) ∣ (v^ℓ).y := by
    rw [hpell]
    exact dvd_mul_of_dvd_right hdZ v.y
  refine ⟨r, hr, hdZ, ?_⟩
  have hcY := Int.toNat_of_nonneg hyℓ
  exact_mod_cast (show (r : ℤ) ∣ ((v^ℓ).y.toNat : ℤ) by simpa only [hcY] using hdY)

end NonprimePell
end


section
/-
A prime scalar exponent for a nonscalar companion matrix is at most r+1.
Uses Mathlib finite-group order theory and Matrix.card_GL_field; the proof
passes to GL₂, then factors its cardinality. No finite-field enumeration.
-/

namespace NonprimePell

theorem scalar_prime_le (r ℓ : ℕ) (hr : r.Prime) (hℓ : ℓ.Prime)
    (t c : ZMod r)
    (h : (!![t, -1; 1, 0] : Matrix (Fin 2) (Fin 2) (ZMod r)) ^ ℓ =
      Matrix.scalar (Fin 2) c) : ℓ ≤ r + 1 := by
  have : Fact r.Prime := ⟨hr⟩
  have hr2 : 2 ≤ r := hr.two_le
  let C : Matrix (Fin 2) (Fin 2) (ZMod r) := !![t, -1; 1, 0]
  have hdet : C.det ≠ 0 := by simp [C, Matrix.det_fin_two]
  let g : GL (Fin 2) (ZMod r) := Matrix.GeneralLinearGroup.mkOfDetNeZero C hdet
  have hg : (g : Matrix (Fin 2) (Fin 2) (ZMod r)) = C := rfl
  have hdvd : ℓ ∣ orderOf g := by
    by_contra hn
    have hc : ℓ.Coprime (orderOf g) := (hℓ.coprime_iff_not_dvd).mpr hn
    obtain ⟨m, hm⟩ := exists_pow_eq_self_of_coprime hc
    have hm' := congrArg (fun u : GL (Fin 2) (ZMod r) =>
      (u : Matrix (Fin 2) (Fin 2) (ZMod r))) hm
    change (C ^ ℓ) ^ m = C at hm'
    rw [h, ← map_pow] at hm'
    have he := congrFun (congrFun hm' 1) 0
    simp [C] at he
  have hcard := hdvd.trans (orderOf_dvd_natCard g)
  rw [Matrix.card_GL_field, Fin.prod_univ_two] at hcard
  simp only [ZMod.card, Fin.val_zero, Fin.val_one, pow_zero, pow_one] at hcard
  have e1 : r ^ 2 - 1 = (r - 1) * (r + 1) := by
    have := hr.two_le
    nlinarith [Nat.sub_add_cancel (show 1 ≤ r by omega),
      Nat.sub_add_cancel (show 1 ≤ r ^ 2 by nlinarith [hr.two_le])]
  have e2 : r ^ 2 - r = r * (r - 1) := by
    have := hr.two_le
    nlinarith [Nat.sub_add_cancel (show 1 ≤ r by omega),
      Nat.sub_add_cancel (show r ≤ r ^ 2 by nlinarith)]
  rw [e1, e2] at hcard
  rcases hℓ.dvd_mul.mp hcard with hleft | hright
  · rcases hℓ.dvd_mul.mp hleft with h | h
    · have := Nat.le_of_dvd (by omega : 0 < r - 1) h
      omega
    · exact Nat.le_of_dvd (by omega) h
  · rcases hℓ.dvd_mul.mp hright with h | h
    · have := Nat.le_of_dvd hr.pos h
      omega
    · have := Nat.le_of_dvd (by omega : 0 < r - 1) h
      omega

end NonprimePell
end


section
/-!
Pell index smoothness from a local prime-order bound. The local order bound
is an explicit hypothesis; no primitive-divisor theorem is assumed implicitly.
The nonprime-product factor bound is adapted from @perturbedmuffin's accepted
A349093 reduction. Pell positivity and the norm-one group law are Mathlib's
(Michael Geißer and Michael Stoll). Assembly: @follperson with OpenAI Codex.
-/

namespace NonprimePell

/-- A prime divisor of an index can be isolated by taking a smaller Pell power. -/
theorem prime_index_factor
    (local_factor : ∀ (D : ℤ) (v : Pell.Solution₁ D), 1 < v.x → 0 < v.y →
      ∀ l : ℕ, l.Prime → ∃ r : ℕ, r.Prime ∧ r ∣ (v^l).y.toNat ∧ l ≤ r+1)
    {D : ℤ} {u : Pell.Solution₁ D} (hu : Pell.IsFundamental u)
    {k l : ℕ} (hk : 0 < k) (hl : l.Prime) (hlk : l ∣ k) :
    ∃ r : ℕ, r.Prime ∧ r ∣ (u^k).y.toNat ∧ l ≤ r+1 := by
  have hq : 0 < k/l := Nat.div_pos (Nat.le_of_dvd hk hlk) hl.pos
  have hx : 1 < (u^(k/l)).x :=
    lt_of_lt_of_le (one_lt_pow₀ (by norm_num : (1 : ℤ) < 2) hq.ne')
      (two_pow_le_x hu (k/l))
  have hy : 0 < (u^(k/l)).y := by
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
    rw [hj]
    exact Pell.Solution₁.y_pow_succ_pos hu.x_pos hu.2.1 j
  have he : (u^(k/l))^l = u^k := by
    rw [← pow_mul, Nat.div_mul_cancel hlk]
  simpa only [he] using local_factor D (u^(k/l)) hx hy l hl

/-- The elementary natural-number part, independent of Pell equations. -/
theorem prime_index_bound_of_factor_bound {N D m s l : ℕ}
    (hm : 4 ≤ m) (hD : D ∣ N) (hs : s^2 ∣ N/D)
    (bound : ∀ r : ℕ, r.Prime → r ∣ N → 2*r ≤ m)
    (factor : ∃ r : ℕ, r.Prime ∧ r ∣ 2*s ∧ l ≤ r+1) :
    2*l ≤ m+2 := by
  obtain ⟨r, hr, hrs, hl⟩ := factor
  by_cases htwo : r = 2
  · subst r
    omega
  have hrnot : ¬ r ∣ 2 := by
    intro hd
    have := (Nat.dvd_prime Nat.prime_two).mp hd
    rcases this with h | h
    · exact hr.ne_one h
    · exact htwo h
  have hrs' : r ∣ s := (hr.dvd_mul.mp hrs).resolve_left hrnot
  have hrN : r ∣ N := by
    have hrss : r ∣ s^2 := by
      simpa only [pow_two] using hrs'.trans (dvd_mul_right s s)
    exact (hrss.trans hs).trans (Nat.div_dvd_of_dvd hD)
  have := bound r hr hrN
  omega

/-- A prime dividing a product of nonprimes is at most half its cutoff.
Adapted from @perturbedmuffin's accepted reduction. -/
theorem nonprime_product_prime_bound {m r : ℕ} (hr : r.Prime)
    (hd : r ∣ OMA.S_oeis_a349093.P m) : 2*r ≤ m := by
  classical
  obtain ⟨a, ha, had⟩ := ((Nat.prime_iff.mp hr).dvd_finsetProd_iff id).mp hd
  obtain ⟨⟨ha1, ham⟩, han⟩ := Finset.mem_filter.mp ha |>.imp_left Finset.mem_Icc.mp
  obtain ⟨b, hb⟩ := had
  change a = r*b at hb
  have hb2 : 2 ≤ b := by
    by_contra! h
    interval_cases b
    · simp_all
    · apply han
      rw [hb, mul_one]
      exact hr
  calc
    2*r = r*2 := Nat.mul_comm _ _
    _ ≤ r*b := Nat.mul_le_mul_left r hb2
    _ = a := hb.symm
    _ ≤ m := ham

/-- Every prime divisor of a remaining Pell index is bounded by the product cutoff. -/
theorem prime_index_bound
    (local_factor : ∀ (D : ℤ) (v : Pell.Solution₁ D), 1 < v.x → 0 < v.y →
      ∀ l : ℕ, l.Prime → ∃ r : ℕ, r.Prime ∧ r ∣ (v^l).y.toNat ∧ l ≤ r+1)
    {m D k s l : ℕ} {u : Pell.Solution₁ (D : ℤ)}
    (hu : Pell.IsFundamental u) (hm : 201 < m) (hk : 0 < k)
    (hD : D ∣ OMA.S_oeis_a349093.P m)
    (hy : (u^k).y.toNat = 2*s)
    (hs : s^2 ∣ OMA.S_oeis_a349093.P m / D)
    (hl : l.Prime) (hlk : l ∣ k) : 2*l ≤ m+2 := by
  apply prime_index_bound_of_factor_bound (by omega) hD hs
    (fun r hr hd => nonprime_product_prime_bound hr hd)
  simpa only [hy] using prime_index_factor local_factor hu hk hl hlk

end NonprimePell
end


section
namespace NonprimePell

/-- The normalized recurrence is the off-diagonal entry of the companion power. -/
theorem companion_power_formula {r : ℕ} (t : ZMod r) (U : ℕ → ZMod r)
    (h0 : U 0 = 0) (h1 : U 1 = 1)
    (hrec : ∀ j : ℕ, U (j+2) = t*U (j+1)-U j)
    {n : ℕ} (hn : 1 ≤ n) :
    (!![t, -1; 1, 0] : Matrix (Fin 2) (Fin 2) (ZMod r)) ^ n =
      !![U (n+1), -U n; U n, -U (n-1)] := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases heq : n = 1
    · subst n
      have h2 := hrec 0
      norm_num [h0, h1] at h2
      ext i j
      fin_cases i <;> fin_cases j <;> simp [h0, h1, h2]
    · have hn2 : 2 ≤ n := by omega
      let C : Matrix (Fin 2) (Fin 2) (ZMod r) := !![t, -1; 1, 0]
      have hprev : C ^ (n-1) = !![U ((n-1)+1), -U (n-1); U (n-1), -U ((n-1)-1)] :=
        ih (n-1) (by omega) (by omega)
      have hpow : C ^ n = C ^ (n-1) * C := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
      rw [hpow, hprev]
      ext i j
      fin_cases i <;> fin_cases j <;>
      simp [C, Matrix.mul_apply, Fin.sum_univ_two]
      · have h := hrec (n-1)
        have hidx : n-1+1=n := by omega
        have hidx2 : n-1+2=n+1 := by omega
        rw [hidx, hidx2] at h
        rw [hidx, mul_comm (U n) t]
        simpa [sub_eq_add_neg] using h.symm
      · simp [show n-1+1=n by omega]
      · have h := hrec (n-2)
        have hidx : n-2+1=n-1 := by omega
        have hidx2 : n-2+2=n := by omega
        have hidx3 : n-1-1=n-2 := by omega
        rw [hidx, hidx2] at h
        rw [mul_comm (U (n-1)) t]
        simpa [sub_eq_add_neg, hidx3] using h.symm

/-- A coefficient divisible by the characteristic makes the companion power scalar. -/
theorem companion_power_scalar {r : ℕ} (t : ZMod r) (U : ℕ → ZMod r)
    (h0 : U 0 = 0) (h1 : U 1 = 1)
    (hrec : ∀ j : ℕ, U (j+2) = t*U (j+1)-U j)
    {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (hdiv : U ℓ = 0) :
    (!![t, -1; 1, 0] : Matrix (Fin 2) (Fin 2) (ZMod r)) ^ ℓ =
      Matrix.scalar (Fin 2) (U (ℓ+1)) := by
  have hformula := companion_power_formula t U h0 h1 hrec (by omega : 1 ≤ ℓ)
  rw [hformula]
  have hnext : U (ℓ+1) = -U (ℓ-1) := by
    have h := hrec (ℓ-1)
    have hs : ℓ-1+2 = ℓ+1 := by omega
    have hm : ℓ-1+1 = ℓ := by omega
    rw [hs, hm, hdiv] at h
    simpa using h
  rw [hdiv, hnext]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The local prime factor required by the index bound, from Pell recurrence. -/
theorem local_factor
    (D : ℤ) (v : Pell.Solution₁ D) (hx : 1 < v.x) (hy : 0 < v.y)
    (ℓ : ℕ) (hℓ : ℓ.Prime) :
    ∃ r : ℕ, r.Prime ∧ r ∣ (v^ℓ).y.toNat ∧ ℓ ≤ r+1 := by
  obtain ⟨U, h0, h1, hrec⟩ := lucas_sequence_exists v.x
  have hx' : 2 ≤ v.x := by omega
  obtain ⟨r, hr, hdiv, hpell⟩ :=
    prime_dvd_pell_y v hx' hy U h0 h1 hrec hℓ.two_le
  let Um : ℕ → ZMod r := fun j => (U j : ZMod r)
  have hm0 : Um 0 = 0 := by simp [Um, h0]
  have hm1 : Um 1 = 1 := by simp [Um, h1]
  have hmrec : ∀ j : ℕ, Um (j+2) = 2*(v.x : ZMod r)*Um (j+1)-Um j := by
    intro j
    change (U (j+2) : ZMod r) = _
    rw [hrec j]
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
    ring
  have hzero : Um ℓ = 0 := by
    change (U ℓ : ZMod r) = 0
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hdiv
  have hscalar := companion_power_scalar (2*(v.x : ZMod r)) Um hm0 hm1 hmrec
    hℓ.two_le hzero
  have hbound := scalar_prime_le r ℓ hr hℓ (2*(v.x : ZMod r)) (Um (ℓ+1)) hscalar
  exact ⟨r, hr, hpell, hbound⟩

end NonprimePell
end


section
/-!
A permutation whose order is a prime power has an orbit of that size.
For the action of SL₂ on the projective line this gives a bound of r+1.
Formalized by @follperson with OpenAI Codex, using Mathlib's projective-line
action, its kernel calculation, and cardinality formula.
-/

namespace NonprimePell

/-- A permutation whose first identity among consecutive prime powers is the
larger power has at least that many points in one orbit. -/
theorem prime_power_permutation_bound {X : Type*} [Finite X] (g : Equiv.Perm X)
    {p a : ℕ} (hp : p.Prime) (hi : g^(p^(a+1)) = 1)
    (lo : g^(p^a) ≠ 1) : p^(a+1) ≤ Nat.card X := by
  classical
  let : Fintype X := Fintype.ofFinite X
  obtain ⟨x,hx⟩ : ∃ x : X, (g^(p^a)) x ≠ x := by
    by_contra! h
    exact lo (Equiv.ext h)
  have high : Function.IsPeriodicPt g (p^(a+1)) x := by
    change (g : X → X)^[p^(a+1)] x = x
    rw [← Equiv.Perm.coe_pow, hi]
    rfl
  have low : ¬ Function.IsPeriodicPt g (p^a) x := by
    simpa only [Function.IsPeriodicPt, Function.IsFixedPt, Equiv.Perm.coe_pow] using hx
  obtain ⟨j,hj,he⟩ := (Nat.dvd_prime_pow hp).mp high.minimalPeriod_dvd
  have hj' : j = a+1 := by
    by_contra hn
    apply low
    apply Function.isPeriodicPt_iff_minimalPeriod_dvd.mpr
    rw [he]
    exact pow_dvd_pow p (by omega)
  have H : Function.minimalPeriod g x ≤ Fintype.card X := Function.minimalPeriod_le_card
  simpa only [he,hj',Fintype.card_eq_nat_card] using H

open scoped LinearAlgebra.Projectivization

/-- A determinant-one 2×2 matrix over a prime field whose first scalar
prime-power exponent is p^(a+1) has p^(a+1) ≤ r+1. -/
theorem prime_power_projective_bound {r p a : ℕ} [Fact r.Prime] (hp : p.Prime)
    (M : Matrix.SpecialLinearGroup (Fin 2) (ZMod r))
    (hi : ∃ c, Matrix.scalar (Fin 2) c = (M^(p^(a+1))).val)
    (lo : ¬ ∃ c, Matrix.scalar (Fin 2) c = (M^(p^a)).val) :
    p^(a+1) ≤ r+1 := by
  classical
  let X := Projectivization (ZMod r) (Fin 2 → ZMod r)
  let f := MulAction.toPermHom (Matrix.SpecialLinearGroup (Fin 2) (ZMod r)) X
  have status (B : Matrix.SpecialLinearGroup (Fin 2) (ZMod r)) :
      f B = 1 ↔ ∃ c, Matrix.scalar (Fin 2) c = B.val := by
    change B ∈ (MulAction.toPermHom _ (Projectivization (ZMod r) (Fin 2 → ZMod r))).ker ↔ _
    rw [Projectivization.SL_mulAction_ker, Matrix.SpecialLinearGroup.mem_center_iff]
    constructor
    · rintro ⟨c,_,hc⟩
      exact ⟨c,hc⟩
    · rintro ⟨c,hc⟩
      refine ⟨c,?_,hc⟩
      simpa using (congrArg Matrix.det hc).trans B.property
  have high : (f M)^(p^(a+1)) = 1 := by rw [← map_pow]; exact (status _).mpr hi
  have low : (f M)^(p^a) ≠ 1 := by rw [← map_pow]; exact fun h => lo ((status _).mp h)
  have H := prime_power_permutation_bound (f M) hp high low
  have cardX := Projectivization.card_of_finrank_two (ZMod r) (Fin 2 → ZMod r) (by simp)
  simpa [X, cardX, Nat.card_zmod] using H

/-- The first zero at a prime-power index bounds that index by the number
of points on the projective line. -/
theorem prime_power_bound_of_first_zero {r p a : ℕ} [Fact r.Prime] (hp : p.Prime)
    (t : ZMod r) (U : ℕ → ZMod r) (h0 : U 0 = 0) (h1 : U 1 = 1)
    (hrec : ∀ j : ℕ, U (j+2) = t * U (j+1) - U j)
    (hi : U (p^(a+1)) = 0) (lo : U (p^a) ≠ 0) : p^(a+1) ≤ r+1 := by
  let C : Matrix (Fin 2) (Fin 2) (ZMod r) := !![t,-1;1,0]
  let M : Matrix.SpecialLinearGroup (Fin 2) (ZMod r) :=
    ⟨C, by simp [C, Matrix.det_fin_two]⟩
  have basepos : 0 < p^a := pow_pos hp.pos a
  have big : 2 ≤ p^(a+1) := by
    rw [pow_succ]
    nlinarith [hp.two_le]
  apply prime_power_projective_bound hp M
  · refine ⟨U (p^(a+1)+1),?_⟩
    rw [Matrix.SpecialLinearGroup.coe_pow]
    exact (companion_power_scalar t U h0 h1 hrec big hi).symm
  · rintro ⟨c,h⟩
    rw [Matrix.SpecialLinearGroup.coe_pow] at h
    change Matrix.scalar (Fin 2) c = C^(p^a) at h
    rw [show C^(p^a) = _ from companion_power_formula t U h0 h1 hrec basepos] at h
    have off := congrArg (fun A : Matrix (Fin 2) (Fin 2) (ZMod r) => A 1 0) h
    exact lo (by simpa using off.symm)

end NonprimePell
end


section
namespace NonprimePell

/-- Splitting the index of a normalized Lucas sequence into two factors.
The second factor is evaluated at the corresponding higher Pell solution. -/
theorem lucas_index_product {D : ℤ} (v : Pell.Solution₁ D) (hy : 0 < v.y)
    (j : ℕ) (U V : ℕ → ℤ)
    (U0 : U 0 = 0) (U1 : U 1 = 1)
    (Urec : ∀ i, U (i+2) = 2*v.x*U (i+1)-U i)
    (V0 : V 0 = 0) (V1 : V 1 = 1)
    (Vrec : ∀ i, V (i+2) = 2*(v^j).x*V (i+1)-V i)
    (k : ℕ) : U (j*k) = U j * V k := by
  apply mul_left_cancel₀ hy.ne'
  rw [← pell_y_eq_mul v U U0 U1 Urec, pow_mul, pell_y_eq_mul (v^j) V V0 V1 Vrec,
    pell_y_eq_mul v U U0 U1 Urec, mul_assoc]

/-- A new prime in the last Lucas quotient of a prime power gives both a
divisor of the y-coordinate and the sharp projective-order bound. -/
theorem prime_power_from_fresh_factor {D : ℤ} (v : Pell.Solution₁ D)
    (hx : 1 ≤ v.x) (hy : 0 < v.y) {r p a : ℕ} (hr : r.Prime) (hp : p.Prime)
    (U V : ℕ → ℤ)
    (U0 : U 0 = 0) (U1 : U 1 = 1)
    (Urec : ∀ i, U (i+2) = 2*v.x*U (i+1)-U i)
    (V0 : V 0 = 0) (V1 : V 1 = 1)
    (Vrec : ∀ i, V (i+2) = 2*(v^(p^a)).x*V (i+1)-V i)
    (hd : (r : ℤ) ∣ V p) (hf : ¬ (r : ℤ) ∣ U (p^a)) :
    r ∣ (v^(p^(a+1))).y.toNat ∧ p^(a+1) ≤ r+1 := by
  have hu : (r : ℤ) ∣ U (p^(a+1)) := by
    rw [pow_succ, lucas_index_product v hy (p^a) U V U0 U1 Urec V0 V1 Vrec p]
    exact dvd_mul_of_dvd_right hd _
  have hpos : 0 ≤ (v^(p^(a+1))).y := by
    rw [pell_y_eq_mul v U U0 U1 Urec]
    exact mul_nonneg hy.le ((Nat.cast_nonneg _).trans
      (lucas_growth v.x hx U U0 U1 Urec (p^(a+1))).1)
  have hY : (r : ℤ) ∣ (v^(p^(a+1))).y := by
    rw [pell_y_eq_mul v U U0 U1 Urec]
    exact dvd_mul_of_dvd_right hu _
  constructor
  · have hcast := Int.toNat_of_nonneg hpos
    rw [← hcast] at hY
    exact_mod_cast hY
  · have : Fact r.Prime := ⟨hr⟩
    let W : ℕ → ZMod r := fun i => U i
    apply prime_power_bound_of_first_zero hp (2*(v.x : ZMod r)) W
    · simp [W, U0]
    · simp [W, U1]
    · intro i
      dsimp only [W]
      rw [Urec i]
      push_cast
      ring
    · exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hu
    · exact fun hz => hf ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz)

end NonprimePell
end


section
namespace NonprimePell

/-- If each positive odd prime-power index has a sufficiently large prime
factor of its Pell y-coordinate, every such prime power in an admissible
index fits below half the nonprime cutoff, up to one. -/
theorem prime_power_index_bound
    (factor : ∀ (D : ℤ) (v : Pell.Solution₁ D), 1 < v.x → 0 < v.y →
      ∀ p a : ℕ, p.Prime → Odd p →
        ∃ r : ℕ, r.Prime ∧ r ∣ (v^(p^(a+1))).y.toNat ∧ p^(a+1) ≤ r+1)
    {m D k s p a : ℕ} {u : Pell.Solution₁ (D : ℤ)}
    (hu : Pell.IsFundamental u) (hm : 201 < m) (hk : 0 < k) (hodd : Odd k)
    (hD : D ∣ OMA.S_oeis_a349093.P m)
    (hy : (u^k).y.toNat = 2*s)
    (hs : s^2 ∣ OMA.S_oeis_a349093.P m / D)
    (hp : p.Prime) (hd : p^a ∣ k) : 2 * p^a ≤ m+2 := by
  cases a with
  | zero => simp
  | succ a =>
    let e := p^(a+1)
    have he : e ∣ k := hd
    have hpe : p ∣ e := by dsimp [e]; rw [pow_succ]; exact dvd_mul_left _ _
    have hpo : Odd p := by
      rcases hp.eq_two_or_odd with h | h
      · exfalso
        subst p
        have htwo := hpe.trans he
        rcases htwo with ⟨l,hl⟩
        rcases hodd with ⟨j,hj⟩
        omega
      · exact Nat.odd_iff.mpr h
    have hq : 0 < k/e := Nat.div_pos (Nat.le_of_dvd hk he) (pow_pos hp.pos _)
    have hx : 1 < (u^(k/e)).x :=
      lt_of_lt_of_le (one_lt_pow₀ (by norm_num : (1 : ℤ) < 2) hq.ne') (two_pow_le_x hu _)
    have hyq : 0 < (u^(k/e)).y := by
      obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
      rw [hj]
      exact Pell.Solution₁.y_pow_succ_pos hu.x_pos hu.2.1 j
    have heq : (u^(k/e))^e = u^k := by rw [← pow_mul, Nat.div_mul_cancel he]
    apply prime_index_bound_of_factor_bound (by omega) hD hs
      (fun r hr hd => nonprime_product_prime_bound hr hd)
    obtain ⟨r,hr,hrd,hrsize⟩ := factor D (u^(k/e)) hx hyq p a hp hpo
    change r ∣ ((u^(k/e))^e).y.toNat at hrd
    rw [heq,hy] at hrd
    exact ⟨r,hr,hrd,hrsize⟩

end NonprimePell
end


section
/-!
A local common-prime exclusion for neighboring odd-prime Lucas quotients.
If a prime divides the Pell y-coordinate at one stage, the Pell equation forces
its x-coordinate to be ±1 modulo that prime. At ±1, the next odd-prime Lucas
coefficient is the prime index itself. Thus adjacent quotient factors have no
common prime except the index prime.
-/

namespace NonprimePellPrimePower

/-- A normalized Lucas recurrence at coefficient `1` is the index. -/
theorem lucas_at_one {R : Type*} [CommRing R] (U : ℕ → R)
    (h0 : U 0 = 0) (h1 : U 1 = 1)
    (hrec : ∀ n : ℕ, U (n+2) = 2*U (n+1)-U n) (n : ℕ) :
    U n = (n : R) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [h0]
  | one => simp [h1]
  | more n hn hn1 =>
      rw [hrec n, hn, hn1]
      push_cast
      ring

/-- At coefficient `-1`, an odd-index Lucas coefficient is again the index. -/
theorem lucas_at_neg_one {R : Type*} [CommRing R] (U : ℕ → R)
    (h0 : U 0 = 0) (h1 : U 1 = 1)
    (hrec : ∀ n : ℕ, U (n+2) = -2*U (n+1)-U n) (n : ℕ) :
    U n = if Odd n then (n : R) else -(n : R) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [h0]
  | one => simp [h1]
  | more n hn hn1 =>
      rcases Nat.even_or_odd n with ⟨j, hj⟩ | ⟨j, hj⟩
      · have hEven : ¬ Odd n := by rw [hj]; norm_num
        have hOdd1 : Odd (n+1) := by rw [hj]; exact ⟨j, by omega⟩
        have hEven2 : ¬ Odd (n+2) := by
          intro h; rcases h with ⟨k, hk⟩; rw [hj] at hk; omega
        rw [hrec n, hn, hn1, if_neg hEven, if_pos hOdd1, if_neg hEven2]
        push_cast
        ring
      · have hOdd : Odd n := by rw [hj]; exact ⟨j, by omega⟩
        have hEven1 : ¬ Odd (n+1) := by
          intro h; rcases h with ⟨k, hk⟩; rw [hj] at hk; omega
        have hOdd2 : Odd (n+2) := by rw [hj]; exact ⟨j+1, by omega⟩
        rw [hrec n, hn, hn1, if_pos hOdd, if_neg hEven1, if_pos hOdd2]
        push_cast
        ring

/-- A normalized Lucas sequence with coefficient at least one is
nonnegative and gains at least one at each step. -/
theorem lucas_growth (a : ℤ) (ha : 1 ≤ a) (U : ℕ → ℤ)
    (h0 : U 0 = 0) (h1 : U 1 = 1)
    (hrec : ∀ j : ℕ, U (j+2) = 2*a*U (j+1)-U j) (j : ℕ) :
    (j : ℤ) ≤ U j ∧ U j + 1 ≤ U (j+1) := by
  induction j with
  | zero => simp [h0, h1]
  | succ j ih =>
    have hpos : 0 ≤ U (j+1) := by
      have hj : (0 : ℤ) ≤ j := by positivity
      omega
    have hm := mul_nonneg (show 0 ≤ 2*a-2 by omega) hpos
    have hr := hrec j
    constructor
    · push_cast
      omega
    · change U (j+1)+1 ≤ U (j+2)
      nlinarith

/-- The normalized Lucas sequence grows strictly past its index from
index two onward when its coefficient is at least one. -/
theorem lucas_growth_strict (a : ℤ) (ha : 2 ≤ a) (U : ℕ → ℤ)
    (h0 : U 0 = 0) (h1 : U 1 = 1)
    (hrec : ∀ j : ℕ, U (j+2) = 2*a*U (j+1)-U j)
    {n : ℕ} (hn : 2 ≤ n) : (n : ℤ) < U n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases htwo : n = 2
    · subst n
      have h2 := hrec 0
      simp [h0, h1] at h2
      calc
        (2 : ℤ) < 2*a := by nlinarith [ha]
        _ = U 2 := h2.symm
    · have hn3 : 3 ≤ n := by omega
      have hprev := ih (n-1) (by omega) (by omega)
      have hgrowth := lucas_growth a (by omega) U h0 h1 hrec (n-1)
      have hstep : U (n-1)+1 ≤ U n := by
        simpa only [Nat.sub_add_cancel (by omega : 1 ≤ n)] using hgrowth.2
      have hidx : (n : ℤ) = ((n-1 : ℕ) : ℤ)+1 := by omega
      rw [hidx]
      omega

/-- A prime common to consecutive odd-prime Lucas quotient factors is the
index prime. The hypotheses express the adjacent stages: `y` is the earlier
Pell y-coordinate, while `U ℓ` is the next quotient factor. -/
theorem common_prime_adjacent_quotients
    {r ℓ : ℕ} (hr : r.Prime) (hℓ : ℓ.Prime) (hℓodd : Odd ℓ)
    {D x y : ℤ} (hpell : x^2 - D*y^2 = 1)
    (U : ℕ → ℤ) (h0 : U 0 = 0) (h1 : U 1 = 1)
    (hrec : ∀ n : ℕ, U (n+2) = 2*x*U (n+1)-U n)
    (hyr : (r : ℤ) ∣ y) (hquot : (r : ℤ) ∣ U ℓ) : r = ℓ := by
  let _ : Fact r.Prime := ⟨hr⟩
  let V : ℕ → ZMod r := fun n => (U n : ZMod r)
  have hyz : (y : ZMod r) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hyr
  have hpellz : (x : ZMod r)^2 - (D : ZMod r)*(y : ZMod r)^2 = 1 := by
    have h := congrArg (fun z : ℤ => (z : ZMod r)) hpell
    simpa only [Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_one] using h
  have hx2 : (x : ZMod r)^2 = 1 := by
    simpa [hyz] using hpellz
  have hV0 : V 0 = 0 := by simp [V, h0]
  have hV1 : V 1 = 1 := by simp [V, h1]
  have hVrec : ∀ n : ℕ, V (n+2) = 2*(x : ZMod r)*V (n+1)-V n := by
    intro n
    change (U (n+2) : ZMod r) = _
    rw [hrec n]
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
    ring
  have hVzero : V ℓ = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hquot
  have hvalue : V ℓ = (ℓ : ZMod r) := by
    rcases (sq_eq_one_iff.mp hx2) with hx | hx
    · have hrecOne : ∀ n : ℕ, V (n+2) = 2*V (n+1)-V n := by
        intro n
        simpa [hx] using hVrec n
      exact lucas_at_one V hV0 hV1 hrecOne ℓ
    · have hrecNeg : ∀ n : ℕ, V (n+2) = -2*V (n+1)-V n := by
        intro n
        simpa [hx] using hVrec n
      rw [lucas_at_neg_one V hV0 hV1 hrecNeg ℓ, if_pos hℓodd]
  have hℓzero : (ℓ : ZMod r) = 0 := by rw [← hvalue, hVzero]
  have hrdvd : r ∣ ℓ := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff ℓ r).1 hℓzero
  rcases (Nat.dvd_prime hℓ).mp hrdvd with h | h
  · exact (hr.ne_one h).elim
  · exact h

/-- If one quotient factor divides the preceding cumulative Pell
coordinate, no prime except the index can also divide the next quotient. -/
theorem adjacent_quotient_common_prime
    {r ℓ : ℕ} (hr : r.Prime) (hℓ : ℓ.Prime) (hℓodd : Odd ℓ)
    {D x y z q : ℤ} (hpell : x^2 - D*y^2 = 1)
    (U : ℕ → ℤ) (h0 : U 0 = 0) (h1 : U 1 = 1)
    (hrec : ∀ n : ℕ, U (n+2) = 2*x*U (n+1)-U n)
    (hstage : y = z*q) (hprev : (r : ℤ) ∣ q)
    (hnext : (r : ℤ) ∣ U ℓ) : r = ℓ := by
  apply common_prime_adjacent_quotients hr hℓ hℓodd hpell U h0 h1 hrec
  · rw [hstage]
    exact dvd_mul_of_dvd_right hprev z
  · exact hnext

/-- If `p^2` does not divide `N` and `N>p`, then `N` has a prime
divisor other than `p`. -/
theorem exists_prime_factor_ne_of_gt_not_sq
    {p N : ℕ} (hp : p.Prime) (hgt : p < N) (hsq : ¬ p^2 ∣ N) :
    ∃ r : ℕ, r.Prime ∧ r ∣ N ∧ r ≠ p := by
  have hp2 : 2 ≤ p := hp.two_le
  obtain ⟨r, hr, hrN⟩ := Nat.exists_prime_and_dvd (show N ≠ 1 by omega)
  by_cases hrp : r = p
  · subst r
    let q := N / p
    have hmul : q * p = N := Nat.div_mul_cancel hrN
    have hNpos : 0 < N := by omega
    have hqpos : 0 < q := by
      dsimp [q]
      exact Nat.div_pos (Nat.le_of_dvd hNpos hrN) hp.pos
    have hqne : q ≠ 1 := by
      intro h
      rw [h] at hmul
      simp at hmul
      omega
    have hqgt : 1 < q := by omega
    obtain ⟨s, hs, hsQ⟩ := Nat.exists_prime_and_dvd (show q ≠ 1 by omega)
    have hsN : s ∣ N := by rw [← hmul]; exact dvd_mul_of_dvd_left hsQ p
    by_cases hsp : s = p
    · subst s
      have hpq : p ∣ q := hsQ
      have hsqN : p^2 ∣ N := by
        rw [← hmul, pow_two]
        exact Nat.mul_dvd_mul_right hpq p
      exact (hsq hsqN).elim
    · exact ⟨s, hs, hsN, hsp⟩
  · exact ⟨r, hr, hrN, hrp⟩

/-- If an odd prime divides the Pell y-coordinate, the Pell equation
lifts `x ≡ ±1 (mod p)` to one of the two congruences modulo `p²`. -/
theorem pell_x_eq_pm_one_mod_sq
    {p : ℕ} (hp : p.Prime) (hodd : Odd p)
    {D x y : ℤ} (hpell : x^2 - D*y^2 = 1)
    (hyr : (p : ℤ) ∣ y) :
    ((p^2 : ℕ) : ℤ) ∣ x-1 ∨ ((p^2 : ℕ) : ℤ) ∣ x+1 := by
  let P : ℤ := p
  have hPpos : 0 < P := by dsimp [P]; exact_mod_cast hp.pos
  have hPne : P ≠ 0 := hPpos.ne'
  obtain ⟨t, ht⟩ := hyr
  have hprodSq : P^2 ∣ (x-1)*(x+1) := by
    have hfac : (x-1)*(x+1) = D*y^2 := by nlinarith [hpell]
    rw [hfac, ht]
    refine ⟨D*t^2, ?_⟩
    ring
  have hprod : P ∣ (x-1)*(x+1) := by
    apply dvd_trans ?_ hprodSq
    refine ⟨P, ?_⟩
    ring
  have hsplit : P ∣ x-1 ∨ P ∣ x+1 := by
    have hleft : ((p^0 : ℕ) : ℤ) ∣ x-1 := by simp
    have hright : ((p^0 : ℕ) : ℤ) ∣ x+1 := by simp
    have hlarge : ((p^(0+0+1) : ℕ) : ℤ) ∣ (x-1)*(x+1) := by simpa [P] using hprod
    simpa [P] using Int.succ_dvd_or_succ_dvd_of_succ_sum_dvd_mul hp hleft hright hlarge
  have hpNe2 : p ≠ 2 := by
    intro he
    subst p
    norm_num at hodd
  have hpNotTwo : ¬ P ∣ (2 : ℤ) := by
    intro h
    have hle := Int.le_of_dvd (by norm_num : (0:ℤ) < 2) h
    change (p : ℤ) ≤ 2 at hle
    have hleNat : p ≤ 2 := by exact_mod_cast hle
    have hp2 := hp.two_le
    exact hpNe2 (by omega)
  have hnotBoth : ¬ (P ∣ x-1 ∧ P ∣ x+1) := by
    rintro ⟨ha, hb⟩
    apply hpNotTwo
    obtain ⟨a, ha⟩ := ha
    obtain ⟨b, hb⟩ := hb
    refine ⟨b-a, ?_⟩
    linear_combination hb - ha
  rcases hsplit with h | h
  · have hpPowOne : ((p^1 : ℕ) : ℤ) ∣ x-1 := by simpa [P] using h
    have hpPowZero : ((p^0 : ℕ) : ℤ) ∣ x+1 := by simp
    have hpSq : ((p^2 : ℕ) : ℤ) ∣ (x-1)*(x+1) := by simpa [P] using hprodSq
    have h2raw := Int.succ_dvd_or_succ_dvd_of_succ_sum_dvd_mul
      (k := 1) (l := 0) hp hpPowOne hpPowZero (by simpa using hpSq)
    have h2 : P^2 ∣ x-1 ∨ P ∣ x+1 := by simpa [P] using h2raw
    rcases h2 with h2 | h2
    · left; simpa [P] using h2
    · exact False.elim (hnotBoth ⟨h, h2⟩)
  · have hpPowZero : ((p^0 : ℕ) : ℤ) ∣ x-1 := by simp
    have hpPowOne : ((p^1 : ℕ) : ℤ) ∣ x+1 := by simpa [P] using h
    have hpSq : ((p^2 : ℕ) : ℤ) ∣ (x-1)*(x+1) := by simpa [P] using hprodSq
    have h2raw := Int.succ_dvd_or_succ_dvd_of_succ_sum_dvd_mul
      (k := 0) (l := 1) hp hpPowZero hpPowOne (by simpa using hpSq)
    have h2 : P ∣ x-1 ∨ P^2 ∣ x+1 := by simpa [P] using h2raw
    rcases h2 with h2 | h2
    · exact False.elim (hnotBoth ⟨h2, h⟩)
    · right; simpa [P] using h2

/-- An odd prime index at a Pell point with `x ≡ ±1 (mod p²)` has a
non-index prime divisor. This supplies the new prime needed at prime-power
levels `a ≥ 2`; it imposes no unramified-prime condition on the Pell
coefficient. -/
theorem exists_nonindex_prime_factor
    {p : ℕ} (hp : p.Prime) (hodd : Odd p)
    {x : ℤ} (U : ℕ → ℤ) (h0 : U 0 = 0) (h1 : U 1 = 1)
    (hrec : ∀ n : ℕ, U (n+2) = 2*x*U (n+1)-U n)
    (hcong : ((p^2 : ℕ) : ℤ) ∣ x-1 ∨ ((p^2 : ℕ) : ℤ) ∣ x+1)
    (hgt : (p : ℤ) < U p) :
    ∃ r : ℕ, r.Prime ∧ (r : ℤ) ∣ U p ∧ r ≠ p := by
  have hp2 : 0 < p^2 := pow_pos hp.pos _
  let M := p^2
  let V : ℕ → ZMod M := fun n => (U n : ZMod M)
  have hV0 : V 0 = 0 := by simp [V, h0]
  have hV1 : V 1 = 1 := by simp [V, h1]
  have hVrec : ∀ n : ℕ, V (n+2) = 2*(x : ZMod M)*V (n+1)-V n := by
    intro n
    change (U (n+2) : ZMod M) = _
    rw [hrec n]
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
    ring
  have hxmod : (x : ZMod M) = 1 ∨ (x : ZMod M) = -1 := by
    rcases hcong with h | h
    · left
      have hd : (M : ℤ) ∣ x-1 := by simpa [M] using h
      have hz : ((x-1 : ℤ) : ZMod M) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hd
      exact sub_eq_zero.mp (by simpa only [Int.cast_sub, Int.cast_one] using hz)
    · right
      have hd : (M : ℤ) ∣ x+1 := by simpa [M] using h
      have hz : ((x+1 : ℤ) : ZMod M) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hd
      have hz' : (x : ZMod M) + 1 = 0 := by
        simpa only [Int.cast_add, Int.cast_one] using hz
      linear_combination hz'
  have hvalue : V p = (p : ZMod M) := by
    rcases hxmod with hx | hx
    · have hrecOne : ∀ n : ℕ, V (n+2) = 2*V (n+1)-V n := by
        intro n
        simpa [hx] using hVrec n
      exact lucas_at_one V hV0 hV1 hrecOne p
    · have hrecNeg : ∀ n : ℕ, V (n+2) = -2*V (n+1)-V n := by
        intro n
        simpa [hx] using hVrec n
      rw [lucas_at_neg_one V hV0 hV1 hrecNeg p, if_pos hodd]
  have hpCastNeZero : (p : ZMod M) ≠ 0 := by
    intro hz
    have hdiv : M ∣ p := (ZMod.natCast_eq_zero_iff p M).mp hz
    have hle := Nat.le_of_dvd hp.pos hdiv
    dsimp [M] at hle
    nlinarith [hp.two_le]
  have hUmodNeZero : (U p : ZMod M) ≠ 0 := by
    change V p ≠ 0
    rw [hvalue]
    exact hpCastNeZero
  have hUpos : 0 < U p := by omega
  have hNgt : p < (U p).toNat := by omega
  have hNcast : ((U p).toNat : ℤ) = U p := Int.toNat_of_nonneg (by omega)
  have hNnotSq : ¬ p^2 ∣ (U p).toNat := by
    intro hdiv
    have hdivZ : ((p^2 : ℕ) : ℤ) ∣ U p := by
      rw [← hNcast]
      exact_mod_cast hdiv
    have hz : (U p : ZMod M) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (by simpa [M] using hdivZ)
    exact hUmodNeZero hz
  obtain ⟨r, hr, hdivN, hrp⟩ := exists_prime_factor_ne_of_gt_not_sq hp hNgt hNnotSq
  have hdivZ : (r : ℤ) ∣ U p := by
    rw [← hNcast]
    exact_mod_cast hdivN
  exact ⟨r, hr, hdivZ, hrp⟩

/-- A prime divisor of the next odd-prime quotient can always be chosen
outside the preceding quotient. If the index prime already divides the
previous quotient, the Pell equation forces the next coefficient to have a
prime factor other than the index; otherwise any non-index factor works, and
if the chosen factor is the index it is automatically fresh. -/
theorem exists_fresh_prime_factor_adjacent_quotients
    {p : ℕ} (hp : p.Prime) (hodd : Odd p)
    {D x y z q : ℤ} (hpell : x^2 - D*y^2 = 1)
    (U : ℕ → ℤ) (h0 : U 0 = 0) (h1 : U 1 = 1)
    (hrec : ∀ n : ℕ, U (n+2) = 2*x*U (n+1)-U n)
    (hstage : y = z*q) (hgt : (p : ℤ) < U p) :
    ∃ r : ℕ, r.Prime ∧ (r : ℤ) ∣ U p ∧ ¬ (r : ℤ) ∣ q := by
  by_cases hpq : (p : ℤ) ∣ q
  · have hpy : (p : ℤ) ∣ y := by
      rw [hstage]
      exact dvd_mul_of_dvd_right hpq z
    obtain ⟨r, hr, hdiv, hrne⟩ := exists_nonindex_prime_factor hp hodd U h0 h1 hrec
      (pell_x_eq_pm_one_mod_sq hp hodd hpell hpy) hgt
    have hfresh : ¬ (r : ℤ) ∣ q := by
      intro hrq
      have heq := adjacent_quotient_common_prime hr hp hodd hpell U h0 h1 hrec
        hstage hrq hdiv
      exact hrne heq
    exact ⟨r, hr, hdiv, hfresh⟩
  · have hpge2 : 2 ≤ p := hp.two_le
    have hUpos : 0 < U p := by omega
    have hNgt : p < (U p).toNat := by omega
    have hNcast : ((U p).toNat : ℤ) = U p := Int.toNat_of_nonneg (by omega)
    obtain ⟨r, hr, hrN⟩ := Nat.exists_prime_and_dvd (show (U p).toNat ≠ 1 by omega)
    have hdiv : (r : ℤ) ∣ U p := by
      rw [← hNcast]
      exact_mod_cast hrN
    by_cases hrp : r = p
    · subst r
      have hpnot : ¬ (p : ℤ) ∣ q := by
        intro hd
        exact hpq hd
      exact ⟨p, hp, hdiv, hpnot⟩
    · have hfresh : ¬ (r : ℤ) ∣ q := by
        intro hrq
        have heq := adjacent_quotient_common_prime hr hp hodd hpell U h0 h1 hrec
          hstage hrq hdiv
        exact hrp heq
      exact ⟨r, hr, hdiv, hfresh⟩

end NonprimePellPrimePower
end


section
/-!
# Prime-power bounds for odd Pell indices

Lechoslaw Ratajczak posed OEIS A349093; @JeremyDevs formalized its registered
statement, and @perturbedmuffin established the accepted critical-prime
criterion used by the parent reduction. The Pell development in Mathlib is due
to Michael Geißer and Michael Stoll; Aaron Anderson formalized the squarefree
decomposition used by the surrounding reduction. The Lucas quotient and
prime-power bridge here are formalized by @follperson with OpenAI Codex, using
Mathlib. OpenAI Codex used gpt-6.2-astra with gpt-6-luna collaborators. Parent reduction:
https://github.com/lefttosolve2/open-math-agents/pull/133326.
-/

namespace NonprimePellPrimePower

/-- For every odd prime power in an admissible Pell index, a fresh prime
factor of the last Lucas quotient yields the projective-order bound. -/
theorem pell_prime_power_factor_bound {D : ℤ} (v : Pell.Solution₁ D)
    (hx : 1 < v.x) (hy : 0 < v.y) {p a : ℕ}
    (hp : p.Prime) (hodd : Odd p) :
    ∃ r : ℕ, r.Prime ∧ r ∣ (v^(p^(a+1))).y.toNat ∧ p^(a+1) ≤ r+1 := by
  obtain ⟨U, U0, U1, Urec⟩ := NonprimePell.lucas_sequence_exists v.x
  let w := v^(p^a)
  obtain ⟨V, V0, V1, Vrec⟩ := NonprimePell.lucas_sequence_exists w.x
  have hvx : 0 < v.x := by omega
  have hwxpos : 0 < w.x := by
    dsimp [w]
    exact Pell.Solution₁.x_pow_pos hvx _
  have hwpowpos : 0 < p^a := pow_pos hp.pos _
  have hwyp : 0 < w.y := by
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hwpowpos.ne'
    dsimp [w]
    rw [hj]
    exact Pell.Solution₁.y_pow_succ_pos hvx hy j
  have hDpos : 0 < D := by nlinarith [v.prop, sq_pos_of_pos hy]
  have hwxge2 : 2 ≤ w.x := by
    have hDy : 0 < D*w.y^2 := mul_pos hDpos (sq_pos_of_pos hwyp)
    nlinarith [w.prop]
  have hgt : (p : ℤ) < V p :=
    NonprimePellPrimePower.lucas_growth_strict w.x (by omega) V V0 V1 Vrec hp.two_le
  have hstage : w.y = v.y * U (p^a) := by
    dsimp [w]
    exact NonprimePell.pell_y_eq_mul v U U0 U1 Urec (p^a)
  obtain ⟨r, hr, hdiv, hfresh⟩ :=
    NonprimePellPrimePower.exists_fresh_prime_factor_adjacent_quotients
      hp hodd w.prop V V0 V1 Vrec hstage hgt
  have hresult := NonprimePell.prime_power_from_fresh_factor v (by omega) hy hr hp
    U V U0 U1 Urec V0 V1 Vrec hdiv hfresh
  exact ⟨r, hr, hresult.1, hresult.2⟩

/-- Every odd prime power dividing the Pell exponent of an admissible
counterexample is at most half the nonprime cutoff, up to one. -/
theorem pell_prime_power_index_bound
    {m D k s p a : ℕ} {u : Pell.Solution₁ (D : ℤ)}
    (hu : Pell.IsFundamental u) (hm : 201 < m) (hk : 0 < k) (hodd : Odd k)
    (hD : D ∣ OMA.S_oeis_a349093.P m)
    (hy : (u^k).y.toNat = 2*s)
    (hs : s^2 ∣ OMA.S_oeis_a349093.P m / D)
    (hp : p.Prime) (hd : p^a ∣ k) : 2*p^a ≤ m+2 := by
  apply NonprimePell.prime_power_index_bound
    (fun D v hx hy p a hp hodd => pell_prime_power_factor_bound v hx hy hp hodd)
    hu hm hk hodd hD hy hs hp hd

end NonprimePellPrimePower
end

namespace NonprimePellPrimePower

/-- The admissible odd exponent divides a single explicit integer depending only on the cutoff. -/
theorem pell_index_dvd_lcm
    {m D k s : ℕ} {u : Pell.Solution₁ (D : ℤ)}
    (hu : Pell.IsFundamental u) (hm : 201 < m) (hk : 0 < k) (hodd : Odd k)
    (hD : D ∣ OMA.S_oeis_a349093.P m) (hy : (u^k).y.toNat = 2*s)
    (hs : s^2 ∣ OMA.S_oeis_a349093.P m / D) :
    k ∣ (Finset.Icc 1 ((m+2)/2)).lcm id := by
  refine (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr (fun p a hp hd => ?_)
  have bound := pell_prime_power_index_bound hu hm hk hodd hD hy hs hp hd
  have pos : 0 < p^a := pow_pos hp.pos _
  exact Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨pos, by omega⟩ : p^a ∈ Finset.Icc 1 ((m+2)/2))

end NonprimePellPrimePower
