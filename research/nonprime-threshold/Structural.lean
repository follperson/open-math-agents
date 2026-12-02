import Mathlib

/-!
# A cutoff for consecutive critical prime powers in OEIS A349093

Lechoslaw Ratajczak proposed the sequence and the conjecture that consecutive
inputs have different nonprime thresholds. @perturbedmuffin introduced the
critical-prime reduction and distinguished the case m > 201. @follperson
with OpenAI Codex contributed the following cutoff and Lean certificates.

For every m > 201 and distinct prime divisors p,q of m, suppose the critical
powers p^v_p((m-1)!) and q^v_q((m-1)!) divide n and n+1, with n positive.
Then n+1 > 10^32. Two terms of Legendre's formula leave 14 unordered
possibilities. In both orientations their first positive CRT solution
already exceeds the cutoff. This covers a bounded part of H3; the
unrestricted conjecture remains open.

OEIS: https://oeis.org/A349093
Registered reduction: https://github.com/lefttosolve2/open-math-agents/pull/133326
-/

namespace NonprimeThreshold

/-- The first Legendre term, without evaluating a factorial. -/
theorem div_le_factorial_factorization {n p : ℕ} (hp : p.Prime) :
    n / p ≤ n.factorial.factorization p := by
  have h := Nat.factorization_le_factorization_of_dvd_right (a := p)
    (Nat.factorial_dvd_factorial (Nat.mul_div_le n p))
    (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)
  rw [Nat.factorization_factorial_mul hp] at h
  omega

/-- Two Legendre terms suffice for the bounded large-threshold obstruction. -/
theorem two_terms_le_factorial_factorization {n p : ℕ} (hp : p.Prime) :
    n / p + n / p ^ 2 ≤ n.factorial.factorization p := by
  have h := Nat.factorization_le_factorization_of_dvd_right (a := p)
    (Nat.factorial_dvd_factorial (Nat.mul_div_le n p))
    (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)
  rw [Nat.factorization_factorial_mul hp] at h
  have hfirst := div_le_factorial_factorization (n := n / p) hp
  rw [Nat.div_div_eq_div_mul, ← pow_two] at hfirst
  omega

/-- A supplied least positive CRT residue gives a lower bound on every
nonnegative multiple of A immediately preceding a multiple of B. -/
theorem crt_lower (A B r : ℕ) (hc : B.Coprime A) (hr : r < B)
    (hcert : B ∣ A * r + 1) {n : ℕ} (ha : A ∣ n) (hb : B ∣ n + 1) :
    A * r ≤ n := by
  obtain ⟨x, rfl⟩ := ha
  have hs : Nat.ModEq B (A * x + 1) (A * r + 1) :=
    (Nat.modEq_zero_iff_dvd.mpr hb).trans (Nat.modEq_zero_iff_dvd.mpr hcert).symm
  have he := Nat.ModEq.cancel_left_of_coprime hc
    (Nat.ModEq.add_right_cancel' 1 hs)
  have hrem : x % B = r := by simpa only [Nat.ModEq, Nat.mod_eq_of_lt hr] using he
  exact Nat.mul_le_mul_left A (hrem ▸ Nat.mod_le x B)

/-- Adapted from @perturbedmuffin's accepted threshold bound. -/
theorem threshold_bounds {m p q bound : ℕ} (hm : 0 < m) (hp : p.Prime)
    (hpq : p * q ∣ m) (hpow : p ^ (m - 1).factorial.factorization p ≤ bound) :
    q ≤ Nat.log 2 bound + 1 ∧ m ≤ p * (Nat.log p bound + 1) := by
  have hlog := (div_le_factorial_factorization (n := m - 1) hp).trans
    (Nat.le_log_of_pow_le hp.one_lt hpow)
  have hdiv : (m - 1) / p < Nat.log p bound + 1 := Nat.lt_succ_of_le hlog
  have hlt := (Nat.div_lt_iff_lt_mul hp.pos).mp hdiv
  have hmul : m ≤ p * (Nat.log p bound + 1) := by
    rw [Nat.mul_comm] at hlt
    omega
  have hq : q ≤ Nat.log p bound + 1 :=
    Nat.le_of_mul_le_mul_left ((Nat.le_of_dvd hm hpq).trans hmul) hp.pos
  exact ⟨hq.trans (Nat.add_le_add_right (Nat.log_anti_left Nat.one_lt_two hp.two_le) 1), hmul⟩

end NonprimeThreshold

namespace NonprimeThreshold
private def primes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107]
private def rows : List (ℕ × ℕ × ℕ) := [(231,7,11),(238,7,17),(203,7,29),(217,7,31),(286,11,13),(209,11,19),(253,11,23),(319,11,29),(221,13,17),(247,13,19),(299,13,23),(323,17,19),(391,17,23),(437,19,23)]
private theorem prime_index (p : Fin 108) (hp : p.val.Prime) :
    ∃ i : Fin 28, p.val = primes[i.val]! := by
  have h : ∀ p : Fin 108, p.val.Prime → ∃ i : Fin 28, p.val = primes[i.val]! := by decide +kernel
  exact h p hp
private theorem arithmetic_bound (p : Fin 108) :
    p.val * (Nat.log p.val (10^32) + 1) ≤ 1712 := by
  have h : ∀ p : Fin 108, p.val * (Nat.log p.val (10^32) + 1) ≤ 1712 := by decide +kernel
  exact h p
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem classify : ∀ i j : Fin 28,
    ∀ h : Fin (1712 / (primes[i.val]! * primes[j.val]!) + 1),
    let p := primes[i.val]!
    let q := primes[j.val]!
    let m := p*q*h.val
    p < q → 201 < m →
    (m-1)/p+(m-1)/p^2 ≤ Nat.log p (10^32) →
    (m-1)/q+(m-1)/q^2 ≤ Nat.log q (10^32) →
    (m,p,q) ∈ rows := by decide +kernel
private theorem exclude_0_0 {n : ℕ} (hn : n ≤ 10^32)
    (ha : 2651730845859653471779023381601 ∣ n) (hb : 7400249944258160101211 ∣ n+1) : False := by
  have hc : Nat.Coprime 7400249944258160101211 2651730845859653471779023381601 := by decide +kernel
  have hr : 5846923441944617504997 < 7400249944258160101211 := by decide +kernel
  have hcert : 7400249944258160101211 ∣ 2651730845859653471779023381601 * 5846923441944617504997 + 1 := by decide +kernel
  have hlo := crt_lower 2651730845859653471779023381601 7400249944258160101211 5846923441944617504997 hc hr hcert ha hb
  exact (Nat.not_le_of_gt (by decide +kernel : 10^32 < 2651730845859653471779023381601 * 5846923441944617504997)) (hlo.trans hn)
private theorem exclude_0_1 {n : ℕ} (hn : n ≤ 10^32)
    (ha : 7400249944258160101211 ∣ n) (hb : 2651730845859653471779023381601 ∣ n+1) : False := by
  have hc : Nat.Coprime 2651730845859653471779023381601 7400249944258160101211 := by decide +kernel
  have hr : 556603335144380430238478267183 < 2651730845859653471779023381601 := by decide +kernel
  have hcert : 2651730845859653471779023381601 ∣ 7400249944258160101211 * 556603335144380430238478267183 + 1 := by decide +kernel
  have hlo := crt_lower 7400249944258160101211 2651730845859653471779023381601 556603335144380430238478267183 hc hr hcert ha hb
  exact (Nat.not_le_of_gt (by decide +kernel : 10^32 < 7400249944258160101211 * 556603335144380430238478267183)) (hlo.trans hn)
private theorem exclude_1_0 {n : ℕ} (hn : n ≤ 10^32)
    (ha : 18562115921017574302453163671207 ∣ n) (hb : 9904578032905937 ∣ n+1) : False := by
  have hc : Nat.Coprime 9904578032905937 18562115921017574302453163671207 := by decide +kernel
  have hr : 7962333753194341 < 9904578032905937 := by decide +kernel
  have hcert : 9904578032905937 ∣ 18562115921017574302453163671207 * 7962333753194341 + 1 := by decide +kernel
  have hlo := crt_lower 18562115921017574302453163671207 9904578032905937 7962333753194341 hc hr hcert ha hb
  exact (Nat.not_le_of_gt (by decide +kernel : 10^32 < 18562115921017574302453163671207 * 7962333753194341)) (hlo.trans hn)
private theorem exclude_1_1 {n : ℕ} (hn : n ≤ 10^32)
    (ha : 9904578032905937 ∣ n) (hb : 18562115921017574302453163671207 ∣ n+1) : False := by
  have hc : Nat.Coprime 18562115921017574302453163671207 9904578032905937 := by decide +kernel
  have hr : 3639949460457980073387802202883 < 18562115921017574302453163671207 := by decide +kernel
  have hcert : 18562115921017574302453163671207 ∣ 9904578032905937 * 3639949460457980073387802202883 + 1 := by decide +kernel
  have hlo := crt_lower 9904578032905937 18562115921017574302453163671207 3639949460457980073387802202883 hc hr hcert ha hb
  exact (Nat.not_le_of_gt (by decide +kernel : 10^32 < 9904578032905937 * 3639949460457980073387802202883)) (hlo.trans hn)
private theorem exclude_2_0 {n : ℕ} (hn : n ≤ 10^32)
    (ha : 1104427674243920646305299201 ∣ n) (hb : 594823321 ∣ n+1) : False := by
  have hc : Nat.Coprime 594823321 1104427674243920646305299201 := by decide +kernel
  have hr : 186625097 < 594823321 := by decide +kernel
  have hcert : 594823321 ∣ 1104427674243920646305299201 * 186625097 + 1 := by decide +kernel
  have hlo := crt_lower 1104427674243920646305299201 594823321 186625097 hc hr hcert ha hb
  exact (Nat.not_le_of_gt (by decide +kernel : 10^32 < 1104427674243920646305299201 * 186625097)) (hlo.trans hn)
private theorem exclude_2_1 {n : ℕ} (hn : n ≤ 10^32)
    (ha : 594823321 ∣ n) (hb : 1104427674243920646305299201 ∣ n+1) : False := by
  have hc : Nat.Coprime 1104427674243920646305299201 594823321 := by decide +kernel
  have hr : 757914828229841631610733863 < 1104427674243920646305299201 := by decide +kernel
  have hcert : 1104427674243920646305299201 ∣ 594823321 * 757914828229841631610733863 + 1 := by decide +kernel
  have hlo := crt_lower 594823321 1104427674243920646305299201 757914828229841631610733863 hc hr hcert ha hb
  exact (Nat.not_le_of_gt (by decide +kernel : 10^32 < 594823321 * 757914828229841631610733863)) (hlo.trans hn)
private theorem exclude_3_0 {n : ℕ} (hn : n ≤ 10^32)
    (ha : 54116956037952111668959660849 ∣ n) (hb : 887503681 ∣ n+1) : False := by
  have hc : Nat.Coprime 887503681 54116956037952111668959660849 := by decide +kernel
  have hr : 741803692 < 887503681 := by decide +kernel
  have hcert : 887503681 ∣ 54116956037952111668959660849 * 741803692 + 1 := by decide +kernel
  have hlo := crt_lower 54116956037952111668959660849 887503681 741803692 hc hr hcert ha hb
  exact (Nat.not_le_of_gt (by decide +kernel : 10^32 < 54116956037952111668959660849 * 741803692)) (hlo.trans hn)
private theorem exclude_3_1 {n : ℕ} (hn : n ≤ 10^32)
    (ha : 887503681 ∣ n) (hb : 54116956037952111668959660849 ∣ n+1) : False := by
  have hc : Nat.Coprime 54116956037952111668959660849 887503681 := by decide +kernel
  have hr : 8884289798729416484182665860 < 54116956037952111668959660849 := by decide +kernel
  have hcert : 54116956037952111668959660849 ∣ 887503681 * 8884289798729416484182665860 + 1 := by decide +kernel
  have hlo := crt_lower 887503681 54116956037952111668959660849 8884289798729416484182665860 hc hr hcert ha hb
  exact (Nat.not_le_of_gt (by decide +kernel : 10^32 < 887503681 * 8884289798729416484182665860)) (hlo.trans hn)
private theorem exclude_4_0 {n : ℕ} (hn : n ≤ 10^32)
    (ha : 13109994191499930367061460371 ∣ n) (hb : 3211838877954855105157369 ∣ n+1) : False := by
  have hc : Nat.Coprime 3211838877954855105157369 13109994191499930367061460371 := by decide +kernel
  have hr : 121078090840071828112538 < 3211838877954855105157369 := by decide +kernel
  have hcert : 3211838877954855105157369 ∣ 13109994191499930367061460371 * 121078090840071828112538 + 1 := by decide +kernel
  have hlo := crt_lower 13109994191499930367061460371 3211838877954855105157369 121078090840071828112538 hc hr hcert ha hb
  exact (Nat.not_le_of_gt (by decide +kernel : 10^32 < 13109994191499930367061460371 * 121078090840071828112538)) (hlo.trans hn)
private theorem exclude_4_1 {n : ℕ} (hn : n ≤ 10^32)
    (ha : 3211838877954855105157369 ∣ n) (hb : 13109994191499930367061460371 ∣ n+1) : False := by
  have hc : Nat.Coprime 13109994191499930367061460371 3211838877954855105157369 := by decide +kernel
  have hr : 12615781023297053350737086700 < 13109994191499930367061460371 := by decide +kernel
  have hcert : 13109994191499930367061460371 ∣ 3211838877954855105157369 * 12615781023297053350737086700 + 1 := by decide +kernel
  have hlo := crt_lower 3211838877954855105157369 13109994191499930367061460371 12615781023297053350737086700 hc hr hcert ha hb
  exact (Nat.not_le_of_gt (by decide +kernel : 10^32 < 3211838877954855105157369 * 12615781023297053350737086700)) (hlo.trans hn)
private theorem exclude_5_0 {n : ℕ} (hn : n ≤ 10^32)
    (ha : 61159090448414546291 ∣ n) (hb : 6131066257801 ∣ n+1) : False := by
  have hc : Nat.Coprime 6131066257801 61159090448414546291 := by decide +kernel
  have hr : 3209203535515 < 6131066257801 := by decide +kernel
  have hcert : 6131066257801 ∣ 61159090448414546291 * 3209203535515 + 1 := by decide +kernel
  have hlo := crt_lower 61159090448414546291 6131066257801 3209203535515 hc hr hcert ha hb
  exact (Nat.not_le_of_gt (by decide +kernel : 10^32 < 61159090448414546291 * 3209203535515)) (hlo.trans hn)
private theorem exclude_5_1 {n : ℕ} (hn : n ≤ 10^32)
    (ha : 6131066257801 ∣ n) (hb : 61159090448414546291 ∣ n+1) : False := by
  have hc : Nat.Coprime 61159090448414546291 6131066257801 := by decide +kernel
  have hr : 29146392975735536225 < 61159090448414546291 := by decide +kernel
  have hcert : 61159090448414546291 ∣ 6131066257801 * 29146392975735536225 + 1 := by decide +kernel
  have hlo := crt_lower 6131066257801 61159090448414546291 29146392975735536225 hc hr hcert ha hb
  exact (Nat.not_le_of_gt (by decide +kernel : 10^32 < 6131066257801 * 29146392975735536225)) (hlo.trans hn)
private theorem exclude_6_0 {n : ℕ} (hn : n ≤ 10^32)
    (ha : 9849732675807611094711841 ∣ n) (hb : 41426511213649 ∣ n+1) : False := by
  have hc : Nat.Coprime 41426511213649 9849732675807611094711841 := by decide +kernel
  have hr : 39296991100346 < 41426511213649 := by decide +kernel
  have hcert : 41426511213649 ∣ 9849732675807611094711841 * 39296991100346 + 1 := by decide +kernel
  have hlo := crt_lower 9849732675807611094711841 41426511213649 39296991100346 hc hr hcert ha hb
  exact (Nat.not_le_of_gt (by decide +kernel : 10^32 < 9849732675807611094711841 * 39296991100346)) (hlo.trans hn)
private theorem exclude_6_1 {n : ℕ} (hn : n ≤ 10^32)
    (ha : 41426511213649 ∣ n) (hb : 9849732675807611094711841 ∣ n+1) : False := by
  have hc : Nat.Coprime 9849732675807611094711841 41426511213649 := by decide +kernel
  have hr : 506323202927097562313878 < 9849732675807611094711841 := by decide +kernel
  have hcert : 9849732675807611094711841 ∣ 41426511213649 * 506323202927097562313878 + 1 := by decide +kernel
  have hlo := crt_lower 41426511213649 9849732675807611094711841 506323202927097562313878 hc hr hcert ha hb
  exact (Nat.not_le_of_gt (by decide +kernel : 10^32 < 41426511213649 * 506323202927097562313878)) (hlo.trans hn)
private theorem exclude_7_0 {n : ℕ} (hn : n ≤ 10^32)
    (ha : 17449402268886407318558803753801 ∣ n) (hb : 420707233300201 ∣ n+1) : False := by
  have hc : Nat.Coprime 420707233300201 17449402268886407318558803753801 := by decide +kernel
  have hr : 68892715086212 < 420707233300201 := by decide +kernel
  have hcert : 420707233300201 ∣ 17449402268886407318558803753801 * 68892715086212 + 1 := by decide +kernel
  have hlo := crt_lower 17449402268886407318558803753801 420707233300201 68892715086212 hc hr hcert ha hb
  exact (Nat.not_le_of_gt (by decide +kernel : 10^32 < 17449402268886407318558803753801 * 68892715086212)) (hlo.trans hn)
private theorem exclude_7_1 {n : ℕ} (hn : n ≤ 10^32)
    (ha : 420707233300201 ∣ n) (hb : 17449402268886407318558803753801 ∣ n+1) : False := by
  have hc : Nat.Coprime 17449402268886407318558803753801 420707233300201 := by decide +kernel
  have hr : 14591983608634154046863248804588 < 17449402268886407318558803753801 := by decide +kernel
  have hcert : 17449402268886407318558803753801 ∣ 420707233300201 * 14591983608634154046863248804588 + 1 := by decide +kernel
  have hlo := crt_lower 420707233300201 17449402268886407318558803753801 14591983608634154046863248804588 hc hr hcert ha hb
  exact (Nat.not_le_of_gt (by decide +kernel : 10^32 < 420707233300201 * 14591983608634154046863248804588)) (hlo.trans hn)
private theorem exclude_8_0 {n : ℕ} (hn : n ≤ 10^32)
    (ha : 8650415919381337933 ∣ n) (hb : 582622237229761 ∣ n+1) : False := by
  have hc : Nat.Coprime 582622237229761 8650415919381337933 := by decide +kernel
  have hr : 89107377348365 < 582622237229761 := by decide +kernel
  have hcert : 582622237229761 ∣ 8650415919381337933 * 89107377348365 + 1 := by decide +kernel
  have hlo := crt_lower 8650415919381337933 582622237229761 89107377348365 hc hr hcert ha hb
  exact (Nat.not_le_of_gt (by decide +kernel : 10^32 < 8650415919381337933 * 89107377348365)) (hlo.trans hn)
private theorem exclude_8_1 {n : ℕ} (hn : n ≤ 10^32)
    (ha : 582622237229761 ∣ n) (hb : 8650415919381337933 ∣ n+1) : False := by
  have hc : Nat.Coprime 8650415919381337933 582622237229761 := by decide +kernel
  have hr : 7327404495695083747 < 8650415919381337933 := by decide +kernel
  have hcert : 8650415919381337933 ∣ 582622237229761 * 7327404495695083747 + 1 := by decide +kernel
  have hlo := crt_lower 582622237229761 8650415919381337933 7327404495695083747 hc hr hcert ha hb
  exact (Nat.not_le_of_gt (by decide +kernel : 10^32 < 582622237229761 * 7327404495695083747)) (hlo.trans hn)
private theorem exclude_9_0 {n : ℕ} (hn : n ≤ 10^32)
    (ha : 1461920290375446110677 ∣ n) (hb : 2213314919066161 ∣ n+1) : False := by
  have hc : Nat.Coprime 2213314919066161 1461920290375446110677 := by decide +kernel
  have hr : 787502693616970 < 2213314919066161 := by decide +kernel
  have hcert : 2213314919066161 ∣ 1461920290375446110677 * 787502693616970 + 1 := by decide +kernel
  have hlo := crt_lower 1461920290375446110677 2213314919066161 787502693616970 hc hr hcert ha hb
  exact (Nat.not_le_of_gt (by decide +kernel : 10^32 < 1461920290375446110677 * 787502693616970)) (hlo.trans hn)
private theorem exclude_9_1 {n : ℕ} (hn : n ≤ 10^32)
    (ha : 2213314919066161 ∣ n) (hb : 1461920290375446110677 ∣ n+1) : False := by
  have hc : Nat.Coprime 1461920290375446110677 2213314919066161 := by decide +kernel
  have hr : 941765586403312084946 < 1461920290375446110677 := by decide +kernel
  have hcert : 1461920290375446110677 ∣ 2213314919066161 * 941765586403312084946 + 1 := by decide +kernel
  have hlo := crt_lower 2213314919066161 1461920290375446110677 941765586403312084946 hc hr hcert ha hb
  exact (Nat.not_le_of_gt (by decide +kernel : 10^32 < 2213314919066161 * 941765586403312084946)) (hlo.trans hn)
private theorem exclude_10_0 {n : ℕ} (hn : n ≤ 10^32)
    (ha : 41753905413413116367045797 ∣ n) (hb : 21914624432020321 ∣ n+1) : False := by
  have hc : Nat.Coprime 21914624432020321 41753905413413116367045797 := by decide +kernel
  have hr : 7058288953003771 < 21914624432020321 := by decide +kernel
  have hcert : 21914624432020321 ∣ 41753905413413116367045797 * 7058288953003771 + 1 := by decide +kernel
  have hlo := crt_lower 41753905413413116367045797 21914624432020321 7058288953003771 hc hr hcert ha hb
  exact (Nat.not_le_of_gt (by decide +kernel : 10^32 < 41753905413413116367045797 * 7058288953003771)) (hlo.trans hn)
private theorem exclude_10_1 {n : ℕ} (hn : n ≤ 10^32)
    (ha : 21914624432020321 ∣ n) (hb : 41753905413413116367045797 ∣ n+1) : False := by
  have hc : Nat.Coprime 41753905413413116367045797 21914624432020321 := by decide +kernel
  have hr : 28305756656017844231394269 < 41753905413413116367045797 := by decide +kernel
  have hcert : 41753905413413116367045797 ∣ 21914624432020321 * 28305756656017844231394269 + 1 := by decide +kernel
  have hlo := crt_lower 21914624432020321 41753905413413116367045797 28305756656017844231394269 hc hr hcert ha hb
  exact (Nat.not_le_of_gt (by decide +kernel : 10^32 < 21914624432020321 * 28305756656017844231394269)) (hlo.trans hn)
private theorem exclude_11_0 {n : ℕ} (hn : n ≤ 10^32)
    (ha : 239072435685151324847153 ∣ n) (hb : 288441413567621167681 ∣ n+1) : False := by
  have hc : Nat.Coprime 288441413567621167681 239072435685151324847153 := by decide +kernel
  have hr : 258396631998829926541 < 288441413567621167681 := by decide +kernel
  have hcert : 288441413567621167681 ∣ 239072435685151324847153 * 258396631998829926541 + 1 := by decide +kernel
  have hlo := crt_lower 239072435685151324847153 288441413567621167681 258396631998829926541 hc hr hcert ha hb
  exact (Nat.not_le_of_gt (by decide +kernel : 10^32 < 239072435685151324847153 * 258396631998829926541)) (hlo.trans hn)
private theorem exclude_11_1 {n : ℕ} (hn : n ≤ 10^32)
    (ha : 288441413567621167681 ∣ n) (hb : 239072435685151324847153 ∣ n+1) : False := by
  have hc : Nat.Coprime 239072435685151324847153 288441413567621167681 := by decide +kernel
  have hr : 24902384926065187154099 < 239072435685151324847153 := by decide +kernel
  have hcert : 239072435685151324847153 ∣ 288441413567621167681 * 24902384926065187154099 + 1 := by decide +kernel
  have hlo := crt_lower 288441413567621167681 239072435685151324847153 24902384926065187154099 hc hr hcert ha hb
  exact (Nat.not_le_of_gt (by decide +kernel : 10^32 < 288441413567621167681 * 24902384926065187154099)) (hlo.trans hn)
private theorem exclude_12_0 {n : ℕ} (hn : n ≤ 10^32)
    (ha : 19967568900859523802559065713 ∣ n) (hb : 6132610415680998648961 ∣ n+1) : False := by
  have hc : Nat.Coprime 6132610415680998648961 19967568900859523802559065713 := by decide +kernel
  have hr : 1783318557060795819696 < 6132610415680998648961 := by decide +kernel
  have hcert : 6132610415680998648961 ∣ 19967568900859523802559065713 * 1783318557060795819696 + 1 := by decide +kernel
  have hlo := crt_lower 19967568900859523802559065713 6132610415680998648961 1783318557060795819696 hc hr hcert ha hb
  exact (Nat.not_le_of_gt (by decide +kernel : 10^32 < 19967568900859523802559065713 * 1783318557060795819696)) (hlo.trans hn)
private theorem exclude_12_1 {n : ℕ} (hn : n ≤ 10^32)
    (ha : 6132610415680998648961 ∣ n) (hb : 19967568900859523802559065713 ∣ n+1) : False := by
  have hc : Nat.Coprime 19967568900859523802559065713 6132610415680998648961 := by decide +kernel
  have hr : 14161144923682969390338359104 < 19967568900859523802559065713 := by decide +kernel
  have hcert : 19967568900859523802559065713 ∣ 6132610415680998648961 * 14161144923682969390338359104 + 1 := by decide +kernel
  have hlo := crt_lower 6132610415680998648961 19967568900859523802559065713 14161144923682969390338359104 hc hr hcert ha hb
  exact (Nat.not_le_of_gt (by decide +kernel : 10^32 < 6132610415680998648961 * 14161144923682969390338359104)) (hlo.trans hn)
private theorem exclude_13_0 {n : ℕ} (hn : n ≤ 10^32)
    (ha : 257829627945307727248226067259 ∣ n) (hb : 3244150909895248285300369 ∣ n+1) : False := by
  have hc : Nat.Coprime 3244150909895248285300369 257829627945307727248226067259 := by decide +kernel
  have hr : 1117214834512598369969303 < 3244150909895248285300369 := by decide +kernel
  have hcert : 3244150909895248285300369 ∣ 257829627945307727248226067259 * 1117214834512598369969303 + 1 := by decide +kernel
  have hlo := crt_lower 257829627945307727248226067259 3244150909895248285300369 1117214834512598369969303 hc hr hcert ha hb
  exact (Nat.not_le_of_gt (by decide +kernel : 10^32 < 257829627945307727248226067259 * 1117214834512598369969303)) (hlo.trans hn)
private theorem exclude_13_1 {n : ℕ} (hn : n ≤ 10^32)
    (ha : 3244150909895248285300369 ∣ n) (hb : 257829627945307727248226067259 ∣ n+1) : False := by
  have hc : Nat.Coprime 257829627945307727248226067259 3244150909895248285300369 := by decide +kernel
  have hr : 169038726067483930261997246797 < 257829627945307727248226067259 := by decide +kernel
  have hcert : 257829627945307727248226067259 ∣ 3244150909895248285300369 * 169038726067483930261997246797 + 1 := by decide +kernel
  have hlo := crt_lower 3244150909895248285300369 257829627945307727248226067259 169038726067483930261997246797 hc hr hcert ha hb
  exact (Nat.not_le_of_gt (by decide +kernel : 10^32 < 3244150909895248285300369 * 169038726067483930261997246797)) (hlo.trans hn)

private theorem exclude_row {m p q n : ℕ} (hr : (m,p,q) ∈ rows) (hn : n ≤ 10^32)
    (ha : p^((m-1)/p+(m-1)/p^2) ∣ n)
    (hb : q^((m-1)/q+(m-1)/q^2) ∣ n+1) : False := by
  simp [rows, Prod.mk.injEq] at hr
  rcases hr with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13
  · rcases h0 with ⟨rfl, rfl, rfl⟩
    exact exclude_0_0 hn ha hb
  · rcases h1 with ⟨rfl, rfl, rfl⟩
    exact exclude_1_0 hn ha hb
  · rcases h2 with ⟨rfl, rfl, rfl⟩
    exact exclude_2_0 hn ha hb
  · rcases h3 with ⟨rfl, rfl, rfl⟩
    exact exclude_3_0 hn ha hb
  · rcases h4 with ⟨rfl, rfl, rfl⟩
    exact exclude_4_0 hn ha hb
  · rcases h5 with ⟨rfl, rfl, rfl⟩
    exact exclude_5_0 hn ha hb
  · rcases h6 with ⟨rfl, rfl, rfl⟩
    exact exclude_6_0 hn ha hb
  · rcases h7 with ⟨rfl, rfl, rfl⟩
    exact exclude_7_0 hn ha hb
  · rcases h8 with ⟨rfl, rfl, rfl⟩
    exact exclude_8_0 hn ha hb
  · rcases h9 with ⟨rfl, rfl, rfl⟩
    exact exclude_9_0 hn ha hb
  · rcases h10 with ⟨rfl, rfl, rfl⟩
    exact exclude_10_0 hn ha hb
  · rcases h11 with ⟨rfl, rfl, rfl⟩
    exact exclude_11_0 hn ha hb
  · rcases h12 with ⟨rfl, rfl, rfl⟩
    exact exclude_12_0 hn ha hb
  · rcases h13 with ⟨rfl, rfl, rfl⟩
    exact exclude_13_0 hn ha hb

private theorem exclude_row_reverse {m p q n : ℕ} (hr : (m,p,q) ∈ rows) (hn : n ≤ 10^32)
    (ha : q^((m-1)/q+(m-1)/q^2) ∣ n)
    (hb : p^((m-1)/p+(m-1)/p^2) ∣ n+1) : False := by
  simp [rows, Prod.mk.injEq] at hr
  rcases hr with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13
  · rcases h0 with ⟨rfl, rfl, rfl⟩
    exact exclude_0_1 hn ha hb
  · rcases h1 with ⟨rfl, rfl, rfl⟩
    exact exclude_1_1 hn ha hb
  · rcases h2 with ⟨rfl, rfl, rfl⟩
    exact exclude_2_1 hn ha hb
  · rcases h3 with ⟨rfl, rfl, rfl⟩
    exact exclude_3_1 hn ha hb
  · rcases h4 with ⟨rfl, rfl, rfl⟩
    exact exclude_4_1 hn ha hb
  · rcases h5 with ⟨rfl, rfl, rfl⟩
    exact exclude_5_1 hn ha hb
  · rcases h6 with ⟨rfl, rfl, rfl⟩
    exact exclude_6_1 hn ha hb
  · rcases h7 with ⟨rfl, rfl, rfl⟩
    exact exclude_7_1 hn ha hb
  · rcases h8 with ⟨rfl, rfl, rfl⟩
    exact exclude_8_1 hn ha hb
  · rcases h9 with ⟨rfl, rfl, rfl⟩
    exact exclude_9_1 hn ha hb
  · rcases h10 with ⟨rfl, rfl, rfl⟩
    exact exclude_10_1 hn ha hb
  · rcases h11 with ⟨rfl, rfl, rfl⟩
    exact exclude_11_1 hn ha hb
  · rcases h12 with ⟨rfl, rfl, rfl⟩
    exact exclude_12_1 hn ha hb
  · rcases h13 with ⟨rfl, rfl, rfl⟩
    exact exclude_13_1 hn ha hb

private theorem classify_actual {m p q : ℕ} (hm : 201 < m)
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hpdiv : p ∣ m) (hqdiv : q ∣ m)
    (hpa : p ^ (m-1).factorial.factorization p ≤ 10^32)
    (hqa : q ^ (m-1).factorial.factorization q ≤ 10^32) : (m,p,q) ∈ rows := by
  have hc : p.Coprime q := (Nat.coprime_primes hp hq).mpr (by omega)
  have hprod := hc.mul_dvd_of_dvd_of_dvd hpdiv hqdiv
  obtain ⟨hql, hml⟩ := threshold_bounds (by omega) hp hprod hpa
  have hlog : Nat.log 2 (10^32) = 106 := by decide
  have hq108 : q < 108 := by omega
  have hp108 : p < 108 := by omega
  obtain ⟨i, hi⟩ := prime_index ⟨p,hp108⟩ hp
  obtain ⟨j, hj⟩ := prime_index ⟨q,hq108⟩ hq
  have hm1712 := hml.trans (arithmetic_bound ⟨p,hp108⟩)
  obtain ⟨v, hv⟩ := hprod
  have hval : v < 1712 / (p*q) + 1 := by
    have hle : v ≤ 1712 / (p*q) :=
      (Nat.le_div_iff_mul_le (Nat.mul_pos hp.pos hq.pos)).mpr (by nlinarith [hm1712])
    omega
  have hpe := (two_terms_le_factorial_factorization (n := m-1) hp).trans
    (Nat.le_log_of_pow_le hp.one_lt hpa)
  have hqe := (two_terms_le_factorial_factorization (n := m-1) hq).trans
    (Nat.le_log_of_pow_le hq.one_lt hqa)
  change p = primes[i.val]! at hi
  change q = primes[j.val]! at hj
  subst p
  subst q
  have h := classify i j ⟨v,hval⟩
  dsimp only at h
  rw [← hv] at h
  exact h hpq hm hpe hqe

/-- Necessary critical-prime congruences for a tied nonprime threshold above201
have no positive consecutive solution through10^32, independently of P(m). -/
theorem no_critical_pair_below {m p q n : ℕ} (hm : 201 < m) (hn : 1 ≤ n)
    (hbound : n+1 ≤ 10^32) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hpm : p ∣ m) (hqm : q ∣ m)
    (hpa : p ^ (m-1).factorial.factorization p ∣ n)
    (hqa : q ^ (m-1).factorial.factorization q ∣ n+1) : False := by
  have hpbound := (Nat.le_of_dvd (by omega : 0 < n) hpa).trans (by omega : n ≤ 10^32)
  have hqbound := (Nat.le_of_dvd (by omega : 0 < n+1) hqa).trans hbound
  have hpa' := (Nat.pow_dvd_pow p (two_terms_le_factorial_factorization (n := m-1) hp)).trans hpa
  have hqa' := (Nat.pow_dvd_pow q (two_terms_le_factorial_factorization (n := m-1) hq)).trans hqa
  rcases lt_or_gt_of_ne hpq with hlt | hlt
  · exact exclude_row (classify_actual hm hp hq hlt hpm hqm hpbound hqbound)
      (by omega) hpa' hqa'
  · exact exclude_row_reverse (classify_actual hm hq hp hlt hqm hpm hqbound hpbound)
      (by omega) hpa' hqa'

/-- Every such consecutive critical pair is beyond the explicit cutoff. -/
theorem critical_pair_lower {m p q n : ℕ} (hm : 201 < m) (hn : 1 ≤ n)
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hpm : p ∣ m) (hqm : q ∣ m)
    (hpa : p ^ (m-1).factorial.factorization p ∣ n)
    (hqa : q ^ (m-1).factorial.factorization q ∣ n+1) : 10^32 < n+1 := by
  exact Nat.lt_of_not_ge (fun h => no_critical_pair_below hm hn h hp hq hpq hpm hqm hpa hqa)

end NonprimeThreshold
