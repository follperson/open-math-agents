import OMAStatements.S_oeis_a091529

/-!
# Harmonic factorial residues at every modulus

Leroy Quet proposed A091528 and A091529. Robert G. Wilson v extended the
entries and recorded the harmonic-number computation. AndrewG179 formalized
the natural-density question and previously proved it in PR #134541. Robert
Israel described the prime and twice-prime moduli of the related A254636.

@follperson and OpenAI Codex prove the exact residue for every modulus, the
parity formula proposed in A091528, and the Wieferich-prime correction to the
counting function. The prime-modulus calculation uses the classical base-2
Fermat quotient and Eisenstein's harmonic congruence. The registered density
claim follows from the support description and Chebyshev's bound in Mathlib.
-/


namespace A091529Core
open Finset

/-- Count literal factors divisible by p, rather than their full p-valuations. -/
theorem pow_count_dvd_prod {α : Type*} [DecidableEq α] (S : Finset α)
    (f : α → ℕ) (p : ℕ) :
    p^((S.filter fun i => p ∣ f i).card)  ∣  ∏ i ∈ S,f i := by
  classical
  have h := prod_dvd_prod_of_dvd (s:=S.filter fun i => p ∣ f i)
    (fun _ => p) f (fun i hi => (mem_filter.mp hi).2)
  rw [prod_const] at h
  exact h.trans (prod_dvd_prod_of_subset _ _ _ (filter_subset _ _))

/-- Removing j deletes one literal factor, irrespective of how large v_p(j) is. -/
theorem factorial_div_power (k j p : ℕ) (hj : 1 ≤ j) (hjk : j ≤ k) :
    p^(k/p-1)  ∣  k.factorial/j := by
  let S := (range k).erase (j-1)
  have hmem : j-1∈range k := mem_range.mpr (by omega)
  have hprod : (∏ i ∈ S, (i+1))=k.factorial/j := by
    have hh := prod_erase_mul (range k) (fun i => i+1) hmem
    rw [prod_range_add_one_eq_factorial,show j-1+1=j by omega] at hh
    exact Nat.eq_div_of_mul_eq_left (by omega) hh
  have hc : k/p-1 ≤ (S.filter fun i => p ∣ i+1).card := by
    rw [show S=(range k).erase (j-1) by rfl,filter_erase]
    simpa only [Nat.card_multiples] using
      (pred_card_le_card_erase (s:=(range k).filter fun i => p ∣ i+1) (a:=j-1))
  rw [←hprod]
  exact (pow_dvd_pow p hc).trans (pow_count_dvd_prod S (fun i => i+1) p)

/-- Both factorial blocks contain at least m/p−1 literal multiples of p. -/
theorem term_power (m k j p : ℕ) (_hm : 0 < m) (hk : k < m)
    (hj : 1 ≤ j) (hjk : j ≤ k) (hpm : p ∣ m) :
    p^(m/p-2)  ∣  (k.factorial/j)*(m-1-k).factorial := by
  have heq : k+(m-1-k)+1=m := by omega
  have hdvd : p ∣ k+(m-1-k)+1 := by rw [heq]; exact hpm
  have hd : (k+(m-1-k))/p=k/p+(m-1-k)/p :=
    Nat.add_div_of_dvd_add_add_one hdvd
  have hs := Nat.succ_div_of_dvd (a:=k+(m-1-k)) (b:=p) hdvd
  rw [heq,hd] at hs
  have sub_bound (a b : ℕ) : (a+b+1)-2 ≤ (a-1)+b := by omega
  have he : m/p-2 ≤ (k/p-1)+(m-1-k)/p := by
    calc
      m/p-2 = (k/p+(m-1-k)/p+1)-2 := congrArg (fun x:ℕ => x-2) hs
      _ ≤ _ := sub_bound _ _
  have hleft := factorial_div_power k j p hj hjk
  have hright : p^((m-1-k)/p)  ∣  (m-1-k).factorial := by
    simpa only [Nat.card_multiples,prod_range_add_one_eq_factorial] using
      pow_count_dvd_prod (range (m-1-k)) (fun i => i+1) p
  exact (pow_dvd_pow p he).trans (by simpa only [pow_add] using Nat.mul_dvd_mul hleft hright)

private theorem two_power_growth (a : ℕ) (ha : 4 ≤ a) : a+2 ≤ 2^(a-1) := by
  have growth (t : ℕ) : t+6 ≤ 2^(t+3) := by
    induction t with
    | zero => norm_num
    | succ t ih =>
      rw [show t+1+3=(t+3)+1 by omega,pow_succ]
      omega
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le ha
  rw [ht]
  simpa only [show 4+t+2=t+6 by omega,show 4+t-1=t+3 by omega] using growth t

/-- The only unbounded composite obstruction to the literal-factor count is2p. -/
theorem prime_power_quotient_bound (m p a : ℕ) (hm : 10 ≤ m)
    (hp : p.Prime) (hpow : p^a ∣ m) (hc : ¬m.Prime)
    (h2 : ¬∃q:ℕ,q.Prime ∧ m=2*q) : a ≤ m/p-2 := by
  by_cases ha : a=0
  · simp [ha]
  have hap : 0 < a := by omega
  have hpd : p ∣ m := (dvd_pow_self p ha).trans hpow
  have hmp : p*(m/p)=m := Nat.mul_div_cancel' hpd
  have hlow : p^(a-1) ≤ m/p := by
    apply (Nat.le_div_iff_mul_le hp.pos).mpr
    have hle := Nat.le_of_dvd (by omega : 0 < m) hpow
    simpa only [←pow_succ,show a-1+1=a by omega] using hle
  by_cases ha4 : 4 ≤ a
  · have h := (two_power_growth a ha4).trans
      ((Nat.pow_le_pow_left hp.two_le (a-1)).trans hlow)
    omega
  by_cases ha1 : a=1
  · have hqpos : 0 < m/p := by
      by_contra h
      have hz : m/p=0 := by omega
      rw [hz,mul_zero] at hmp
      omega
    have hq1 : m/p≠1 := by
      intro h
      rw [h,mul_one] at hmp
      exact hc (hmp ▸ hp)
    have hq2 : m/p≠2 := by
      intro h
      apply h2
      exact ⟨p,hp,by rw [←hmp,h]; omega⟩
    omega
  · have ha23 : 2 ≤ a ∧ a ≤ 3 := by omega
    by_cases hp5 : 5 ≤ p
    · have hle : p ≤ p^(a-1) := by
        simpa only [pow_one] using Nat.pow_le_pow_right hp.pos (show 1 ≤ a-1 by omega)
      omega
    · rcases ha23 with ⟨ha2,ha3⟩
      have hp4 : p ≤ 4 := by omega
      interval_cases p <;> norm_num at hp
      all_goals interval_cases a <;> norm_num at hlow <;> omega

/-- Termwise composite exclusion, allowing only a bounded exceptional range. -/
theorem factorial_term_dvd (m k j : ℕ) (hm : 10 ≤ m) (hc : ¬m.Prime)
    (h2 : ¬∃p:ℕ,p.Prime ∧ m=2*p) (hk : k < m) (hj : 1 ≤ j) (hjk : j ≤ k) :
    m ∣ (k.factorial/j)*(m-1-k).factorial := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p a hp hpow
  have ha := prime_power_quotient_bound m p a hm hp hpow hc h2
  by_cases hz : a=0
  · simp [hz]
  have hpd : p ∣ m := (dvd_pow_self p hz).trans hpow
  exact (pow_dvd_pow p ha).trans (term_power m k j p (by omega) hk hj hjk hpd)
end A091529Core

/-! Composite exclusion at every index. AndrewG179's earlier complete density
proof establishes a related termwise exclusion above54; see the fixed source
https://github.com/lefttosolve2/open-math-agents/blob/b8cc2750465766bf9f00cdfe6dad5f46586a919a/proofs/oeis-a091529.lean.
Here literal-factor deletion gives a uniform termwise threshold10, and the
remaining small residues give the sharp composite support exclusion. -/
namespace A091529Core
open OMA.S_oeis_a091529

/-- Termwise vanishing at every composite modulus at least ten outside2p. -/
theorem residue_zero_of_large_composite (n : ℕ) (hn : 10 ≤ n+1)
    (hc : ¬(n+1).Prime) (h2 : ¬∃p:ℕ,p.Prime ∧ n+1=2*p) : residue n=0 := by
  unfold residue
  apply Nat.mod_eq_zero_of_dvd
  apply Finset.dvd_sum
  intro k hk
  apply Finset.dvd_sum
  intro j hj
  have hkl := Finset.mem_Icc.mp hk
  have hjl := Finset.mem_Icc.mp hj
  simpa only [Nat.add_sub_cancel] using
    factorial_term_dvd (n+1) k j hn hc h2 (by omega) hjl.1 hjl.2

/-- Apart from modulus9, every composite modulus not twice a prime vanishes.
The finite case modulus8 is included by its exact cancellation. -/
theorem residue_zero_of_composite (n : ℕ) (hc : ¬(n+1).Prime)
    (h2 : ¬∃p:ℕ,p.Prime ∧ n+1=2*p) (h9 : n+1≠9) : residue n=0 := by
  by_cases hn : 10 ≤ n+1
  · exact residue_zero_of_large_composite n hn hc h2
  have hu : n ≤ 8 := by omega
  interval_cases n
  · norm_num [residue]
  · exact False.elim (hc (by decide))
  · exact False.elim (hc (by decide))
  · exact False.elim (h2 ⟨2,by decide,rfl⟩)
  · exact False.elim (hc (by decide))
  · exact False.elim (h2 ⟨3,by decide,rfl⟩)
  · exact False.elim (hc (by decide))
  · unfold residue
    decide +kernel
  · exact False.elim (h9 rfl)

/-- Every nonzero residue is at a prime, twice a prime, or modulus9. -/
theorem nonzero_support (n : ℕ) (hn : residue n≠0) :
    (n+1).Prime ∨ (∃p:ℕ,p.Prime ∧ n+1=2*p) ∨ n=8 := by
  by_contra h
  have hc : ¬(n+1).Prime := fun hp => h (Or.inl hp)
  have h2 : ¬∃p:ℕ,p.Prime ∧ n+1=2*p := fun hp => h (Or.inr (Or.inl hp))
  have h9 : n+1≠9 := by
    intro he
    exact h (Or.inr (Or.inr (by omega)))
  exact hn (residue_zero_of_composite n hc h2 h9)

theorem residue_three : residue 3=0 := by
  unfold residue
  decide +kernel

theorem residue_eight : residue 8=6 := by
  unfold residue
  decide +kernel
end A091529Core

namespace A091529Residues

/-- The two factorials complementary in `(p-1)!` have alternating product. -/
theorem complement_factorial (p i : ℕ) [Fact p.Prime] (hi : i<p) :
    (i.factorial : ZMod p)*((p-1-i).factorial : ZMod p)=(-1)^(i+1) := by
  induction i with
  | zero => simp [ZMod.wilsons_lemma]
  | succ i ih =>
    have ih' := ih (by omega)
    have he : p-1-i = (p-1-(i+1))+1 := by omega
    have hr : (((p-1-i : ℕ) : ZMod p)) = -((i+1 : ℕ) : ZMod p) := by
      apply eq_neg_of_add_eq_zero_left
      rw [← Nat.cast_add, show p-1-i+(i+1)=p by omega, ZMod.natCast_self]
    rw [he, Nat.factorial_succ] at ih'
    push_cast at ih' ⊢
    have hr' : ((p-1-(i+1) : ℕ) : ZMod p)+1 = -((i:ZMod p)+1) := by
      rw [he, Nat.cast_add_one, Nat.cast_add_one] at hr
      exact hr
    rw [hr'] at ih'
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one, pow_succ (-1 : ZMod p) (i+1)]
    linear_combination -ih'
end A091529Residues

open Finset
namespace A091529Residues

/-- Add the middle entries of the pth Pascal row after their exact division by p. -/
theorem quotient_sum (p : ℕ) [Fact p.Prime] (hp : 2<p) :
    (∑ j ∈ Icc 1 (p-1), p.choose j / p) = 2*((2^(p-1)-1)/p) := by
  let S := Icc 1 (p-1)
  have hd (j : ℕ) (hj : j∈S) : p ∣ p.choose j := by
    obtain ⟨a,b⟩ := mem_Icc.mp hj
    exact (Fact.out : p.Prime).dvd_choose_self (by omega) (by omega)
  have hmul : (∑ j ∈ S, p.choose j / p)*p = ∑ j ∈ S, p.choose j := by
    rw [sum_mul]
    exact sum_congr rfl fun i hi => Nat.div_mul_cancel (hd i hi)
  have hS : insert 0 S = range p := by ext i; simp [S]; omega
  have hz : 0 ∉ S := by simp [S]
  have hsum := Nat.sum_range_choose p
  rw [sum_range_succ, ← hS, sum_insert hz, Nat.choose_self, Nat.choose_zero_right] at hsum
  have hex : p = (p-1)+1 := by omega
  rw [show 2^p=2^(p-1)*2 by conv_lhs => rw [hex,pow_succ]] at hsum
  have hpositive : 0<(2:ℕ)^(p-1) := by positivity
  have heq : (∑ j ∈ S, p.choose j) = 2*(2^(p-1)-1) := by omega
  have hdiv : p ∣ 2*(2^(p-1)-1) := heq ▸ hmul.symm ▸ dvd_mul_left p _
  have no : ¬p ∣ 2 := fun hf => (not_le.mpr hp) (Nat.le_of_dvd (by decide) hf)
  have hodd := ((Fact.out : p.Prime).dvd_mul.mp hdiv).resolve_left no
  apply Nat.eq_of_mul_eq_mul_right (show 0<p by omega)
  change (∑ j ∈ S, p.choose j / p)*p = _
  rw [hmul,heq,Nat.mul_assoc,Nat.div_mul_cancel hodd]
end A091529Residues

/-! Extends AndrewG179's A091529 composite-exclusion/density proof (#134541)
with the classical Eisenstein Fermat-quotient evaluation at prime moduli. -/
namespace A091529Residues
open Finset

lemma choose_pred_prime (p i : ℕ) [Fact p.Prime] (hi : i<p) :
    ((p-1).choose i : ZMod p)=(-1)^i := by
  have h : (((p-1).choose i : ZMod p)) *
      ((i.factorial : ZMod p)*((p-1-i).factorial : ZMod p)) = -1 := by
    rw [← mul_assoc, ← Nat.cast_mul, ← Nat.cast_mul,
      Nat.choose_mul_factorial_mul_factorial (by omega), ZMod.wilsons_lemma]
  rw [complement_factorial p i hi] at h
  apply mul_right_cancel₀ (pow_ne_zero (i+1) (by norm_num : (-1:ZMod p)≠0))
  rw [h, pow_succ]
  have hh : ((-1:ZMod p)^i)*((-1:ZMod p)^i)=1 := by rw [← mul_pow]; norm_num
  calc (-1:ZMod p) = 1 * (-1) := by ring
       _ = ((-1:ZMod p)^i)*(((-1:ZMod p)^i)*(-1)) := by rw [← mul_assoc, hh]

lemma choose_quotient_mul (p j : ℕ) [Fact p.Prime] (hj : 1≤j) (hjp : j<p) :
    (p.choose j/p)*j = (p-1).choose (j-1) := by
  have hp := (Fact.out : p.Prime)
  have hd := hp.dvd_choose_self (by omega : j≠0) hjp
  have h := Nat.add_one_mul_choose_eq (p-1) (j-1)
  rw [Nat.sub_add_cancel hp.one_le, Nat.sub_add_cancel hj] at h
  apply Nat.eq_of_mul_eq_mul_left hp.pos
  calc p*((p.choose j/p)*j) = (p*(p.choose j/p))*j := by ring
       _ = p.choose j*j := by rw [Nat.mul_div_cancel' hd]
       _ = p*((p-1).choose (j-1)) := h.symm

lemma alternating_harmonic_identity {K : Type*} [CommRing K] (u : ℕ → K) (n : ℕ) :
    2*(∑ k ∈ Icc 1 n, (-1)^(k+1)*(∑ j ∈ Icc 1 k, u j)) =
      (∑ j ∈ Icc 1 n, (-1)^(j+1)*u j)-(-1)^n*(∑ j ∈ Icc 1 n, u j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega : 1≤n+1), sum_Icc_succ_top (by omega : 1≤n+1),
      sum_Icc_succ_top (by omega : 1≤n+1)]
    rw [mul_add, ih]
    simp only [pow_succ]
    ring
end A091529Residues

namespace A091529Residues
open Finset

lemma cast_ne_zero (p j : ℕ) [Fact p.Prime] (hj : 1≤j) (hjp : j<p) : (j:ZMod p)≠0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt (by omega) hjp

lemma choose_quotient_cast (p j : ℕ) [Fact p.Prime] (hj : 1≤j) (hjp : j<p) :
    ((p.choose j/p : ℕ) : ZMod p) = (-1)^(j+1)*(j:ZMod p)⁻¹ := by
  have h : ((p.choose j/p : ℕ) : ZMod p)*(j:ZMod p)=((p-1).choose (j-1):ZMod p) := by
    simpa only [Nat.cast_mul] using congrArg (fun n : ℕ => (n:ZMod p)) (choose_quotient_mul p j hj hjp)
  rw [choose_pred_prime p (j-1) (by omega)] at h
  have he : (-1:ZMod p)^(j-1)=(-1)^(j+1) := by
    rw [show j+1=(j-1)+2 by omega, pow_add]
    norm_num
  rw [he] at h
  apply (mul_left_injective₀ (cast_ne_zero p j hj hjp))
  change _ * (j:ZMod p) = _ * (j:ZMod p)
  rw [h]
  field_simp [cast_ne_zero p j hj hjp]

lemma reciprocal_sum_zero (p : ℕ) [Fact p.Prime] (hp : 2<p) :
    (∑ j ∈ Icc 1 (p-1), (j:ZMod p)⁻¹)=0 := by
  have hh : (∑ j ∈ Icc 1 (p-1), (j:ZMod p)⁻¹) =
      -(∑ j ∈ Icc 1 (p-1), (j:ZMod p)⁻¹) := by
    rw [← sum_neg_distrib]
    apply sum_bij (fun j _ => p-j)
    · intro j hj
      obtain ⟨hj1,hjp⟩ := mem_Icc.mp hj
      exact mem_Icc.mpr ⟨by omega,by omega⟩
    · intro j hj k hk he
      obtain ⟨hj1,hjp⟩ := mem_Icc.mp hj
      obtain ⟨hk1,hkp⟩ := mem_Icc.mp hk
      omega
    · intro j hj
      obtain ⟨hj1,hjp⟩ := mem_Icc.mp hj
      exact ⟨p-j,mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩
    · intro j hj
      have hr : ((p-j:ℕ):ZMod p)=-(j:ZMod p) := by
        apply eq_neg_of_add_eq_zero_left
        rw [← Nat.cast_add, Nat.sub_add_cancel ((mem_Icc.mp hj).2.trans (by omega)), ZMod.natCast_self]
      simp [hr]
  have h2 := cast_ne_zero p 2 (by omega) hp
  have he : (2:ZMod p)*(∑ j ∈ Icc 1 (p-1), (j:ZMod p)⁻¹)=0 := by
    linear_combination hh
  exact (mul_eq_zero.mp he).resolve_left h2

lemma factorial_div_cast (p k j : ℕ) [Fact p.Prime] (hj : 1≤j) (hjk : j≤k) (hkp : k<p) :
    ((k.factorial/j : ℕ) : ZMod p) = (k.factorial:ZMod p)*(j:ZMod p)⁻¹ := by
  apply (mul_left_injective₀ (cast_ne_zero p j hj (hjk.trans_lt hkp)))
  have h : ((k.factorial/j : ℕ) : ZMod p)*(j:ZMod p)=(k.factorial:ZMod p) := by
    simpa only [Nat.cast_mul] using congrArg (fun n : ℕ => (n:ZMod p)) (Nat.div_mul_cancel (Nat.dvd_factorial (by omega : 0<j) hjk))
  change _ * (j:ZMod p) = _ * (j:ZMod p)
  rw [h]
  field_simp [cast_ne_zero p j hj (hjk.trans_lt hkp)]
end A091529Residues

namespace A091529Residues
open Finset OMA.S_oeis_a091529

lemma prime_residue_harmonic (p : ℕ) [Fact p.Prime] (hp : 2<p) :
    (residue (p-1):ZMod p) =
      ∑ k ∈ Icc 1 (p-1), (-1)^(k+1)*(∑ j ∈ Icc 1 k, (j:ZMod p)⁻¹) := by
  have hp1 : p-1+1=p := by omega
  simp only [residue, hp1, ZMod.natCast_mod, Nat.cast_sum, Nat.cast_mul]
  apply sum_congr rfl
  intro k hk
  rw [mul_sum]
  apply sum_congr rfl
  intro j hj
  obtain ⟨hj1,hjk⟩ := mem_Icc.mp hj
  have hkp : k<p := by have := (mem_Icc.mp hk).2; omega
  rw [factorial_div_cast p k j hj1 hjk hkp]
  calc ((k.factorial:ZMod p)*(j:ZMod p)⁻¹)*((p-1-k).factorial:ZMod p) =
       ((k.factorial:ZMod p)*((p-1-k).factorial:ZMod p))*(j:ZMod p)⁻¹ := by ring
       _ = (-1)^(k+1)*(j:ZMod p)⁻¹ := by rw [complement_factorial p k hkp]

lemma prime_residue_cast (p : ℕ) [Fact p.Prime] (hp : 2<p) :
    (residue (p-1):ZMod p) = (((2^(p-1)-1)/p : ℕ):ZMod p) := by
  have hid := alternating_harmonic_identity (fun j => (j:ZMod p)⁻¹) (p-1)
  rw [← prime_residue_harmonic p hp, reciprocal_sum_zero p hp, mul_zero, sub_zero] at hid
  have hq : (∑ j ∈ Icc 1 (p-1), (-1)^(j+1)*(j:ZMod p)⁻¹) =
      2*(((2^(p-1)-1)/p : ℕ):ZMod p) := by
    calc _ = ∑ j ∈ Icc 1 (p-1), ((p.choose j/p : ℕ):ZMod p) := by
           apply sum_congr rfl
           intro j hj
           symm
           exact choose_quotient_cast p j (mem_Icc.mp hj).1 (by have := (mem_Icc.mp hj).2; omega)
         _ = _ := by simpa only [Nat.cast_sum, Nat.cast_mul, Nat.cast_ofNat] using congrArg (fun n : ℕ => (n:ZMod p)) (quotient_sum p hp)
  rw [hq] at hid
  exact mul_left_cancel₀ (cast_ne_zero p 2 (by omega) hp) hid

theorem prime_residue (p : ℕ) [Fact p.Prime] (hp : 2<p) :
    Nat.ModEq p (residue (p-1)) ((2^(p-1)-1)/p) := by
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp (prime_residue_cast p hp)
theorem prime_residue_eq (p : ℕ) [Fact p.Prime] (hp : 2<p) :
    residue (p-1) = ((2^(p-1)-1)/p)%p := by
  have h := prime_residue p hp
  have hr : residue (p-1)<p := by
    unfold residue
    rw [show p-1+1=p by omega]
    exact Nat.mod_lt _ (by omega)
  simpa only [Nat.ModEq, Nat.mod_eq_of_lt hr] using h
end A091529Residues

open Finset OMA.S_oeis_a091529
namespace A091529Residues

private theorem skipped_multiple (p i : ℕ) [Fact p.Prime] :
    (((p+i).factorial/p : ℕ) : ZMod p) = - (i.factorial : ZMod p) := by
  have hp := (Fact.out : p.Prime).pos
  induction i with
  | zero =>
    rw [Nat.add_zero, show p.factorial / p = (p-1).factorial by
      have e : p-1+1=p := by omega
      have hh := Nat.factorial_succ (p-1)
      rw [e] at hh
      rw [hh,Nat.mul_div_cancel_left _ hp]]
    simp [ZMod.wilsons_lemma]
  | succ i ih =>
    have hd : p ∣ (p+i).factorial := Nat.dvd_factorial hp (by omega)
    rw [show p+(i+1)=p+i+1 by omega,Nat.factorial_succ (p+i),Nat.mul_div_assoc _ hd,
      Nat.cast_mul, ih,Nat.factorial_succ, Nat.cast_mul]
    push_cast
    simp

private theorem each_row (p k : ℕ) [Fact p.Prime] (hk : k < 2*p) (hk' : p≤k) :
    (∑ j ∈ Icc 1 k, (((k.factorial/j : ℕ) : ZMod p) * ((2*p-1-k).factorial : ZMod p))) =
      ((k.factorial/p : ℕ) : ZMod p)*((2*p-1-k).factorial : ZMod p) := by
  have hp := (Fact.out : p.Prime).pos
  apply sum_eq_single p
  · intro j hj hjp
    obtain ⟨hpos,hjk⟩ := mem_Icc.mp hj
    have hnot : ¬ p ∣ j := by
      rintro ⟨m,rfl⟩
      have hm : m < 2 := by nlinarith
      interval_cases m <;> simp_all
    have hd := Nat.div_mul_cancel (Nat.dvd_factorial hpos hjk)
    have hprod : p ∣ (k.factorial/j)*j := by rw [hd]; exact Nat.dvd_factorial hp hk'
    have hdiv : p ∣ k.factorial/j := ((Fact.out : p.Prime).dvd_mul.mp hprod).resolve_right hnot
    simp [(ZMod.natCast_eq_zero_iff _ _).mpr hdiv]
  · exact fun h => (h (mem_Icc.mpr ⟨hp,hk'⟩)).elim

/-- At twice any odd prime the sum has residue one modulo that prime. -/
theorem twice_prime_cast (p : ℕ) [Fact p.Prime] (hp : 2<p) :
    (residue (2*p-1) : ZMod p) = 1 := by
  let t (k : ℕ) := ∑ j ∈ Icc 1 k, (((k.factorial/j : ℕ) : ZMod p) * ((2*p-1-k).factorial : ZMod p))
  have hs : (residue (2*p-1) : ZMod p) = ∑ k ∈ Icc 1 (2*p-1), t k := by
    unfold residue
    have e : 2*p-1+1=2*p := by omega
    rw [e]
    have hreduce (q : ℕ) : ((q%(2*p) : ℕ) : ZMod p) = q := by
      apply (ZMod.natCast_eq_natCast_iff ..).mpr
      exact (Nat.mod_modEq q (2*p)).of_dvd (dvd_mul_left p 2)
    rw [hreduce]
    push_cast
    rfl
  rw [hs, ← sum_subset (s₁:=Ico p (2*p))]
  · rw [sum_Ico_eq_sum_range, show 2*p-p=p by omega]
    have hrow (i : ℕ) (hi : i<p) : t (p+i) = (-1:ZMod p)^i := by
      dsimp only [t]
      rw [each_row p _ (by omega) (by omega),skipped_multiple,neg_mul,
        show 2*p-1-(p+i)=p-1-i by omega,complement_factorial p i hi,pow_succ]
      ring
    simp_rw [show (∑ i ∈ range p,t (p+i))=∑ i ∈ range p,(-1:ZMod p)^i from
      sum_congr rfl fun i hi => hrow i (mem_range.mp hi)]
    obtain ⟨r,hr⟩ := (Fact.out : p.Prime).odd_of_ne_two (by omega)
    have hg (k : ℕ) : (∑ i ∈ range (2*k+1),(-1:ZMod p)^i)=1 := by
      induction k with
      | zero => simp
      | succ k ih => rw [show 2*(k+1)+1=(2*k+1)+1+1 by omega,sum_range_succ,sum_range_succ,ih,pow_succ (-1:ZMod p) (2*k+1)]; ring
    exact (congrArg (fun m => ∑ i ∈ range m,(-1:ZMod p)^i) hr).trans (hg r)
  · intro k hk
    obtain ⟨ha,hb⟩ := mem_Ico.mp hk
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  · intro k hk1 hk2
    have hk' : k<p := by simp only [mem_Icc,mem_Ico,not_and] at hk1 hk2; omega
    have hf : p ∣ (2*p-1-k).factorial := Nat.dvd_factorial (by omega) (by omega)
    simp [t,(ZMod.natCast_eq_zero_iff _ _).mpr hf]
end A091529Residues

open Finset OMA.S_oeis_a091529
namespace A091529Residues

theorem residue_lt_modulus (n : ℕ) : residue n<n+1 := Nat.mod_lt _ (by omega)

/-- The actual residue at twice an odd prime is p+1. -/
theorem twice_prime_exact (p : ℕ) [Fact p.Prime] (hp : 2<p) :
    residue (2*p-1)=p+1 := by
  let S := ∑ k ∈ Icc 1 (2*p-1), ∑ j ∈ Icc 1 k, (k.factorial/j)*(2*p-1-k).factorial
  have hs : 2∣S := by
    apply Finset.dvd_sum
    intro k hk
    apply Finset.dvd_sum
    intro j hj
    obtain ⟨_,hkm⟩ := mem_Icc.mp hk
    obtain ⟨hj1,hjk⟩ := mem_Icc.mp hj
    have h := A091529Core.term_power (2*p) k j 2 (by omega) (by omega) hj1 hjk (dvd_mul_right _ _)
    apply dvd_trans _ h
    rw [Nat.mul_div_cancel_left _ (by decide)]
    exact dvd_pow_self 2 (by omega)
  have hrepr : residue (2*p-1)=S%(2*p) := by unfold residue; rw [show 2*p-1+1=2*p by omega]
  have hpar : residue (2*p-1)%2=0 := by
    rw [hrepr, Nat.mod_mod_of_dvd S (dvd_mul_right 2 p), Nat.mod_eq_zero_of_dvd hs]
  have hlt := residue_lt_modulus (2*p-1)
  have hmod := congrArg ZMod.val (twice_prime_cast p hp)
  rw [ZMod.val_natCast, ZMod.val_one] at hmod
  by_cases h : residue (2*p-1)<p
  · rw [Nat.mod_eq_of_lt h] at hmod
    omega
  · have hlow : p ≤ residue (2*p-1) := by omega
    rw [Nat.mod_eq_sub_mod hlow, Nat.mod_eq_of_lt (by omega)] at hmod
    omega
end A091529Residues

open Finset
namespace A091529Residues

/-- Reflect the factorial tail at n+1 before deleting j. This works also for
composite moduli and j with no multiplicative inverse. -/
theorem reflected_term (n d j : ℕ) (hd : d≤n) (hj : 1≤j) (hle : j≤n-d) :
    (((n-d).factorial/j : ℕ) : ZMod (n+1)) * (d.factorial : ZMod (n+1)) =
      (-1)^d * ((n.factorial/j : ℕ) : ZMod (n+1)) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have prev := ih (by omega) (by omega)
    have hdiv := Nat.dvd_factorial hj hle
    have e : n-d=n-(d+1)+1 := by omega
    have hreflect : (((n-(d+1)+1 : ℕ) : ZMod (n+1))) = -((d+1 : ℕ) : ZMod (n+1)) := by
      apply eq_neg_of_add_eq_zero_left
      rw [← Nat.cast_add,show n-(d+1)+1+(d+1)=n+1 by omega,ZMod.natCast_self]
    rw [e,Nat.factorial_succ,Nat.mul_div_assoc _ hdiv,Nat.cast_mul,hreflect] at prev
    rw [Nat.factorial_succ,Nat.cast_mul,pow_succ]
    linear_combination -prev
end A091529Residues

namespace A091529Residues
open Finset

/-- The two parity classes partition a finite sum. -/
lemma parity_sum_partition {R : Type*} [CommRing R] (s : Finset ℕ) (f : ℕ → R) (n : ℕ) :
    (∑ j ∈ s.filter (fun j => j%2=n%2), f j)+
      (∑ j ∈ s.filter (fun j => j%2=(n+1)%2), f j) = ∑ j ∈ s, f j := by
  simp only [sum_filter]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  split_ifs <;> simp_all <;> omega

/-- A finite alternating triangle retains exactly the last parity class. -/
theorem parity_triangle {R : Type*} [CommRing R] (f : ℕ → R) (n : ℕ) :
    (∑ k ∈ Icc 1 n, ∑ j ∈ Icc 1 k, (-1)^(n-k)*f j) =
      ∑ j ∈ (Icc 1 n).filter (fun j => j%2=n%2), f j := by
  simp_rw [← mul_sum]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega : 1≤n+1)]
    have hsign : (∑ k ∈ Icc 1 n, (-1: R)^(n+1-k)*(∑ j ∈ Icc 1 k, f j)) =
        -(∑ k ∈ Icc 1 n, (-1: R)^(n-k)*(∑ j ∈ Icc 1 k, f j)) := by
      rw [← sum_neg_distrib]
      apply sum_congr rfl
      intro k hk
      rw [show n+1-k=(n-k)+1 by have := (mem_Icc.mp hk).2; omega, pow_succ]
      ring
    rw [hsign, ih]
    simp only [Nat.sub_self, pow_zero, one_mul]
    have hpart := parity_sum_partition (Icc 1 (n+1)) f n
    have hold : (∑ j ∈ (Icc 1 (n+1)).filter (fun j => j%2=n%2), f j) =
        ∑ j ∈ (Icc 1 n).filter (fun j => j%2=n%2), f j := by
      simp only [sum_filter]
      rw [sum_Icc_succ_top (by omega : 1≤n+1)]
      rw [if_neg (by omega : ¬ (n+1)%2=n%2), add_zero]
    rw [hold] at hpart
    linear_combination -hpart
end A091529Residues

open Finset OMA.S_oeis_a091529
namespace A091529Residues

/-- For every modulus, the harmonic factorial residue is the sum of n!/j over
indices with the same parity as n. This proves the formula proposed in A091528. -/
theorem parity_residue (n : ℕ) : residue n =
    (∑ j ∈ (Icc 1 n).filter (fun j => j%2=n%2), n.factorial/j)%(n+1) := by
  have h : (residue n : ZMod (n+1)) =
      (∑ j ∈ (Icc 1 n).filter (fun j => j%2=n%2), ((n.factorial/j : ℕ) : ZMod (n+1))) := by
    rw [← parity_triangle]
    unfold residue
    rw [ZMod.natCast_mod]
    push_cast
    apply sum_congr rfl
    intro k hk
    apply sum_congr rfl
    intro j hj
    obtain ⟨_,hkn⟩ := mem_Icc.mp hk
    obtain ⟨hj1,hjk⟩ := mem_Icc.mp hj
    simpa [Nat.sub_sub_self hkn] using reflected_term n (n-k) j (by omega) hj1 (by omega)
  have hcast : (residue n : ZMod (n+1)) = ((∑ j ∈ (Icc 1 n).filter (fun j => j%2=n%2), n.factorial/j : ℕ) : ZMod (n+1)) := by
    push_cast
    exact h
  have hmod := (ZMod.natCast_eq_natCast_iff ..).mp hcast
  simpa only [Nat.ModEq, Nat.mod_eq_of_lt (show residue n<n+1 from Nat.mod_lt _ (by omega))] using hmod
end A091529Residues

open Finset OMA.S_oeis_a091529
namespace A091529Residues

private theorem even_reciprocals (n : ℕ) :
    (∑ j ∈ (Icc 1 n).filter (fun j => j%2=0), (j:ℚ)⁻¹) =
      (1/2 : ℚ)*(∑ i ∈ Icc 1 (n/2), (i:ℚ)⁻¹) := by
  have cover : (Icc 1 n).filter (fun j => j%2=0) =
      (Icc 1 (n/2)).image (fun i:ℕ => 2*i) := by
    ext j
    simp only [mem_filter,mem_Icc,mem_image]
    constructor
    · rintro ⟨⟨a,b⟩,h⟩
      exact ⟨j/2,⟨by omega,by omega⟩,by omega⟩
    · rintro ⟨i,⟨ha,hb⟩,rfl⟩
      omega
  rw [cover,sum_image,mul_sum]
  · apply sum_congr rfl
    intro i _
    push_cast
    ring
  · intro i hi j hj h
    change 2*i=2*j at h
    omega

/-- The literal harmonic-number version of Quet's A091528 formula. -/
theorem harmonic_residue (n : ℕ) :
    let H := fun t : ℕ => ∑ j ∈ Icc 1 t,(j:ℚ)⁻¹
    ∃ q : ℕ, (n.factorial : ℚ)*(if Even n then H (n/2)/2 else H n-H (n/2)/2) =
      (residue n : ℚ) + (n+1 : ℕ)*q := by
  dsimp only
  let ev := (Icc 1 n).filter (fun j => j%2=0)
  let par := (Icc 1 n).filter (fun j => j%2=n%2)
  let total := ∑ j ∈ par, n.factorial/j
  have hpar : (∑ j ∈ par,(j:ℚ)⁻¹) =
      (if Even n then (∑ j ∈ Icc 1 (n/2), (j:ℚ)⁻¹)/2 else
        (∑ j ∈ Icc 1 n, (j:ℚ)⁻¹) - (∑ j ∈ Icc 1 (n/2), (j:ℚ)⁻¹)/2) := by
    split_ifs with he
    · rw [show par=ev by simp [par,ev,Nat.even_iff.mp he]]
      exact (even_reciprocals n).trans (by ring)
    · have hc : (Icc 1 n).filter (fun j => ¬j%2=0) = par := by
        ext j
        simp only [par, mem_filter]
        have h := Nat.even_iff.not.mp he
        have e : n%2=1 := by omega
        rw [e]
        exact and_congr_right fun _ => by omega
      have heq := sum_filter_add_sum_filter_not (s:=Icc 1 n) (fun j : ℕ => j%2=0) (fun j => (j:ℚ)⁻¹)
      rw [hc,even_reciprocals] at heq
      linarith
  have ht : (total : ℚ) = (n.factorial : ℚ) * ∑ j ∈ par,(j:ℚ)⁻¹ := by
    dsimp only [total]
    rw [Nat.cast_sum,mul_sum]
    apply sum_congr rfl
    intro j hj
    obtain ⟨hpos,hjn⟩ := mem_Icc.mp (mem_filter.mp hj).1
    rw [Nat.cast_div_charZero (Nat.dvd_factorial hpos hjn)]
    simp only [div_eq_mul_inv]
  refine ⟨total/(n+1), ?_⟩
  rw [← hpar,← ht,parity_residue]
  exact_mod_cast (Nat.mod_add_div total (n+1)).symm
end A091529Residues

open Filter Topology
namespace PrimeTwiceDensity

lemma count_bound (P : ℕ → Prop) [DecidablePred P] (C N : ℕ)
    (hs : ∀ n, P n → n < C ∨ (n+1).Prime ∨ ∃ p, p.Prime ∧ n+1=2*p) :
    ((Finset.Icc 1 N).filter P).card ≤ 2*(N+1).primeCounting+C := by
  let ps := (N+1).primesLE
  have incl : (Finset.Icc 1 N).filter P ⊆
      (Finset.range C ∪ ps.image (fun p => p-1)) ∪ ps.image (fun p => 2*p-1) := by
    intro n hn
    obtain ⟨hnI, hnP⟩ := Finset.mem_filter.mp hn
    obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.mp hnI
    rcases hs n hnP with hsmall | hp | ⟨p,hp,he⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_range.mpr hsmall))
    · apply Finset.mem_union_left
      apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨n+1, Nat.mem_primesLE.mpr ⟨by omega,hp⟩, by omega⟩
    · apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨p, Nat.mem_primesLE.mpr ⟨by omega,hp⟩, by omega⟩
  have h := (Finset.card_le_card incl).trans (Finset.card_union_le _ _)
  have h2 := Finset.card_union_le (Finset.range C) (ps.image (fun p => p-1))
  have h3 := Finset.card_image_le (s := ps) (f := fun p => p-1)
  have h4 := Finset.card_image_le (s := ps) (f := fun p => 2*p-1)
  have he : ps.card = (N+1).primeCounting := Nat.primesLE_card_eq_primeCounting _
  simp only [Finset.card_range] at h2
  omega

lemma prime_ratio : Tendsto (fun N : ℕ => (N.primeCounting : ℝ)/(N:ℝ)) atTop (𝓝 0) := by
  have hb := (tendsto_natCast_atTop_atTop : Tendsto (fun N : ℕ => (N:ℝ)) atTop atTop).eventually
    (Chebyshev.eventually_primeCounting_le (by norm_num : (0:ℝ)<1))
  have hl : Tendsto (fun N : ℕ => Real.log (N:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun N : ℕ => (Real.log 4+1)/Real.log (N:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hl
  apply squeeze_zero' (Eventually.of_forall (fun N => by positivity)) ?_ ht
  filter_upwards [hb, eventually_ge_atTop 1] with N hN hpos
  simp only [Nat.floor_natCast] at hN
  have hp : (0:ℝ)<N := by exact_mod_cast hpos
  calc
    (N.primeCounting:ℝ)/(N:ℝ) ≤ ((Real.log 4+1)*(N:ℝ)/Real.log (N:ℝ))/(N:ℝ) :=
      div_le_div_of_nonneg_right hN hp.le
    _ = (Real.log 4+1)/Real.log (N:ℝ) := by field_simp


lemma density_zero (P : ℕ → Prop) [DecidablePred P] (C : ℕ)
    (hs : ∀ n, P n → n < C ∨ (n+1).Prime ∨ ∃ p, p.Prime ∧ n+1=2*p) :
    Tendsto (fun N : ℕ => ((((Finset.Icc 1 N).filter P).card : ℝ)/(N:ℝ)))
      atTop (𝓝 0) := by
  have hshift : Tendsto (fun N : ℕ => N+1) atTop atTop :=
    (tendsto_add_atTop_iff_nat 1).mpr tendsto_id
  have hp := prime_ratio.comp hshift
  have hp' : Tendsto (fun N : ℕ => ((N+1).primeCounting:ℝ)/(N:ℝ)) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall (fun N => by positivity)) ?_
      (by simpa using (tendsto_const_nhds.mul hp : Tendsto
        (fun N : ℕ => 2*(((N+1).primeCounting:ℝ)/((N+1:ℕ):ℝ))) atTop (𝓝 (2*0))))
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hn : (0:ℝ)<N := by exact_mod_cast hN
    have hn1 : (0:ℝ)<((N+1:ℕ):ℝ) := by positivity
    rw [← mul_div_assoc, div_le_div_iff₀ hn (by positivity)]
    have hNN : ((N+1:ℕ):ℝ) ≤ 2*(N:ℝ) := by norm_cast; omega
    norm_num only [Nat.cast_add, Nat.cast_one] at hNN
    nlinarith [show (0:ℝ)≤(N+1).primeCounting by positivity]
  have hC : Tendsto (fun N : ℕ => (C:ℝ)/(N:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hu : Tendsto (fun N : ℕ => (2*((N+1).primeCounting:ℝ)+(C:ℝ))/(N:ℝ))
      atTop (𝓝 0) := by
    simpa only [← mul_div_assoc, ← add_div, mul_zero, zero_add] using
      ((tendsto_const_nhds.mul hp' : Tendsto (fun N : ℕ => (2:ℝ)*(((N+1).primeCounting:ℝ)/(N:ℝ))) atTop (𝓝 (2*0))).add hC)
  apply squeeze_zero' (Eventually.of_forall (fun N => by positivity)) ?_ hu
  exact Eventually.of_forall fun N => div_le_div_of_nonneg_right
    (by exact_mod_cast count_bound P C N hs) (Nat.cast_nonneg N)

end PrimeTwiceDensity

/-! All-index classification of the harmonic-factorial residues.
Original sequences: Leroy Quet, OEIS A091528/A091529. AndrewG179's prior full
A091529 density proof (PR134541) is acknowledged; the explicit prime Fermat-
quotient and twice-prime formulas supply the additional classification. -/
namespace A091529Total
open OMA.S_oeis_a091529 A091529Core A091529Residues

theorem residue_one : residue 1=1 := by
  unfold residue
  decide +kernel

/-- Complete piecewise formula, with all low-modulus exceptions explicit. -/
theorem residue_piecewise (n : ℕ) :
    residue n =
      if n=1 then 1 else if n=8 then 6 else
      if (n+1).Prime then ((2^n-1)/(n+1))%(n+1) else
      if ((n+1)/2).Prime ∧ 2 < (n+1)/2 ∧ n+1=2*((n+1)/2)
      then (n+1)/2+1 else 0 := by
  classical
  by_cases h1 : n=1
  · subst n
    rw [if_pos rfl]
    exact residue_one
  rw [if_neg h1]
  by_cases h8 : n=8
  · subst n
    rw [if_pos rfl,residue_eight]
  rw [if_neg h8]
  by_cases hp : (n+1).Prime
  · rw [if_pos hp]
    let : Fact (n+1).Prime := ⟨hp⟩
    have hp2 : 2 < n+1 := by have hh:=hp.two_le; omega
    simpa only [Nat.add_sub_cancel] using prime_residue_eq (n+1) hp2
  rw [if_neg hp]
  by_cases hq : ((n+1)/2).Prime ∧ 2 < (n+1)/2 ∧ n+1=2*((n+1)/2)
  · rw [if_pos hq]
    let : Fact ((n+1)/2).Prime := ⟨hq.1⟩
    have he : n=2*((n+1)/2)-1 := by omega
    have h := twice_prime_exact ((n+1)/2) hq.2.1
    rw [←he] at h
    exact h
  rw [if_neg hq]
  by_cases h3 : n=3
  · subst n
    exact residue_three
  apply residue_zero_of_composite n hp ?_ (by omega)
  rintro ⟨p,hpp,he⟩
  have heq : (n+1)/2=p := by omega
  have hp2 : 2 < p := by have hh:=hpp.two_le; omega
  exact hq (by simpa only [heq] using And.intro hpp (And.intro hp2 he))

/-- The prime residue is nonzero exactly when the base-two Wieferich
congruence fails. -/
theorem prime_nonzero_iff (p : ℕ) [Fact p.Prime] (hp : 2 < p) :
    residue (p-1)≠0 ↔ ¬p^2 ∣ 2^(p-1)-1 := by
  have hprime : p.Prime := Fact.out
  have hcop : Nat.Coprime 2 p :=
    (Nat.coprime_two_left).mpr (hprime.odd_of_ne_two (by omega))
  have hdiv : p ∣ 2^(p-1)-1 :=
    Nat.dvd_of_mod_eq_zero (Nat.pow_card_sub_one_sub_one_mod_card hprime hcop)
  have hiff : ((2^(p-1)-1)/p)%p=0 ↔ p^2 ∣ 2^(p-1)-1 := by
    rw [←Nat.dvd_iff_mod_eq_zero,Nat.dvd_div_iff_mul_dvd hdiv,pow_two]
  rw [prime_residue_eq p hp]
  exact not_congr hiff

/-- Exact nonzero classification at every index, including modulus2. -/
theorem nonzero_iff (n : ℕ) :
    residue n≠0 ↔ n=8 ∨
      ((n+1).Prime ∧ ¬(n+1)^2 ∣ 2^n-1) ∨
      ∃ p : ℕ, p.Prime ∧ 2 < p ∧ n+1=2*p := by
  classical
  constructor
  · intro hn
    rcases nonzero_support n hn with hp|⟨p,hp,he⟩|h8
    · by_cases h1 : n=1
      · subst n
        right
        left
        norm_num
      let : Fact (n+1).Prime := ⟨hp⟩
      have hp2 : 2 < n+1 := by have hh:=hp.two_le; omega
      have hnon : residue ((n+1)-1)≠0 := by simpa only [Nat.add_sub_cancel] using hn
      right
      left
      exact ⟨hp,by simpa only [Nat.add_sub_cancel] using (prime_nonzero_iff (n+1) hp2).mp hnon⟩
    · by_cases hp2 : p=2
      · have h3 : n=3 := by omega
        exact False.elim (hn (by simpa only [h3] using residue_three))
      right
      right
      exact ⟨p,hp,by have hh:=hp.two_le; omega,he⟩
    · exact Or.inl h8
  · rintro (h8|⟨hp,hw⟩|⟨p,hp,hp2,he⟩)
    · subst n
      rw [residue_eight]
      decide
    · by_cases h1 : n=1
      · subst n
        rw [residue_one]
        decide
      let : Fact (n+1).Prime := ⟨hp⟩
      have hp2 : 2 < n+1 := by have hh:=hp.two_le; omega
      have hnon := (prime_nonzero_iff (n+1) hp2).mpr (by simpa only [Nat.add_sub_cancel] using hw)
      simpa only [Nat.add_sub_cancel] using hnon
    · let : Fact p.Prime := ⟨hp⟩
      have hn : n=2*p-1 := by omega
      rw [hn,twice_prime_exact p hp2]
      omega


/-- Existential prime-index form, convenient for exact counting. -/
theorem nonzero_iff_exists (n : ℕ) :
    residue n≠0 ↔ n=1 ∨ n=8 ∨
      (∃ p : ℕ, p.Prime ∧ 2 < p ∧ n+1=2*p) ∨
      ∃ p : ℕ, p.Prime ∧ 2 < p ∧ ¬p^2 ∣ 2^(p-1)-1 ∧ n+1=p := by
  classical
  rw [nonzero_iff]
  constructor
  · rintro (h8|⟨hp,hw⟩|h2)
    · exact Or.inr (Or.inl h8)
    · by_cases h1 : n=1
      · exact Or.inl h1
      right
      right
      right
      refine ⟨n+1,hp,?_,?_,rfl⟩
      · have hh:=hp.two_le
        omega
      · simpa only [Nat.add_sub_cancel] using hw
    · exact Or.inr (Or.inr (Or.inl h2))
  · rintro (h1|h8|h2|⟨p,hp,hp2,hw,he⟩)
    · subst n
      right
      left
      norm_num
    · exact Or.inl h8
    · exact Or.inr (Or.inr h2)
    · right
      left
      refine ⟨by rw [he]; exact hp,?_⟩
      have hn : n=p-1 := by omega
      rw [he,hn]
      exact hw
end A091529Total

/-- The registered density conclusion, as a consequence of the exact support. -/
theorem OMA.solution : type_of% @OMA.S_oeis_a091529.main := by
  classical
  apply PrimeTwiceDensity.density_zero (fun n => OMA.S_oeis_a091529.residue n≠0) 9
  intro n hn
  rcases A091529Core.nonzero_support n hn with hp|h2|h8
  · exact Or.inr (Or.inl hp)
  · exact Or.inr (Or.inr h2)
  · exact Or.inl (by omega)

namespace A091529Count
open Finset

/-- Exact count for an arbitrary support with the prime/twice-prime classification. -/
theorem count_identity (P W : ℕ → Prop) [DecidablePred P] [DecidablePred W]
    (N : ℕ) (hN : 8≤N)
    (hc : ∀ n, P n ↔ n=1 ∨ n=8 ∨
      (∃ p, p.Prime ∧ 2<p ∧ n+1=2*p) ∨
      (∃ p, p.Prime ∧ 2<p ∧ ¬W p ∧ n+1=p)) :
    ((Icc 1 N).filter P).card +
      (((N+1).primesLE).filter (fun p => 2<p ∧ W p)).card =
      (N+1).primeCounting + ((N+1)/2).primeCounting := by
  classical
  let ps := (N+1).primesLE
  let gs := ps.filter (fun p => p=2 ∨ ¬W p)
  let ws := ps.filter (fun p => 2<p ∧ W p)
  let ts := (((N+1)/2).primesLE).erase 2
  let a := gs.image (fun p => p-1)
  let b := ts.image (fun p => 2*p-1)
  have gprop {p} (h : p∈gs) : p.Prime ∧ p≤N+1 ∧ (p=2 ∨ ¬W p) := by
    obtain ⟨h1,h2⟩ := mem_filter.mp h
    obtain ⟨h3,h4⟩ := Nat.mem_primesLE.mp h1
    exact ⟨h4,h3,h2⟩
  have tprop {p} (h : p∈ts) : p.Prime ∧ 2<p ∧ 2*p≤N+1 := by
    obtain ⟨hne,hp⟩ := mem_erase.mp h
    obtain ⟨hle,hprime⟩ := Nat.mem_primesLE.mp hp
    exact ⟨hprime,by have := hprime.two_le; omega,by omega⟩
  have hset : (Icc 1 N).filter P = (a∪b)∪{8} := by
    ext n
    constructor
    · intro hn
      obtain ⟨hnI,hnP⟩ := mem_filter.mp hn
      obtain ⟨hn1,hnN⟩ := mem_Icc.mp hnI
      rcases (hc n).mp hnP with h1 | h8 | ⟨p,hp,hp2,he⟩ | ⟨p,hp,hp2,hw,he⟩
      · apply mem_union_left
        apply mem_union_left
        exact mem_image.mpr ⟨2,mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨by omega,Nat.prime_two⟩,Or.inl rfl⟩,by omega⟩
      · exact mem_union_right _ (mem_singleton.mpr h8)
      · apply mem_union_left
        apply mem_union_right
        exact mem_image.mpr ⟨p,mem_erase.mpr ⟨by omega,Nat.mem_primesLE.mpr ⟨by omega,hp⟩⟩,by omega⟩
      · apply mem_union_left
        apply mem_union_left
        exact mem_image.mpr ⟨p,mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨by omega,hp⟩,Or.inr hw⟩,by omega⟩
    · intro hn
      rcases mem_union.mp hn with hab | h8
      · rcases mem_union.mp hab with ha | hb
        · obtain ⟨p,hp,he⟩ := mem_image.mp ha
          obtain ⟨hpprime,hple,hgood⟩ := gprop hp
          have hp2 := hpprime.two_le
          refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,(hc n).mpr ?_⟩
          rcases hgood with h2 | hw
          · exact Or.inl (by omega)
          · by_cases h2 : p=2
            · exact Or.inl (by omega)
            · exact Or.inr (Or.inr (Or.inr ⟨p,hpprime,by omega,hw,by omega⟩))
        · obtain ⟨p,hp,he⟩ := mem_image.mp hb
          obtain ⟨hpprime,hp2,hple⟩ := tprop hp
          exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,
            (hc n).mpr (Or.inr (Or.inr (Or.inl ⟨p,hpprime,hp2,by omega⟩)))⟩
      · have hn : n=8 := mem_singleton.mp h8
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,(hc n).mpr (Or.inr (Or.inl hn))⟩
  have hab : Disjoint a b := by
    apply disjoint_left.mpr
    intro n ha hb
    obtain ⟨p,hp,he⟩ := mem_image.mp ha
    obtain ⟨q,hq,hf⟩ := mem_image.mp hb
    obtain ⟨hpprime,hple,hgood⟩ := gprop hp
    obtain ⟨hqprime,hq2,hqle⟩ := tprop hq
    have heq : p=2*q := by have := hpprime.two_le; omega
    rw [heq] at hpprime
    exact Nat.not_prime_mul (by omega : 2≠1) (by omega : q≠1) hpprime
  have h8 : 8∉a∪b := by
    intro hh
    rcases mem_union.mp hh with ha | hb
    · obtain ⟨p,hp,he⟩ := mem_image.mp ha
      have hpprime := (gprop hp).1
      have heq : p=9 := by have := hpprime.two_le; omega
      norm_num [heq] at hpprime
    · obtain ⟨p,hp,he⟩ := mem_image.mp hb
      have := tprop hp
      omega
  have ha : a.card=gs.card := by
    apply card_image_of_injOn
    intro p hp q hq he
    have hp2 := (gprop hp).1.two_le
    have hq2 := (gprop hq).1.two_le
    change p-1=q-1 at he
    omega
  have hb : b.card=ts.card := by
    apply card_image_of_injOn
    intro p hp q hq he
    have hp2 := (tprop hp).2.1
    have hq2 := (tprop hq).2.1
    change 2*p-1=2*q-1 at he
    omega
  have hgw : gs.card+ws.card=ps.card := by
    have hw : ws=ps.filter (fun p => ¬(p=2 ∨ ¬W p)) := by
      ext p
      simp only [ws, mem_filter]
      constructor
      · rintro ⟨hp,hp2,hw⟩
        have hn : p≠2 := by omega
        exact ⟨hp,by tauto⟩
      · rintro ⟨hp,hw⟩
        have hp2 := (Nat.mem_primesLE.mp hp).2.two_le
        exact ⟨hp,by omega,by tauto⟩
    rw [hw]
    exact card_filter_add_card_filter_not _
  have ht : ts.card+1=((N+1)/2).primeCounting := by
    have h2 : 2∈((N+1)/2).primesLE := Nat.mem_primesLE.mpr ⟨by omega,Nat.prime_two⟩
    simpa only [ts, Nat.primesLE_card_eq_primeCounting] using card_erase_add_one h2
  have hpc : ps.card=(N+1).primeCounting := Nat.primesLE_card_eq_primeCounting _
  rw [hset, union_singleton, card_insert_of_notMem h8, card_union_of_disjoint hab, ha, hb]
  change gs.card+ts.card+1+ws.card = _
  omega
/-- Equivalent form counting odd primes explicitly. -/
theorem count_identity_odd (P W : ℕ → Prop) [DecidablePred P] [DecidablePred W]
    (N : ℕ) (hN : 8≤N)
    (hc : ∀ n, P n ↔ n=1 ∨ n=8 ∨
      (∃ p, p.Prime ∧ 2<p ∧ n+1=2*p) ∨
      (∃ p, p.Prime ∧ 2<p ∧ ¬W p ∧ n+1=p)) :
    ((Icc 1 N).filter P).card +
      (((N+1).primesLE).filter (fun p => Odd p ∧ W p)).card =
      (N+1).primeCounting + ((N+1)/2).primeCounting := by
  have he : (((N+1).primesLE).filter (fun p => Odd p ∧ W p)) =
      (((N+1).primesLE).filter (fun p => 2<p ∧ W p)) := by
    ext p
    simp only [mem_filter]
    constructor
    · rintro ⟨hp,ho,hw⟩
      have hp2 := (Nat.mem_primesLE.mp hp).2.two_le
      obtain ⟨t,ht⟩ := ho
      exact ⟨hp,by omega,hw⟩
    · rintro ⟨hp,hp2,hw⟩
      exact ⟨hp,(Nat.mem_primesLE.mp hp).2.odd_of_ne_two (by omega),hw⟩
  rw [he]
  exact count_identity P W N hN hc
end A091529Count

namespace A091529Count
open Finset OMA.S_oeis_a091529

/-- The exact support count differs from the prime/twice-prime count only by
odd Wieferich primes. The exceptional index8 compensates for prime2. -/
theorem residue_count_identity (N : ℕ) (hN : 8≤N) :
    ((Icc 1 N).filter (fun n => residue n≠0)).card +
      (((N+1).primesLE).filter (fun p => Odd p ∧ p^2 ∣ 2^(p-1)-1)).card =
      (N+1).primeCounting+((N+1)/2).primeCounting := by
  classical
  exact count_identity_odd (fun n => residue n≠0)
    (fun p => p^2 ∣ 2^(p-1)-1) N hN A091529Total.nonzero_iff_exists

/-- Interval-filter version with every prime condition visible. -/
theorem residue_count_interval (N : ℕ) (hN : 8≤N) :
    ((Icc 1 N).filter (fun n => residue n≠0)).card +
      ((Icc 1 (N+1)).filter (fun p => p.Prime ∧ Odd p ∧ p^2 ∣ 2^(p-1)-1)).card =
      (N+1).primeCounting+((N+1)/2).primeCounting := by
  classical
  have he : ((Icc 1 (N+1)).filter (fun p => p.Prime ∧ Odd p ∧ p^2 ∣ 2^(p-1)-1)) =
      (((N+1).primesLE).filter (fun p => Odd p ∧ p^2 ∣ 2^(p-1)-1)) := by
    ext p
    simp only [mem_filter, mem_Icc, Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨hp1,hpN⟩,hp,ho,hw⟩
      exact ⟨⟨hpN,hp⟩,ho,hw⟩
    · rintro ⟨⟨hpN,hp⟩,ho,hw⟩
      exact ⟨⟨hp.one_le,hpN⟩,hp,ho,hw⟩
  rw [he]
  exact residue_count_identity N hN
end A091529Count

/-! Exact finite classification of the first two Wieferich-prime exceptions.
The binary modular exponentiation and its correctness proof are due to @Raimo33. -/
namespace A091529Finite
open A091529Total OMA.S_oeis_a091529

-- Binary modular exponentiation and its proof are due to @Raimo33.
def powMod (a e m : ℕ) : ℕ :=
  if h : e = 0 then 1 % m
  else
    let half := powMod a (e / 2) m
    let sq := (half * half) % m
    if e % 2 = 0 then sq else (sq * a) % m
termination_by e
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

theorem powMod_eq (a e m : ℕ) : powMod a e m = a ^ e % m := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    unfold powMod
    split_ifs with h0 heven
    · subst h0; simp
    · have hlt : e / 2 < e := Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by decide)
      rw [ih (e / 2) hlt]
      have he : e = e / 2 + e / 2 := by omega
      conv_rhs => rw [he, pow_add, Nat.mul_mod]
    · have hlt : e / 2 < e := Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by decide)
      rw [ih (e / 2) hlt]
      have he : e = e / 2 + e / 2 + 1 := by omega
      dsimp only
      conv_rhs => rw [he, pow_succ, pow_add]
      rw [← Nat.mul_mod (a ^ (e / 2)) (a ^ (e / 2)) m,
          Nat.mul_mod (a ^ (e / 2) * a ^ (e / 2) % m) a m, Nat.mod_mod, ← Nat.mul_mod]

theorem criterion (p : ℕ) (h : 2 < p) :
    p^2 ∣ 2^(p-1)-1 ↔ (2:ℕ)^(p-1)%(p^2)=1 := by
  have hpos : 1 ≤ (2:ℕ)^(p-1) := Nat.one_le_pow _ _ (by decide)
  have hsq : 1 < p^2 := by nlinarith
  rw [← Nat.modEq_iff_dvd' hpos]
  simp only [Nat.ModEq,Nat.mod_eq_of_lt hsq,eq_comm]



private theorem checked :
    (List.range 3512).all (fun m => decide
      (3≤ m → (powMod 2 (m-1) (m^2)=1 ↔ m=1093 ∨ m=3511)))=true := by
  decide +kernel

/-- No primality assumption is needed for this stronger finite arithmetic certificate. -/
theorem wieferich_iff (m : ℕ) (hm : 3≤ m) (hmax : m≤3511) :
    m^2 ∣ 2^(m-1)-1 ↔ m=1093 ∨ m=3511 := by
  have h := (List.all_eq_true.mp checked) m (List.mem_range.mpr (by omega))
  have hc := (of_decide_eq_true h) hm
  rw [powMod_eq] at hc
  exact (criterion m (by omega)).trans hc

/-- Among odd prime moduli through3511, precisely1093 and3511 give zero residues. -/
theorem odd_prime_zero_iff (p : ℕ) (hp : p.Prime) (hp2 : 2< p) (hmax : p≤3511) :
    residue (p-1)=0 ↔ p=1093 ∨ p=3511 := by
  let : Fact p.Prime := ⟨hp⟩
  have h := prime_nonzero_iff p hp2
  have hw := wieferich_iff p (by omega) hmax
  constructor
  · intro hz
    apply hw.mp
    by_contra hh
    exact (h.mpr hh) hz
  · intro he
    by_contra hz
    exact (h.mp hz) (hw.mpr he)

theorem examples : residue 1092=0 ∧ residue 3510=0 := by
  constructor
  · exact (odd_prime_zero_iff 1093 (by norm_num) (by decide) (by decide)).mpr (Or.inl rfl)
  · exact (odd_prime_zero_iff 3511 (by norm_num) (by decide) (by decide)).mpr (Or.inr rfl)

/-- These are exactly the first two odd prime moduli with vanishing residue. -/
theorem first_two_prime_moduli :
    IsLeast {p : ℕ | p.Prime ∧ 2< p ∧ residue (p-1)=0} 1093 ∧
      IsLeast {p : ℕ | p.Prime ∧ 1093< p ∧ residue (p-1)=0} 3511 := by
  constructor
  · refine ⟨⟨by norm_num,by decide,examples.1⟩,?_⟩
    rintro p ⟨hp,hp2,hz⟩
    by_cases hmax : p≤3511
    · have he := (odd_prime_zero_iff p hp hp2 hmax).mp hz
      omega
    · omega
  · refine ⟨⟨by norm_num,by decide,examples.2⟩,?_⟩
    rintro p ⟨hp,hp2,hz⟩
    by_cases hmax : p≤3511
    · have he := (odd_prime_zero_iff p hp (by omega) hmax).mp hz
      omega
    · omega
end A091529Finite

open Finset OMA.S_oeis_a091529 A091529Count
namespace A091529Finite
open Finset OMA.S_oeis_a091529

/-- Literal endpoint corrections to the exact support count through index3510. -/
theorem count_add_correction (N : ℕ) (hN : 8≤ N) (hmax : N≤3510) :
    ((Icc 1 N).filter (fun n => residue n≠0)).card +
      (if 1092≤ N then 1 else 0)+(if 3510≤ N then 1 else 0) =
      (N+1).primeCounting+((N+1)/2).primeCounting := by
  classical
  have hset : (((N+1).primesLE).filter (fun p => Odd p ∧ p^2 ∣ 2^(p-1)-1)) =
      ({1093,3511} : Finset ℕ).filter (fun p => p≤ N+1) := by
    ext p
    simp only [mem_filter,Nat.mem_primesLE,mem_insert,mem_singleton]
    constructor
    · rintro ⟨⟨hpN,hp⟩,ho,hw⟩
      have hp3 : 3≤ p := by
        have hp2 := hp.two_le
        obtain ⟨k,hk⟩ := ho
        omega
      exact ⟨(wieferich_iff p hp3 (by omega)).mp hw,hpN⟩
    · rintro ⟨he,hpN⟩
      rcases he with rfl | rfl
      · exact ⟨⟨hpN,by norm_num⟩,by norm_num,
          (wieferich_iff 1093 (by decide) (by decide)).mpr (Or.inl rfl)⟩
      · exact ⟨⟨hpN,by norm_num⟩,by norm_num,
          (wieferich_iff 3511 (by decide) (by decide)).mpr (Or.inr rfl)⟩
  have hc : ((((N+1).primesLE).filter (fun p => Odd p ∧ p^2 ∣ 2^(p-1)-1)).card) =
      (if 1092≤ N then 1 else 0)+(if 3510≤ N then 1 else 0) := by
    rw [hset]
    have ha : 1093≤ N+1 ↔ 1092≤ N := by omega
    have hb : 3511≤ N+1 ↔ 3510≤ N := by omega
    rw [card_filter,Finset.sum_insert (by decide : (1093:ℕ)∉({3511}:Finset ℕ)),Finset.sum_singleton]
    simp only [ha,hb]
  have h := A091529Count.residue_count_identity N hN
  rw [hc] at h
  omega

/-- The correction is0 below1092,1 from1092 through3509, and2 at3510. -/
theorem count_correction (N : ℕ) (hN : 8≤ N) (hmax : N≤3510) :
    ((Icc 1 N).filter (fun n => residue n≠0)).card =
      (N+1).primeCounting+((N+1)/2).primeCounting -
        (if N<1092 then 0 else if N<3510 then 1 else 2) := by
  have h := count_add_correction N hN hmax
  split_ifs at h ⊢ <;> omega
end A091529Finite

