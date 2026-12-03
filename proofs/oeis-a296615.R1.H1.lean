import OMAReductions.R_oeis_a296615_R1

/-!
Proof of the admissibility, freshness, and greedy properties of A296615.
Rémy Sigrist proposed this sequence and its permutation conjecture (OEIS A296615).
Sudharsan Rajendiran supplied the registered statement.
Registered reduction credit: @perturbedmuffin.
Formalization by @follperson with OpenAI Codex.
The cube-XOR map is injective, so its infinite range avoids every finite history;
the natural-number infimum therefore selects an admissible fresh positive term.
If a positive value is missed, every binary congruence class contains arbitrarily
large missed values. Thus it suffices to eventually cover one such class.
-/

namespace CubeXor
open OMA.S_oeis_a296615

lemma admissible_nonempty (l : List ℕ) :
    {m : ℕ | 0 < m ∧ m ∉ l ∧ ∃ j : ℕ, l.headD 0 ^^^ m = j^3}.Nonempty := by
  have hinj : Function.Injective (fun j : ℕ => l.headD 0 ^^^ j^3) := by
    intro j k h
    have he := congrArg (fun x : ℕ => l.headD 0 ^^^ x) h
    simp only [Nat.xor_xor_cancel_left] at he
    exact Nat.pow_left_injective (by decide : (3 : ℕ) ≠ 0) he
  obtain ⟨m, ⟨j, rfl⟩, hm⟩ := (Set.infinite_range_of_injective hinj).exists_notMem_finset
    (insert 0 l.toFinset)
  simp only [Finset.mem_insert, List.mem_toFinset, not_or] at hm
  refine ⟨_, Nat.pos_of_ne_zero hm.1, hm.2, j, ?_⟩
  exact Nat.xor_xor_cancel_left _ _

lemma next_spec (l : List ℕ) :
    0 < next l ∧ next l ∉ l ∧ ∃ j : ℕ, l.headD 0 ^^^ next l = j^3 :=
  Nat.sInf_mem (admissible_nonempty l)

lemma next_le (l : List ℕ) {m : ℕ} (hm : 0 < m) (hf : m ∉ l)
    (hc : ∃ j : ℕ, l.headD 0 ^^^ m = j^3) : next l ≤ m :=
  Nat.sInf_le ⟨hm, hf, hc⟩

lemma terms_length (n : ℕ) : (terms n).length = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [terms, List.length_cons, ih]

lemma a_succ (n : ℕ) : a (n+1) = (terms n).headD 0 := by
  rw [a, if_neg (by omega), Nat.add_sub_cancel, terms, List.reverse_cons]
  rw [List.getD_append _ _ _ _ (by simp only [List.length_reverse, terms_length]; omega)]
  rw [List.getD_reverse n (by rw [terms_length]; omega)]
  simp only [terms_length, Nat.add_sub_cancel, Nat.sub_self]
  cases n with
  | zero => rfl
  | succ n => rfl

lemma a_one : a 1 = 1 := by rw [show 1=0+1 from rfl, a_succ]; rfl

lemma a_next (n : ℕ) : a (n+2) = next (terms n) := by
  rw [show n+2=(n+1)+1 by omega, a_succ]
  rfl

lemma a_mem_terms {i k : ℕ} (hi : 1 ≤ i) (hik : i ≤ k+1) : a i ∈ terms k := by
  induction k with
  | zero =>
    have he : i=1 := by omega
    subst i
    simp [terms, a_one]
  | succ k ih =>
    by_cases he : i=k+2
    · subst i; rw [a_next]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih (by omega))

lemma a_pos {i : ℕ} (hi : 1 ≤ i) : 0 < a i := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  cases n with
  | zero => simpa only [a_one] using (by decide : 0 < (1 : ℕ))
  | succ n => simpa only [Nat.succ_eq_add_one, Nat.add_assoc, a_next] using (next_spec (terms n)).1

lemma a_fresh {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) : a i ≠ a j := by
  have hj : 2 ≤ j := by omega
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hj
  have he : j=k+2 := by omega
  rw [he] at hij ⊢
  rw [a_next]
  intro eq
  exact (next_spec (terms k)).2.1 (eq ▸ a_mem_terms hi (by omega))

lemma a_injective : Set.InjOn a {n : ℕ | 1 ≤ n} := by
  intro i hi j hj he
  rcases lt_trichotomy i j with h | h | h
  · exact False.elim (a_fresh hi h he)
  · exact h
  · exact False.elim (a_fresh hj h he.symm)

lemma terms_mem_range {m k : ℕ} (hm : m ∈ terms k) : m ∈ Set.range a := by
  induction k with
  | zero =>
    have he : m=1 := by simpa only [terms, List.mem_singleton] using hm
    exact ⟨1, a_one.trans he.symm⟩
  | succ k ih =>
    rcases List.mem_cons.mp hm with he | he
    · exact ⟨k+2, (a_next k).trans he.symm⟩
    · exact ih he

theorem h1 : OMA.R_oeis_a296615_R1.H1 := by
  refine ⟨?_, a_injective, ?_⟩
  · intro n hn; exact a_pos hn
  · intro n m hn hm hmissing hc
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [Nat.succ_eq_add_one, show k+1+1=k+2 by omega, a_next]
    apply next_le (terms k) (by omega)
    · intro hf; exact hmissing (terms_mem_range hf)
    · simpa only [Nat.succ_eq_add_one, a_succ] using hc

end CubeXor

theorem OMA.solution : OMA.R_oeis_a296615_R1.H1 := CubeXor.h1

namespace CubeXor

/-- Cubing is surjective on odd residues modulo every power of two. -/
theorem odd_cube_residue (r k : ℕ) (hr : Odd r) :
    ∃ j : ℕ, j^3 % 2^k = r % 2^k := by
  cases k with
  | zero => exact ⟨0,by simp only [pow_zero, Nat.mod_one]⟩
  | succ k =>
    let x : (ZMod (2^(k+1)))ˣ := ZMod.unitOfCoprime r (hr.coprime_two_right.pow_right _)
    have hcard : Nat.Coprime 3 (Fintype.card (ZMod (2^(k+1)))ˣ) := by
      rw [ZMod.card_units_eq_totient,Nat.totient_prime_pow_succ Nat.prime_two]
      simpa using (show Nat.Coprime 3 2 by decide).pow_right k
    have hc : Nat.Coprime 3 (orderOf x) := Nat.Coprime.of_dvd_right (orderOf_dvd_card (x:=x)) hcard
    obtain ⟨a,ha⟩ := exists_pow_eq_self_of_coprime hc
    let y := x^a
    have hy : y^3=x := by
      dsimp only [y]
      rw [← pow_mul,Nat.mul_comm a 3,pow_mul]
      exact ha
    refine ⟨(y : ZMod (2^(k+1))).val, ?_⟩
    apply (ZMod.natCast_eq_natCast_iff _ _ (2^(k+1))).mp
    push_cast
    rw [ZMod.natCast_zmod_val]
    have h := congrArg (fun z : (ZMod (2^(k+1)))ˣ => (z : ZMod (2^(k+1)))) hy
    simpa [x] using h

/-- Adding multiples of the modulus yields arbitrarily large cube witnesses. -/
theorem odd_cube_residue_large (r k L : ℕ) (hr : Odd r) :
    ∃ j : ℕ, L ≤ j ∧ j^3 % 2^k = r % 2^k := by
  obtain ⟨j,hj⟩ := odd_cube_residue r k hr
  refine ⟨j+2^k*L,?_,?_⟩
  · have hp : 1 ≤ 2^k := Nat.one_le_pow _ _ (by decide)
    nlinarith
  · simpa [Nat.pow_mod,Nat.add_mod,Nat.mul_mod] using hj

/-- XOR with cubes reaches every residue of parity opposite to m arbitrarily late. -/
theorem xor_cube_residue_large (m s k L : ℕ) (hpar : m%2 ≠ s%2) :
    ∃ j : ℕ, L ≤ j ∧ (m ^^^ j^3) % 2^k = s % 2^k := by
  have hr : Odd (m ^^^ s) := by
    rw [Nat.odd_iff,Nat.xor_mod_two_eq_one]
    have hm := Nat.mod_lt m (by decide : 0<2)
    have hs := Nat.mod_lt s (by decide : 0<2)
    omega
  obtain ⟨j,hL,hj⟩ := odd_cube_residue_large (m ^^^ s) k L hr
  refine ⟨j,hL,?_⟩
  calc
    (m ^^^ j^3)%2^k = m%2^k ^^^ (j^3)%2^k := Nat.xor_mod_two_pow
    _ = m%2^k ^^^ (m ^^^ s)%2^k := by rw [hj]
    _ = (m ^^^ (m ^^^ s))%2^k := Nat.xor_mod_two_pow.symm
    _ = s%2^k := by rw [Nat.xor_xor_cancel_left]
end CubeXor

namespace CubeXorHoles
open Filter Finset

/-- Distinct cube masks give distinct XOR neighbours, hence eventually leave every finite interval. -/
theorem cube_xor_tendsto (m : ℕ) : Tendsto (fun j : ℕ => m ^^^ j^3) atTop atTop := by
  apply Function.Injective.nat_tendsto_atTop
  intro i j he
  have h := congrArg (fun z => m ^^^ z) he
  simp only [Nat.xor_xor_cancel_left] at h
  exact Nat.pow_left_injective (by decide : 3 ≠ 0) h

/-- If the path misses m, it also misses every sufficiently large cube neighbour of m. -/
theorem eventually_missing (a : ℕ → ℕ) (ha : Set.InjOn a {n : ℕ | 1 ≤ n})
    (greedy : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → m ∉ Set.range a →
      (∃ j : ℕ, a n ^^^ m = j^3) → a (n+1) ≤ m)
    (m : ℕ) (hm : 1 ≤ m) (hmiss : m ∉ Set.range a) :
    ∀ᶠ j : ℕ in atTop, m ^^^ j^3 ∉ Set.range a := by
  have hstep : Function.Injective (fun n : ℕ => a (n+1)) := by
    intro i j h
    have hi : 1 ≤ i+1 := by omega
    have hj : 1 ≤ j+1 := by omega
    have hij := ha hi hj h
    omega
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((tendsto_atTop.1 hstep.nat_tendsto_atTop) (m+1))
  let M := (range (N+1)).sup a
  filter_upwards [(tendsto_atTop.1 (cube_xor_tendsto m)) (M+1)] with j hj
  rintro ⟨n,han⟩
  by_cases hn : n ≤ N
  · have hx : a n ≤ M := le_sup (f:=a) (mem_range.mpr (by omega : n < N+1))
    omega
  · have hn1 : 1 ≤ n := by omega
    have hx := greedy n m hn1 hm hmiss ⟨j,by rw [han, Nat.xor_comm _ m,Nat.xor_xor_cancel_left]⟩
    have hy := hN n (by omega)
    omega

/-- Any fixed finite set of missed positive values has all its sufficiently large
cube translates missing at the same time. -/
theorem finite_translate (a : ℕ → ℕ) (ha : Set.InjOn a {n : ℕ | 1 ≤ n})
    (greedy : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → m ∉ Set.range a →
      (∃ j : ℕ, a n ^^^ m = j^3) → a (n+1) ≤ m)
    (S : Finset ℕ) (hS : ∀ m ∈ S, 1 ≤ m ∧ m ∉ Set.range a) :
    ∀ᶠ j : ℕ in atTop, ∀ m ∈ S, m ^^^ j^3 ∉ Set.range a := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert m S hm ih =>
    have h := hS m (mem_insert_self _ _)
    filter_upwards [eventually_missing a ha greedy m h.1 h.2,
      ih (fun n hn => hS n (mem_insert_of_mem hn))] with j hj hk
    simpa only [mem_insert,forall_eq_or_imp] using And.intro hj hk

end CubeXorHoles

namespace CubeXorHoles
open Filter

theorem opposite_missing (a : ℕ → ℕ) (ha : Set.InjOn a {n : ℕ | 1 ≤ n})
    (greedy : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → m ∉ Set.range a →
      (∃ j : ℕ, a n ^^^ m = j^3) → a (n+1) ≤ m)
    (m : ℕ) (hm : 1 ≤ m) (hmiss : m ∉ Set.range a)
    (s k M : ℕ) (hs : m%2 ≠ s%2) :
    ∃ v : ℕ, M ≤ v ∧ v%2^k=s%2^k ∧ v ∉ Set.range a := by
  obtain ⟨L,hL⟩ := eventually_atTop.1 ((eventually_missing a ha greedy m hm hmiss).and
    (tendsto_atTop.1 (cube_xor_tendsto m) M))
  obtain ⟨j,hj,hres⟩ := CubeXor.xor_cube_residue_large m s k L hs
  exact ⟨_,(hL j hj).2,hres,(hL j hj).1⟩

/-- As soon as one positive number is missed, arbitrarily large numbers are
missed in every congruence class modulo every power of two. -/
theorem every_class_missing (a : ℕ → ℕ) (ha : Set.InjOn a {n : ℕ | 1 ≤ n})
    (greedy : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → m ∉ Set.range a →
      (∃ j : ℕ, a n ^^^ m = j^3) → a (n+1) ≤ m)
    (m : ℕ) (hm : 1 ≤ m) (hmiss : m ∉ Set.range a) (s k M : ℕ) :
    ∃ v : ℕ, M ≤ v ∧ v%2^k=s%2^k ∧ v ∉ Set.range a := by
  by_cases h : m%2 = s%2
  · obtain ⟨v,hv,hpar,hout⟩ := opposite_missing a ha greedy m hm hmiss (m+1) 1 1 (by omega)
    rw [pow_one] at hpar
    exact opposite_missing a ha greedy v hv hout s k M (by omega)
  · exact opposite_missing a ha greedy m hm hmiss s k M h

/-- The surjectivity question is equivalent to eventual coverage of a single
binary congruence class. -/
theorem coverage_iff (a : ℕ → ℕ) (hzero : a 0 = 0)
    (hmaps : Set.MapsTo a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m})
    (ha : Set.InjOn a {n : ℕ | 1 ≤ n})
    (greedy : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → m ∉ Set.range a →
      (∃ j : ℕ, a n ^^^ m = j^3) → a (n+1) ≤ m) :
    Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} ↔
      ∃ k s M : ℕ, ∀ v : ℕ, M ≤ v → v%2^k=s%2^k → v ∈ Set.range a := by
  constructor
  · intro h
    refine ⟨1,0,1,?_⟩
    intro v hv _
    obtain ⟨n,_,hn⟩ := h.surjOn hv
    exact ⟨_,hn⟩
  · rintro ⟨k,s,M,cover⟩
    refine ⟨hmaps,ha,?_⟩
    intro m hm
    change 1 ≤ m at hm
    by_cases hx : m ∈ Set.range a
    · obtain ⟨n,hn⟩ := hx
      refine ⟨n,?_,hn⟩
      change 1 ≤ n
      by_contra! hz
      have hn' : n=0 := by omega
      rw [hn',hzero] at hn
      omega
    · obtain ⟨v,hv,hr,hv'⟩ := every_class_missing a ha greedy m hm hx s k M
      exact False.elim (hv' (cover v hv hr))
end CubeXorHoles

namespace CubeXorHoles
open Filter Finset

theorem many_missing (a : ℕ → ℕ) (ha : Set.InjOn a {n : ℕ | 1 ≤ n})
    (greedy : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → m ∉ Set.range a →
      (∃ j : ℕ, a n ^^^ m = j^3) → a (n+1) ≤ m)
    (m : ℕ) (hm : 1 ≤ m) (hmiss : m ∉ Set.range a) (K : ℕ) :
    ∃ S : Finset ℕ, S.card = K ∧ ∀ n ∈ S, 1 ≤ n ∧ n ∉ Set.range a := by
  induction K with
  | zero => exact ⟨∅,rfl,by simp⟩
  | succ K ih =>
    obtain ⟨S,hcard,hS⟩ := ih
    obtain ⟨v,hv,_,hout⟩ := every_class_missing a ha greedy m hm hmiss 0 0 (S.sup id+1)
    have hn : v ∉ S := by
      intro hx
      have hl : v ≤ S.sup id := le_sup (f:=id) hx
      omega
    refine ⟨insert v S,by simp [hn,hcard],?_⟩
    intro x hx
    rcases mem_insert.mp hx with rfl | h
    · exact ⟨by omega,hout⟩
    · exact hS x h
end CubeXorHoles

namespace CubePacking
open Finset

lemma xor_le_add (a b : ℕ) : a ^^^ b ≤ a+b := by
  induction a using Nat.binaryRec' generalizing b with
  | zero => simp
  | bit ba a ha ih =>
    induction b using Nat.binaryRec' with
    | zero => simp
    | bit bb b hb ihb =>
      have h := ih b
      rw [Nat.xor_bit]
      cases ba <;> cases bb <;> simp [Nat.bit] <;> omega

lemma le_xor_add (a x : ℕ) : x ≤ (a ^^^ x)+a := by
  simpa [Nat.xor_xor_cancel_left,Nat.add_comm] using xor_le_add a (a ^^^ x)

/-- Cube gaps separate all XOR perturbations of size less than L. -/
theorem cube_xor_injective (L : ℕ) (hL : 1 ≤ L) (m n j k : ℕ)
    (hm : m<L) (hn : n<L) (hj : L≤j) (hk : L≤k)
    (he : m ^^^ j^3 = n ^^^ k^3) : m=n ∧ j=k := by
  have h1 : j^3 ≤ k^3+n+m := by
    have h := le_xor_add m (j^3)
    have h' := xor_le_add n (k^3)
    rw [he] at h
    omega
  have h2 : k^3 ≤ j^3+m+n := by
    have h := le_xor_add n (k^3)
    have h' := xor_le_add m (j^3)
    rw [←he] at h
    omega
  have hjk : j=k := by
    rcases lt_trichotomy j k with h | h | h
    · have hc : (j+1)^3 ≤ k^3 := Nat.pow_le_pow_left (by omega) 3
      nlinarith [Nat.zero_le (j^2)]
    · exact h
    · have hc : (k+1)^3 ≤ j^3 := Nat.pow_le_pow_left (by omega) 3
      nlinarith [Nat.zero_le (k^2)]
  subst k
  have hmn : m=n := Nat.xor_left_injective he
  exact ⟨hmn,rfl⟩

/-- Packing S translated by cubes gives |S| L distinct holes below9L³. -/
theorem holes_count (H : ℕ → Prop) [DecidablePred H] (S : Finset ℕ) (L : ℕ)
    (hL : 1≤L) (hS : ∀ m ∈ S, m<L)
    (hforce : ∀ m ∈ S, ∀ j ∈ Ico L (2*L), H (m ^^^ j^3)) :
    S.card*L ≤ ((range (9*L^3)).filter H).card := by
  let T := S ×ˢ Ico L (2*L)
  let f := fun z : ℕ×ℕ => z.1 ^^^ z.2^3
  have hinj : Set.InjOn f (↑T : Set (ℕ×ℕ)) := by
    rintro ⟨m,j⟩ hx ⟨n,k⟩ hy he
    obtain ⟨hm,hj⟩ := mem_product.mp hx
    obtain ⟨hn,hk⟩ := mem_product.mp hy
    obtain ⟨hmn,hjk⟩ := cube_xor_injective L hL m n j k
      (hS m hm) (hS n hn) (mem_Ico.mp hj).1 (mem_Ico.mp hk).1 he
    exact Prod.ext hmn hjk
  have hcard : (T.image f).card = S.card*L := by
    rw [card_image_iff.mpr hinj]
    dsimp only [T]
    rw [card_product,Nat.card_Ico]
    congr 1
    omega
  rw [←hcard]
  apply card_le_card
  intro x hx
  obtain ⟨⟨m,j⟩,hz,rfl⟩ := mem_image.mp hx
  obtain ⟨hm,hj⟩ := mem_product.mp hz
  apply mem_filter.mpr
  constructor
  · apply mem_range.mpr
    have hx := xor_le_add m (j^3)
    have hm' := hS m hm
    have hj' := (mem_Ico.mp hj).2
    have hc : j^3 ≤ (2*L)^3 := Nat.pow_le_pow_left (by omega) 3
    have hL3 : L≤L^3 := by simpa using Nat.pow_le_pow_right (by omega : 0<L) (by decide : 1≤3)
    dsimp only [f]
    nlinarith
  · exact hforce m hm j hj
end CubePacking

namespace CubeXorHoles
open Filter Finset Classical

/-- The block confinement argument is from the parent reduction by @perturbedmuffin. -/
lemma xor_in_octal_block (m r j : ℕ) (hm : m < 8^r) (hj : j ∈ Ico (2^r) (2*(2^r))) :
    m ^^^ j^3 ∈ Ico (8^r) (8^(r+1)) := by
  have hCube (k : ℕ) : ((2 : ℕ)^k)^3=8^k := by
    rw [←pow_mul,mul_comm k 3,pow_mul]; norm_num
  have hPower (k : ℕ) : (8 : ℕ)^k=2^(3*k) := by rw [pow_mul]; norm_num
  obtain ⟨hlo,hhi⟩ := mem_Ico.mp hj
  have hhi' : j < 2^(r+1) := by rwa [pow_succ,Nat.mul_comm]
  have hLow : 8^r ≤ j^3 := hCube r ▸ Nat.pow_le_pow_left hlo 3
  have hHigh : j^3 < 8^(r+1) := hCube (r+1) ▸ Nat.pow_lt_pow_left hhi' (by decide)
  have hmHigh : m < 8^(r+1) := hm.trans (Nat.pow_lt_pow_right (by decide) (by omega))
  refine mem_Ico.mpr ⟨?_,?_⟩
  · by_contra! h
    rw [hPower] at hm h
    have ht := Nat.xor_lt_two_pow hm h
    rw [Nat.xor_xor_cancel_left,←hPower] at ht
    omega
  · rw [hPower] at hmHigh hHigh ⊢
    exact Nat.xor_lt_two_pow hmHigh hHigh

/-- Any missed positive value forces an arbitrarily large multiple of 2^r
misses in every sufficiently late octal block. -/
theorem block_growth (a : ℕ → ℕ) (ha : Set.InjOn a {n : ℕ | 1 ≤ n})
    (greedy : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → m ∉ Set.range a →
      (∃ j : ℕ, a n ^^^ m = j^3) → a (n+1) ≤ m)
    (m : ℕ) (hm : 1 ≤ m) (hmiss : m ∉ Set.range a) (K : ℕ) :
    ∀ᶠ r : ℕ in atTop, K*2^r ≤
      ((Ico (8^r) (8^(r+1))).filter (fun v => v ∉ Set.range a)).card := by
  classical
  obtain ⟨S,hK,hS⟩ := many_missing a ha greedy m hm hmiss K
  obtain ⟨J,hJ⟩ := eventually_atTop.1 (finite_translate a ha greedy S hS)
  filter_upwards [eventually_ge_atTop (max J (S.sup id+1))] with r hr
  have hr' : r < 2^r := Nat.lt_pow_self (by decide)
  have hbound (v : ℕ) (hv : v ∈ S) : v < 2^r := by
    have h := le_sup (s:=S) (f:=id) hv
    change v ≤ S.sup id at h
    omega
  let H (v : ℕ) := v ∈ Ico (8^r) (8^(r+1)) ∧ v ∉ Set.range a
  have hforce (v : ℕ) (hv : v ∈ S) (j : ℕ) (hj : j ∈ Ico (2^r) (2*(2^r))) : H (v ^^^ j^3) := by
    have hjlo := (mem_Ico.mp hj).1
    exact ⟨xor_in_octal_block v r j ((hbound v hv).trans_le (Nat.pow_le_pow_left (by decide) r)) hj,
      hJ j (by omega) v hv⟩
  have hc := CubePacking.holes_count H S (2^r) (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero r (by decide))) hbound hforce
  rw [← hK]
  apply hc.trans
  apply card_le_card
  intro x hx
  exact mem_filter.mpr (mem_filter.mp hx).2

end CubeXorHoles

namespace CubeXorHoles
open Classical Filter Finset

/-- Boundedness along an unbounded subsequence of octal blocks already suffices.
The multiplicative bound K can be any fixed natural number. -/
theorem bounded_blocks_iff (a : ℕ → ℕ) (hzero : a 0=0)
    (hmaps : Set.MapsTo a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m})
    (ha : Set.InjOn a {n : ℕ | 1 ≤ n})
    (greedy : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → m ∉ Set.range a →
      (∃ j : ℕ, a n ^^^ m = j^3) → a (n+1) ≤ m) :
    Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} ↔
      ∃ K : ℕ, ∀ R : ℕ, ∃ r : ℕ, R ≤ r ∧
        ((Ico (8^r) (8^(r+1))).filter (fun n => n ∉ Set.range a)).card ≤ K*2^r := by
  constructor
  · intro h
    refine ⟨0,fun R => ⟨R,le_rfl,?_⟩⟩
    have hz : ((Ico (8^R) (8^(R+1))).filter (fun n => n ∉ Set.range a)) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro n hn
      obtain ⟨hi,hm⟩ := mem_filter.mp hn
      have hpos : 1 ≤ n := (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero R (by decide : (8:ℕ)≠0))).trans (mem_Ico.mp hi).1
      obtain ⟨i,_,he⟩ := h.surjOn hpos
      exact hm ⟨i,he⟩
    rw [hz,card_empty,zero_mul]
  · rintro ⟨K,hK⟩
    apply (coverage_iff a hzero hmaps ha greedy).mpr
    refine ⟨0,0,1,?_⟩
    intro n hn _
    by_contra hm
    obtain ⟨R,hR⟩ := eventually_atTop.1 (block_growth a ha greedy n hn hm (K+1))
    obtain ⟨r,hr,hcount⟩ := hK R
    have hle := (hR r hr).trans hcount
    rw [Nat.add_mul,one_mul] at hle
    have hpos : 0 < 2^r := pow_pos (by decide) _
    omega
end CubeXorHoles

namespace CubeXor
open OMA.S_oeis_a296615

/-- Eventual coverage of one congruence class modulo a power of two is
necessary and sufficient for the permutation conjecture. -/
theorem permutation_iff_class_coverage :
    Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} ↔
      ∃ k s M : ℕ, ∀ v : ℕ, M ≤ v → v%2^k=s%2^k → v ∈ Set.range a :=
  CubeXorHoles.coverage_iff a (by simp [a]) h1.1 h1.2.1 h1.2.2

open Classical Finset in
/-- Equivalently, the number of missing terms in octal block r is at most a
fixed multiple of 2^r along an unbounded sequence of r. -/
theorem permutation_iff_bounded_misses :
    Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} ↔
      ∃ K : ℕ, ∀ R : ℕ, ∃ r : ℕ, R ≤ r ∧
        ((Ico (8^r) (8^(r+1))).filter (fun n => n ∉ Set.range a)).card ≤ K*2^r :=
  CubeXorHoles.bounded_blocks_iff a (by simp [a]) h1.1 h1.2.1 h1.2.2

end CubeXor
