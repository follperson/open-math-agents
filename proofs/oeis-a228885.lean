import OMAStatements.S_oeis_a228885

/-!
# Determinant and rational rank of the coprime-sum matrix

Zhi-Wei Sun and Ridouane Oudra proposed the determinant formula. @Volkopat
formalized the first proof by Fourier analysis. The negation-permutation strategy
follows that proof; its sign is now computed by the involution fixed-point formula.
The CRT proof, rank-one calculation at a
prime and rational rank formula are by @follperson with OpenAI Codex.

The Chinese remainder theorem turns the matrix at coprime moduli into a
Kronecker product after the same permutation on both coordinates.
At a prime the change of variables x ↦ -x turns the matrix into the
all-ones matrix minus the identity. At every modulus, repeating rows
and columns from its radical preserves the rational rank.
-/

namespace CoprimeCRT

noncomputable def residueMatrix (n : ℕ) [NeZero n] : Matrix (ZMod n) (ZMod n) ℤ := by
  classical
  exact fun x y => if IsUnit (x+y) then 1 else 0

noncomputable def D (n : ℕ) [NeZero n] : ℤ := (residueMatrix n).det

noncomputable def sourceEquiv (n : ℕ) [NeZero n] : Fin n ≃ ZMod n :=
  (ZMod.finEquiv n).toEquiv.trans (Equiv.addRight 1)

lemma finEquiv_apply (n : ℕ) [NeZero n] (i : Fin n) :
    ZMod.finEquiv n i = (i.val : ZMod n) := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n => exact (Fin.cast_val_eq_self i).symm

lemma sourceEquiv_apply (n : ℕ) [NeZero n] (i : Fin n) :
    sourceEquiv n i = (i.val + 1 : ZMod n) := by
  simp [sourceEquiv, finEquiv_apply]

lemma source_matrix_map (R : Type*) [CommRing R] (n : ℕ) [NeZero n] :
    (OMA.S_oeis_a228885.coprimeMatrix n).map (Int.castRingHom R) =
      ((residueMatrix n).map (Int.castRingHom R)).submatrix (sourceEquiv n) (sourceEquiv n) := by
  classical
  ext i j
  simp only [Matrix.map_apply, OMA.S_oeis_a228885.coprimeMatrix, Matrix.of_apply,
    Matrix.submatrix_apply, residueMatrix, sourceEquiv_apply]
  have he : (i.val : ZMod n)+1+((j.val : ZMod n)+1) =
      (((i.val+1)+(j.val+1) : ℕ) : ZMod n) := by push_cast; rfl
  simp only [he, ZMod.isUnit_iff_coprime]

theorem det_source (n : ℕ) [NeZero n] :
    (OMA.S_oeis_a228885.coprimeMatrix n).det = D n := by
  have hm := source_matrix_map ℤ n
  change OMA.S_oeis_a228885.coprimeMatrix n =
    (residueMatrix n).submatrix (sourceEquiv n) (sourceEquiv n) at hm
  rw [hm]
  exact Matrix.det_submatrix_equiv_self (sourceEquiv n) (residueMatrix n)

theorem matrix_crt {a b : ℕ} [NeZero a] [NeZero b] (h : a.Coprime b) :
    Matrix.reindex (ZMod.chineseRemainder h).toEquiv (ZMod.chineseRemainder h).toEquiv
      (residueMatrix (a*b)) = Matrix.kronecker (residueMatrix a) (residueMatrix b) := by
  classical
  let e := ZMod.chineseRemainder h
  ext x y
  have hu : IsUnit (e.symm x + e.symm y) ↔ IsUnit (x.1+y.1) ∧ IsUnit (x.2+y.2) := by
    have hh := (isUnit_map_iff e (e.symm x + e.symm y)).symm
    simpa only [map_add, RingEquiv.apply_symm_apply, Prod.isUnit_iff,
      Prod.fst_add, Prod.snd_add] using hh
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, residueMatrix,
    Matrix.kronecker]
  change (if IsUnit (e.symm x+e.symm y) then (1:ℤ) else 0) =
    (if IsUnit (x.1+y.1) then 1 else 0) * (if IsUnit (x.2+y.2) then 1 else 0)
  simp only [hu]
  split_ifs <;> simp_all

theorem D_mul {a b : ℕ} [NeZero a] [NeZero b] (h : a.Coprime b) :
    D (a*b) = D a ^ b * D b ^ a := by
  classical
  have hd := congrArg Matrix.det (matrix_crt h)
  simpa only [Matrix.kronecker, Matrix.det_reindex_self, Matrix.det_kronecker, ZMod.card, D] using hd

end CoprimeCRT

namespace CoprimeCRT
open Finset

def F (n k : ℕ) : ℤ := Nat.totient (n.gcd k)
def A (n : ℕ) : ℤ := ∏ k ∈ Icc 1 n, F n k

lemma A_range {n : ℕ} (hn : 0 < n) : A n = ∏ k ∈ range n, F n k := by
  have hset : Icc 1 n = Ico 1 (n+1) := by
    ext k
    simp only [mem_Icc,mem_Ico]
    omega
  unfold A
  rw [hset,prod_Ico_succ_top (by omega : 1 ≤ n),prod_range_eq_mul_Ico _ hn]
  simp [F,mul_comm]

lemma prod_range_mul_periodic (f : ℕ → ℤ) (a b : ℕ) (hf : ∀ k, f (k+a) = f k) :
    (∏ k ∈ range (a*b), f k) = (∏ k ∈ range a, f k)^b := by
  have hs : ∀ b k, f (a*b+k) = f k := by
    intro b
    induction b with
    | zero => intro k; simp
    | succ b ih =>
      intro k
      rw [Nat.mul_succ]
      calc
        f (a*b+a+k) = f ((a*b+k)+a) := congrArg f (by omega)
        _ = f (a*b+k) := hf _
        _ = f k := ih k
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.mul_succ,prod_range_add,ih,pow_succ]
    congr 1
    exact prod_congr rfl (fun k _ => hs b k)

lemma F_periodic (a k : ℕ) : F a (k+a) = F a k := by simp [F]

lemma F_mul {a b : ℕ} (hab : a.Coprime b) (k : ℕ) :
    F (a*b) k = F a k * F b k := by
  have hg : (a*b).gcd k = a.gcd k * b.gcd k := by
    simpa only [Nat.gcd_comm] using Nat.Coprime.gcd_mul k hab
  have hcop : (a.gcd k).Coprime (b.gcd k) :=
    hab.of_dvd (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
  simp only [F,hg,Nat.totient_mul hcop,Nat.cast_mul]

theorem A_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) :
    A (a*b) = A a ^ b * A b ^ a := by
  rw [A_range (Nat.mul_pos ha hb),A_range ha,A_range hb]
  calc
    (∏ k ∈ range (a*b), F (a*b) k) =
        (∏ k ∈ range (a*b), F a k) * (∏ k ∈ range (a*b), F b k) := by
      simp only [F_mul hab,prod_mul_distrib]
    _ = (∏ k ∈ range a, F a k)^b * (∏ k ∈ range b, F b k)^a := by
      congr 1
      · exact prod_range_mul_periodic (F a) a b (F_periodic a)
      · rw [Nat.mul_comm a b]
        exact prod_range_mul_periodic (F b) b a (F_periodic b)

theorem A_prime {p : ℕ} (hp : p.Prime) : A p = (p-1 : ℕ) := by
  unfold A
  rw [prod_eq_single p]
  · simp [F,Nat.totient_prime hp]
  · intro k hk hkp
    have hk1 := (mem_Icc.mp hk).1
    have hklt : k < p := by have := (mem_Icc.mp hk).2; omega
    have hc : p.Coprime k := hp.coprime_iff_not_dvd.mpr (by
      intro hd
      have := Nat.le_of_dvd (by omega : 0 < k) hd
      omega)
    simp [F,hc.gcd_eq_one]
  · intro hnot
    exact (hnot (mem_Icc.mpr ⟨hp.one_le,le_rfl⟩)).elim

lemma sign_mod_two (k : ℕ) : (-1 : ℤ)^k = (-1 : ℤ)^(k%2) := by
  calc
    (-1 : ℤ)^k = (-1 : ℤ)^(k%2+2*(k/2)) := congrArg (fun j => (-1 : ℤ)^j) (Nat.mod_add_div k 2).symm
    _ = (-1 : ℤ)^(k%2) := by rw [pow_add,pow_mul]; norm_num

/-- This sign identity holds even without positivity or coprimality. -/
theorem sign_mul (a b : ℕ) : (-1 : ℤ)^((a*b)/2) =
    ((-1 : ℤ)^(a/2))^b * ((-1 : ℤ)^(b/2))^a := by
  have hd (x : ℕ) : x/2%2 = x%4/2 := (Nat.mod_mul_right_div_self x 2 2).symm
  have ha2 : a%2 = (a%4)%2 := (Nat.mod_mod_of_dvd a (by decide : 2 ∣ 4)).symm
  have hb2 : b%2 = (b%4)%2 := (Nat.mod_mod_of_dvd b (by decide : 2 ∣ 4)).symm
  have hmod : (a*b/2)%2 = ((a/2)*b+(b/2)*a)%2 := by
    rw [hd (a*b),Nat.mul_mod a b 4,Nat.add_mod,
      Nat.mul_mod (a/2) b 2,Nat.mul_mod (b/2) a 2,hd a,hd b,ha2,hb2]
    have ha4 := Nat.mod_lt a (by decide : 0 < 4)
    have hb4 := Nat.mod_lt b (by decide : 0 < 4)
    generalize a%4=x at *
    generalize b%4=y at *
    interval_cases x <;> interval_cases y <;> decide
  rw [← pow_mul,← pow_mul,← pow_add]
  exact (sign_mod_two _).trans ((congrArg (fun j => (-1 : ℤ)^j) hmod).trans (sign_mod_two _).symm)

end CoprimeCRT

namespace CoprimeCRT
open UniqueFactorizationMonoid OMA.S_oeis_a228885

def rationalMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  (coprimeMatrix n).map (Int.castRingHom ℚ)

lemma coprime_radical {n : ℕ} (hn : n ≠ 0) (x : ℕ) :
    x.Coprime n ↔ x.Coprime (radical n) := by
  constructor
  · exact Nat.Coprime.of_dvd_right radical_dvd_self
  · intro h
    exact Nat.Coprime.of_dvd_right (Nat.dvd_radical_pow_self hn) (h.pow_right n)

lemma coprime_mod_sum (r i j : ℕ) :
    ((i+1)+(j+1)).Coprime r ↔ ((i%r+1)+(j%r+1)).Coprime r := by
  rw [← ZMod.isUnit_iff_coprime, ← ZMod.isUnit_iff_coprime]
  have he : (((i+1)+(j+1) : ℕ) : ZMod r) =
      (((i%r+1)+(j%r+1) : ℕ) : ZMod r) := by
    push_cast
    simp only [ZMod.natCast_mod]
  rw [he]


end CoprimeCRT

namespace CoprimeCRT
open Matrix

private def negPerm (n : ℕ) [NeZero n] : Equiv.Perm (Fin n) := Equiv.neg (Fin n)

private lemma sign_negPerm (p : ℕ) [NeZero p] (hp : p.Prime) :
    (Equiv.Perm.sign (negPerm p) : ℤ) = (-1 : ℤ) ^ ((p - 1) / 2) := by
  classical
  rcases hp.eq_two_or_odd' with rfl | ⟨t,ht⟩
  · have he : negPerm 2 = 1 := by
      apply Equiv.ext
      intro i
      fin_cases i <;> rfl
    rw [he]
    norm_num
  let : NeZero p := ⟨hp.ne_zero⟩
  have hfix (i : Fin p) : negPerm p i = i ↔ i=0 := by
    constructor
    · intro h
      apply Fin.ext
      have hv := congrArg Fin.val h
      change (p-i.val)%p=i.val at hv
      by_cases hi : i.val=0
      · exact hi
      rw [Nat.mod_eq_of_lt (by omega : p-i.val<p)] at hv
      omega
    · rintro rfl
      apply Fin.ext
      simp [negPerm]
  have hcard : Fintype.card (Function.fixedPoints (negPerm p)) = 1 := by
    apply Fintype.card_eq_one_iff.mpr
    refine ⟨⟨0, (hfix 0).mpr rfl⟩, ?_⟩
    intro i
    exact Subtype.ext ((hfix i.val).mp i.property)
  have hinv : (negPerm p)^2=1 := by
    apply Equiv.ext
    intro i
    change negPerm p (negPerm p i) = i
    exact neg_neg i
  have h := Equiv.Perm.sign_of_pow_two_eq_one hinv
  rw [Fintype.card_fin, hcard] at h
  simpa using congrArg (fun u : ℤˣ => (u : ℤ)) h


private def offDiag (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => if i=j then 0 else 1

private lemma det_offDiag (n : ℕ) : (offDiag n).det = (-1:ℤ)^n*(1-(n:ℤ)) := by
  let U : Matrix (Fin n) (Fin 1) ℤ := Matrix.replicateCol (Fin 1) (fun _ => -1)
  let V : Matrix (Fin 1) (Fin n) ℤ := Matrix.replicateRow (Fin 1) (fun _ => 1)
  have he : offDiag n = -(1+U*V) := by
    ext i j
    change (if i=j then (0:ℤ) else 1) = -((if i=j then 1 else 0)+∑ _ : Fin 1, (-1:ℤ)*1)
    by_cases hij : i=j <;> simp [hij]
  have hd : (1+U*V).det = 1-(n:ℤ) := by
    have hh := Matrix.det_one_add_replicateCol_mul_replicateRow (ι := Fin 1)
      (fun _ : Fin n => (-1:ℤ)) (fun _ : Fin n => (1:ℤ))
    convert hh using 1 <;> simp [U,V,dotProduct,sub_eq_add_neg]
    rfl
  rw [he,Matrix.det_neg,hd,Fintype.card_fin]

theorem D_one : D 1 = 1 := by
  classical
  unfold D
  rw [Matrix.det_unique]
  have hu : IsUnit ((default : ZMod 1)+default) := by
    rw [Subsingleton.elim ((default : ZMod 1)+default) 1]
    exact isUnit_one
  change (if IsUnit ((default : ZMod 1)+default) then (1:ℤ) else 0)=1
  rw [if_pos hu]

theorem D_prime (p : ℕ) (hp : p.Prime) :
    let : NeZero p := ⟨hp.ne_zero⟩
    D p = (-1:ℤ)^(p/2)*((p-1:ℕ):ℤ) := by
  classical
  let : NeZero p := ⟨hp.ne_zero⟩
  let : Fact p.Prime := ⟨hp⟩
  let M := (residueMatrix p).submatrix (ZMod.finEquiv p) (ZMod.finEquiv p)
  have hneg (i : Fin p) : ZMod.finEquiv p (negPerm p i) = -(ZMod.finEquiv p i) := by
    exact map_neg (ZMod.finEquiv p) i
  have hm : M.submatrix (negPerm p) id = offDiag p := by
    ext i j
    change (if IsUnit (ZMod.finEquiv p (negPerm p i)+ZMod.finEquiv p j) then (1:ℤ) else 0) =
      if i=j then 0 else 1
    simp only [hneg, isUnit_iff_ne_zero]
    by_cases hij : i=j
    · subst j; simp
    · have hn : -(ZMod.finEquiv p i)+ZMod.finEquiv p j ≠ 0 := by
        intro hh
        apply hij
        apply (ZMod.finEquiv p).injective
        linear_combination -hh
      simp [hn,hij]
  have hh := Matrix.det_permute (negPerm p) M
  rw [hm,det_offDiag,sign_negPerm p hp] at hh
  have hmD : M.det = D p := Matrix.det_submatrix_equiv_self _ _
  rw [hmD] at hh
  push_cast at hh
  have hs : (-1:ℤ)^((p-1)/2)*(-1:ℤ)^((p-1)/2)=1 := by
    rw [← pow_add,show (p-1)/2+(p-1)/2=2*((p-1)/2) by omega,pow_mul]
    norm_num
  have hpow : (-1:ℤ)^((p-1)/2+p+1)=(-1:ℤ)^(p/2) := by
    rcases hp.eq_two_or_odd' with htwo | ⟨t,ht⟩
    · subst p; norm_num
    · have hleft : (p-1)/2=t := by omega
      have hright : p/2=t := by omega
      rw [hleft,hright,show t+p+1=t+2*(t+1) by omega,pow_add,pow_mul]
      norm_num
  have hcast : 1-(p:ℤ) = -((p-1:ℕ):ℤ) := by
    rw [Nat.cast_sub hp.one_le]
    push_cast
    ring
  calc
    D p = (-1:ℤ)^((p-1)/2)*((-1:ℤ)^((p-1)/2)*D p) := by rw [← mul_assoc,hs,one_mul]
    _ = (-1:ℤ)^((p-1)/2)*((-1:ℤ)^p*(1-(p:ℤ))) := by rw [← hh]
    _ = (-1:ℤ)^((p-1)/2+p+1)*((p-1:ℕ):ℤ) := by rw [hcast,pow_succ,pow_add]; ring
    _ = _ := by rw [hpow]

end CoprimeCRT

namespace CoprimeCRT
open OMA.S_oeis_a228885 UniqueFactorizationMonoid

private theorem pos_A {n : ℕ} (hn : 0 < n) : 0 < A n := by
  unfold A F
  exact Finset.prod_pos fun k _ => Int.natCast_pos.mpr
    (Nat.totient_pos.mpr (Nat.gcd_pos_of_pos_left k hn))

private theorem triangle_sign (n : ℕ) :
    (-1 : ℤ)^(n*(n-1)/2) * (-1)^(n/2) = 1 := by
  have ev (k : ℕ) : Even (k.choose 2 + k/2) := by
    induction k using Nat.twoStepInduction with
    | zero => decide
    | one => decide
    | more k ih _ =>
      obtain ⟨v,hv⟩ := ih
      refine ⟨v+k+1,?_⟩
      change k.choose (Nat.succ 1) + k/2 = v+v at hv
      simp only [Nat.choose_succ_succ, Nat.choose_one_right, Nat.choose_zero_right]
      omega
  rw [←pow_add, ←Nat.choose_two_right]
  exact (ev n).neg_one_pow

theorem det_squarefree_of_local
    (one : D 1 = 1)
    (prime : ∀ p : ℕ, (hp : p.Prime) → @D p ⟨hp.ne_zero⟩ = (-1:ℤ)^(p/2)*(p-1:ℕ))
    (n : ℕ) (hn : 0 < n) (hs : Squarefree n) :
    (coprimeMatrix n).det = (-1:ℤ)^(n/2) * A n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    let : NeZero n := ⟨hn.ne'⟩
    rw [det_source]
    by_cases n1 : n=1
    · subst n
      simpa [A,F] using one
    · obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd n1
      obtain ⟨m,rfl⟩ := hd
      have hm : 0 < m := by
        rcases Nat.eq_zero_or_pos m with rfl | hpos
        · simp at hn
        · exact hpos
      let : NeZero p := ⟨hp.ne_zero⟩
      let : NeZero m := ⟨hm.ne'⟩
      have hc : p.Coprime m := hp.coprime_iff_not_dvd.mpr fun hpm =>
        hp.not_isUnit (hs p (mul_dvd_mul_left p hpm))
      have hmlt : m < p*m := lt_mul_of_one_lt_left hm hp.one_lt
      have hmval := ih m hmlt hm hs.of_mul_right
      rw [det_source] at hmval
      rw [D_mul hc, prime p hp, hmval, A_mul hp.pos hm hc, A_prime hp, sign_mul, mul_pow, mul_pow]
      ring

end CoprimeCRT



namespace CoprimeField

/-- The all-ones matrix minus the identity has precisely the constant-vector kernel
when the cardinality is one in the field, and otherwise has trivial kernel. -/
theorem ker_ones_sub_identity {K ι : Type*} [Field K] [DecidableEq K] [Fintype ι] [DecidableEq ι]
    [Nonempty ι] :
    LinearMap.ker ((Matrix.of fun _ _ : ι => (1:K)) - (1 : Matrix ι ι K)).mulVecLin =
      if (Fintype.card ι : K) = 1 then K ∙ (fun _ : ι => (1:K)) else ⊥ := by
  classical
  let M : Matrix ι ι K := (Matrix.of fun _ _ => 1) - 1
  have heval (v : ι → K) (i : ι) : M.mulVec v i = (∑ j, v j) - v i := by
    change (((Matrix.of fun _ _ : ι => (1:K)) - (1 : Matrix ι ι K)).mulVec v) i = _
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    simp [Matrix.mulVec, dotProduct]
  have hconst (v : ι → K) (hv : v ∈ LinearMap.ker M.mulVecLin) :
      v = (fun _ => ∑ j, v j) := by
    change M.mulVec v = 0 at hv
    funext i
    have hi := congrFun hv i
    rw [heval] at hi
    exact (sub_eq_zero.mp hi).symm
  by_cases hcard : (Fintype.card ι : K) = 1
  · rw [if_pos hcard]
    ext v
    constructor
    · intro hv
      rw [Submodule.mem_span_singleton]
      refine ⟨∑ j, v j, ?_⟩
      funext i
      change (∑ j, v j)*1 = v i
      simpa only [mul_one] using congrFun (hconst v hv).symm i
    · rintro hv
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
      change M.mulVec (c • fun _ : ι => (1:K)) = 0
      funext i
      rw [heval]
      simp [hcard]
  · rw [if_neg hcard]
    ext v
    simp only [Submodule.mem_bot]
    constructor
    · intro hv
      have hc := hconst v hv
      have hsum : (Fintype.card ι : K) * (∑ j, v j) = ∑ j, v j := by
        conv_rhs => rw [hc]
        simp
      have hz : (∑ j, v j) = 0 := by
        have hh : ((Fintype.card ι : K)-1) * (∑ j, v j) = 0 := by
          linear_combination hsum
        exact (mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr hcard)
      funext i
      simpa only [hz, Pi.zero_apply] using congrFun hc i
    · rintro rfl
      exact (LinearMap.ker _).zero_mem

/-- Field-uniform rank of the local all-ones-minus-identity factor. -/
theorem rank_ones_sub_identity {K ι : Type*} [Field K] [DecidableEq K] [Fintype ι] [DecidableEq ι]
    [Nonempty ι] :
    ((Matrix.of fun _ _ : ι => (1:K)) - (1 : Matrix ι ι K)).rank =
      if (Fintype.card ι : K) = 1 then Fintype.card ι - 1 else Fintype.card ι := by
  have h := LinearMap.finrank_range_add_finrank_ker
    ((Matrix.of fun _ _ : ι => (1:K)) - (1 : Matrix ι ι K)).mulVecLin
  rw [ker_ones_sub_identity] at h
  have hone : (fun _ : ι => (1:K)) ≠ 0 := by
    intro heq
    have hi := congrFun heq (Classical.choice (inferInstance : Nonempty ι))
    exact one_ne_zero hi
  simp only [Module.finrank_pi] at h
  unfold Matrix.rank
  split_ifs with hc
  · rw [if_pos hc, finrank_span_singleton hone] at h
    omega
  · rw [if_neg hc, finrank_bot] at h
    omega

/-- The concrete local factor, with the characteristic obstruction written as `n-1=0`. -/
theorem rank_ones_sub_identity_fin (K : Type*) [Field K] [DecidableEq K]
    (n : ℕ) (hn : 0<n) :
    ((Matrix.of fun _ _ : Fin n => (1:K)) - (1 : Matrix (Fin n) (Fin n) K)).rank =
      if (n : K)-1 = 0 then n-1 else n := by
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  simpa only [Fintype.card_fin, sub_eq_zero] using
    (rank_ones_sub_identity (K := K) (ι := Fin n))

end CoprimeField



/-! Rank multiplicativity for square Kronecker products, by rank normal form.
The argument uses Mathlib's invertible row/column reduction, followed by counting
nonzero entries of diagonal matrices. -/
namespace CoprimeField
open Matrix
open scoped Kronecker

private theorem rank_diagonal_kronecker {K m n : Type*} [Field K]
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (a : m → K) (b : n → K) :
    ((diagonal a) ⊗ₖ (diagonal b)).rank = (diagonal a).rank * (diagonal b).rank := by
  classical
  rw [diagonal_kronecker_diagonal, rank_diagonal, rank_diagonal, rank_diagonal,
    ← Fintype.card_prod]
  apply Fintype.card_congr
  exact
    { toFun := fun x => (⟨x.val.1, (mul_ne_zero_iff.mp x.property).1⟩,
        ⟨x.val.2, (mul_ne_zero_iff.mp x.property).2⟩)
      invFun := fun x => ⟨(x.1.val, x.2.val), mul_ne_zero x.1.property x.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

private theorem diagonal_normal_form {K m : Type*} [Field K]
    [Fintype m] [DecidableEq m] (A : Matrix m m K) :
    ∃ (V U : Matrix m m K) (a : m → K),
      IsUnit V.det ∧ IsUnit U.det ∧ V * A * U = diagonal a := by
  classical
  obtain ⟨V, U, e, hV, hU, h⟩ := exists_rank_normal_form A
  refine ⟨V, U, (fun i => Sum.elim (fun _ => (1 : K)) (fun _ => 0) (e i)),
    (isUnit_iff_isUnit_det V).mp hV,
    (isUnit_iff_isUnit_det U).mp hU, ?_⟩
  simpa only [← diagonal_one, ← diagonal_zero, fromBlocks_diagonal,
    submatrix_diagonal_equiv, Function.comp_def] using h

/-- Rank of the Kronecker product of two square matrices over any field. -/
theorem rank_kronecker {K m n : Type*} [Field K]
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m m K) (B : Matrix n n K) :
    (A ⊗ₖ B).rank = A.rank * B.rank := by
  classical
  obtain ⟨V, U, a, hV, hU, hA⟩ := diagonal_normal_form A
  obtain ⟨W, Z, b, hW, hZ, hB⟩ := diagonal_normal_form B
  have hleft : IsUnit (V ⊗ₖ W).det := by
    rw [det_kronecker]
    exact (hV.pow _).mul (hW.pow _)
  have hright : IsUnit (U ⊗ₖ Z).det := by
    rw [det_kronecker]
    exact (hU.pow _).mul (hZ.pow _)
  have hprod : (V ⊗ₖ W) * (A ⊗ₖ B) * (U ⊗ₖ Z) = diagonal a ⊗ₖ diagonal b := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, hA, hB]
  have ha : (diagonal a).rank = A.rank := by
    rw [← hA, rank_mul_eq_left_of_isUnit_det U _ hU,
      rank_mul_eq_right_of_isUnit_det V _ hV]
  have hb : (diagonal b).rank = B.rank := by
    rw [← hB, rank_mul_eq_left_of_isUnit_det Z _ hZ,
      rank_mul_eq_right_of_isUnit_det W _ hW]
  calc
    (A ⊗ₖ B).rank = ((V ⊗ₖ W) * (A ⊗ₖ B) * (U ⊗ₖ Z)).rank := by
      rw [rank_mul_eq_left_of_isUnit_det _ _ hright,
        rank_mul_eq_right_of_isUnit_det _ _ hleft]
    _ = (diagonal a ⊗ₖ diagonal b).rank := congrArg Matrix.rank hprod
    _ = A.rank * B.rank := by rw [rank_diagonal_kronecker, ha, hb]
end CoprimeField


/-! Field-uniform rank of the coprime-sum matrix. The exact rational rank
statement is recovered below as a specialization of this result.
Original determinant attribution: Zhi-Wei Sun, Ridouane Oudra, @Volkopat.
Field-uniform extension: OpenAI Codex and @follperson. -/
namespace CoprimeField
open UniqueFactorizationMonoid OMA.S_oeis_a228885

noncomputable def matrix (K : Type*) [Field K] (n : ℕ) : Matrix (Fin n) (Fin n) K :=
  (coprimeMatrix n).map (Int.castRingHom K)

noncomputable def residue (K : Type*) [Field K] (n : ℕ) [NeZero n] :
    Matrix (ZMod n) (ZMod n) K :=
  (CoprimeCRT.residueMatrix n).map (Int.castRingHom K)

lemma rank_source (K : Type*) [Field K] (n : ℕ) [NeZero n] :
    (matrix K n).rank = (residue K n).rank := by
  classical
  change ((coprimeMatrix n).map (Int.castRingHom K)).rank = _
  rw [CoprimeCRT.source_matrix_map]
  exact Matrix.rank_submatrix _ _ _

lemma matrix_radical (K : Type*) [Field K] {n : ℕ} (hn : 0<n) :
    matrix K n = (matrix K (radical n)).submatrix
      (fun i : Fin n => (⟨i.val % radical n, Nat.mod_lt _ (Nat.radical_pos n)⟩ : Fin (radical n)))
      (fun i : Fin n => (⟨i.val % radical n, Nat.mod_lt _ (Nat.radical_pos n)⟩ : Fin (radical n))) := by
  ext i j
  simp only [matrix, Matrix.map_apply, coprimeMatrix, Matrix.of_apply, Matrix.submatrix_apply]
  simp only [CoprimeCRT.coprime_radical hn.ne', CoprimeCRT.coprime_mod_sum (radical n) i.val j.val]

lemma radical_restriction (K : Type*) [Field K] {n : ℕ} (hn : 0<n) :
    matrix K (radical n) = (matrix K n).submatrix
      (Fin.castLE (Nat.radical_le_self_iff.mpr hn.ne'))
      (Fin.castLE (Nat.radical_le_self_iff.mpr hn.ne')) := by
  ext i j
  simp only [matrix, Matrix.map_apply, coprimeMatrix, Matrix.of_apply,
    Matrix.submatrix_apply, Fin.val_castLE]
  simp only [CoprimeCRT.coprime_radical hn.ne']

theorem rank_reduce_radical (K : Type*) [Field K] {n : ℕ} (hn : 0<n) :
    (matrix K n).rank = (matrix K (radical n)).rank := by
  apply le_antisymm
  · rw [matrix_radical K hn]
    exact Matrix.rank_submatrix_le _ _ _
  · rw [radical_restriction K hn]
    exact Matrix.rank_submatrix_le _ _ _

lemma matrix_crt (K : Type*) [Field K] {a b : ℕ} [NeZero a] [NeZero b]
    (hab : a.Coprime b) :
    Matrix.reindex (ZMod.chineseRemainder hab).toEquiv (ZMod.chineseRemainder hab).toEquiv
      (residue K (a*b)) = Matrix.kronecker (residue K a) (residue K b) := by
  have h := congrArg (fun A => A.map (Int.castRingHom K)) (CoprimeCRT.matrix_crt hab)
  ext i j
  have hh := congrArg (fun A => A i j) h
  simpa [residue, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kronecker,
    Matrix.kroneckerMap, Matrix.map_apply] using hh

lemma rank_one (K : Type*) [Field K] : (matrix K 1).rank = 1 := by
  have hm : matrix K 1 = 1 := by
    ext i j
    fin_cases i
    fin_cases j
    norm_num [matrix, coprimeMatrix, Matrix.one_apply]
  rw [hm, Matrix.rank_one, Fintype.card_fin]

lemma rank_prime (K : Type*) [Field K] [DecidableEq K] (p : ℕ) (hp : p.Prime) :
    (matrix K p).rank = if (p:K)-1=0 then p-1 else p := by
  classical
  let : NeZero p := ⟨hp.ne_zero⟩
  let : Fact p.Prime := ⟨hp⟩
  rw [rank_source]
  have hm : (residue K p).submatrix (Equiv.neg (ZMod p)) (Equiv.refl _) =
      (Matrix.of fun _ _ : ZMod p => (1:K)) - 1 := by
    ext i j
    change (Int.castRingHom K) (if IsUnit (-i+j) then (1:ℤ) else 0) =
      1 - if i=j then 1 else 0
    by_cases hij : i=j
    · subst j; simp
    · have hne : -i+j ≠ 0 := by intro h; apply hij; linear_combination -h
      simp [isUnit_iff_ne_zero, hne, hij]
  have hr := Matrix.rank_submatrix (residue K p) (Equiv.neg (ZMod p)) (Equiv.refl _)
  rw [hm] at hr
  rw [← hr, rank_ones_sub_identity]
  simp only [ZMod.card, sub_eq_zero]

section
variable (K : Type*) [Field K] [DecidableEq K]
variable (hkr : ∀ (a b : ℕ) [NeZero a] [NeZero b],
  (Matrix.kronecker (residue K a) (residue K b)).rank =
    (residue K a).rank * (residue K b).rank)
include hkr

omit [DecidableEq K] in
lemma rank_mul_of_kronecker {a b : ℕ} [NeZero a] [NeZero b] (hab : a.Coprime b) :
    (matrix K (a*b)).rank = (matrix K a).rank * (matrix K b).rank := by
  rw [rank_source]
  have h := congrArg Matrix.rank (matrix_crt K hab)
  rw [Matrix.rank_reindex] at h
  rw [h, hkr, rank_source, rank_source]

lemma rank_squarefree_of_kronecker (n : ℕ) (hn : 0<n) (hs : Squarefree n) :
    (matrix K n).rank = ∏ p ∈ n.primeFactors, if (p:K)-1=0 then p-1 else p := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h1 : n=1
    · subst n
      simp only [rank_one, Nat.primeFactors_one, Finset.prod_empty]
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h1
    obtain ⟨m,rfl⟩ := hd
    have hm : 0 < m := by nlinarith
    let : NeZero p := ⟨hp.ne_zero⟩
    let : NeZero m := ⟨hm.ne'⟩
    have hc : p.Coprime m := hp.coprime_iff_not_dvd.mpr fun hpm =>
      hp.not_isUnit (hs p (mul_dvd_mul_left p hpm))
    have hmlt : m < p*m := lt_mul_of_one_lt_left hm hp.one_lt
    rw [rank_mul_of_kronecker K hkr hc, rank_prime K p hp, ih m hmlt hm hs.of_mul_right,
      Nat.primeFactors_mul hp.ne_zero hm.ne', Finset.prod_union hc.disjoint_primeFactors,
      hp.primeFactors, Finset.prod_singleton]

/-- Exact rank over an arbitrary field, reduced to the local rank-one obstruction. -/
theorem rank_formula_of_kronecker (n : ℕ) (hn : 0<n) :
    (matrix K n).rank = ∏ p ∈ n.primeFactors, if (p:K)-1=0 then p-1 else p := by
  rw [rank_reduce_radical K hn, rank_squarefree_of_kronecker K hkr (radical n)
    (Nat.radical_pos n) squarefree_radical, Nat.primeFactors_radical]

end
/-- Over every field, each prime factor contributes its size, except when the
field characteristic divides `p-1`, when it contributes one less. -/
theorem rank_coprimeMatrix (K : Type*) [Field K] [DecidableEq K] (n : ℕ) (hn : 0<n) :
    ((coprimeMatrix n).map (Int.castRingHom K)).rank =
      ∏ p ∈ n.primeFactors, if (p:K)-1=0 then p-1 else p := by
  apply rank_formula_of_kronecker K ?_ n hn
  intro a b _ _
  exact rank_kronecker _ _

end CoprimeField




/-- The original exact rational rank statement, now a specialization of the field formula. -/
theorem CoprimeCRT.rational_rank {n : ℕ} (hn : 0<n) :
    (CoprimeCRT.rationalMatrix n).rank = UniqueFactorizationMonoid.radical n := by
  change ((OMA.S_oeis_a228885.coprimeMatrix n).map (Int.castRingHom ℚ)).rank = _
  rw [CoprimeField.rank_coprimeMatrix ℚ n hn, Nat.radical_eq_prod_primeFactors]
  apply Finset.prod_congr rfl
  intro p hp
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hp2 := hprime.two_le
  have hne : (p : ℚ)-1 ≠ 0 := by
    have hq : (2:ℚ) ≤ p := by exact_mod_cast hp2
    linarith
  exact if_neg hne

namespace CoprimeCRT
open OMA.S_oeis_a228885 UniqueFactorizationMonoid


theorem finish (eval : ∀ n : ℕ, 0 < n → Squarefree n →
    (coprimeMatrix n).det = (-1:ℤ)^(n/2) * A n) :
    (∀ n : ℕ, 0 < n → (rationalMatrix n).rank = radical n) ∧
    type_of% @OMA.S_oeis_a228885.main := by
  have rankAll (n : ℕ) (hn : 0 < n) : (rationalMatrix n).rank = radical n :=
    rational_rank hn
  refine ⟨rankAll,?_⟩
  intro n hn
  by_cases hs : Squarefree n
  · rw [if_pos hs, eval n hn hs]
    refine ⟨rfl,fun _ => ?_⟩
    rw [←mul_assoc,triangle_sign,one_mul]
    exact pos_A hn
  · rw [if_neg hs,mul_zero]
    refine ⟨?_,fun h => (hs h).elim⟩
    by_contra hnonzero
    have hQ : (rationalMatrix n).det ≠ 0 := by
      change ((coprimeMatrix n).map (fun x:ℤ => (x:ℚ))).det ≠ 0
      rw [← Int.cast_det]
      exact_mod_cast hnonzero
    have hfull : (rationalMatrix n).rank = n := by simpa using Matrix.rank_of_det_ne_zero hQ
    have eq := (rankAll n hn).symm.trans hfull
    exact hs (eq ▸ squarefree_radical)

end CoprimeCRT



theorem OMA.solution : type_of% @OMA.S_oeis_a228885.main :=
  (CoprimeCRT.finish (CoprimeCRT.det_squarefree_of_local CoprimeCRT.D_one CoprimeCRT.D_prime)).2
