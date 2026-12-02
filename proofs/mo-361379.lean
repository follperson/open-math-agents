import OMAStatements.S_mo_361379

/-!
# Counting points of an affine lattice in an oblong box

H. A. Helfgott posed the problem and gave an estimate using Davenport's lemma.
His question and answer are at https://mathoverflow.net/q/361379 and
https://mathoverflow.net/a/361409. The registered statement is by @petepp2.
The packing argument, the one-dimensional example, and their Lean formalization
are contributed by @follperson with OpenAI Codex.

Two distinct admissible points differ by at least M/C in the ℓ¹ norm.
Translating the open ball of radius M/(2C) to each point gives disjoint sets
inside a box with side lengths Nᵢ + M/C. Their common volume is
(M/C)ⁿ/n!, by Xavier Roblot's Mathlib integral formula. Thus the count is at
most n! ∏ᵢ(1+C Nᵢ/M). Since C ≥ 1 and Nᵢ ≥ M, this implies the proposed bound.
For the proposed denominator rᵢ, a one-dimensional affine lattice with its
point at the right endpoint of the box gives a counterexample.
-/

/-! Exact cross-polytope volume, specializing Xavier Roblot's Mathlib Lp-ball
volume theorem at p=1. The underlying Gamma-integral proof is Mathlib's;
this interface specializes it to the standard coordinate Lebesgue measure. -/
namespace Lattice361379
open MeasureTheory

theorem volume_l1_ball (n : ℕ) (R : ℝ) (hR : 0 < R) :
    volume {x : Fin n → ℝ | ∑i,|x i| < R} =
      ENNReal.ofReal ((2*R)^n/(n.factorial:ℝ)) := by
  cases n with
  | zero =>
    have hv : volume (Set.univ : Set (Fin 0 → ℝ))=1 := by
      rw [MeasureTheory.Measure.volume_pi_eq_dirac (fun _ : Fin 0 => (0:ℝ))]
      simp
    simpa [hR] using hv
  | succ n =>
    have h := MeasureTheory.volume_sum_rpow_lt (Fin (n+1)) (p:=1) (by norm_num) R
    have hG : Real.Gamma (2:ℝ)=1 := by
      simp
    simp only [div_one,Real.rpow_one,Fintype.card_fin,
      show (1:ℝ)+1=2 by norm_num,hG,mul_one,Real.Gamma_nat_eq_factorial] at h
    rw [h,← ENNReal.ofReal_pow hR.le,← ENNReal.ofReal_mul (pow_nonneg hR.le _)]
    congr 1
    rw [mul_pow]
    ring

theorem volume_l1_ball_lower (n : ℕ) (R : ℝ) (hR : 0 < R) :
    ENNReal.ofReal ((2*R)^n/(n.factorial:ℝ)) ≤
      volume {x : Fin n → ℝ | ∑i,|x i| < R} :=
  (volume_l1_ball n R hR).ge

theorem volume_l1_half_lower (n : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ENNReal.ofReal (δ^n/(n.factorial:ℝ)) ≤
      volume {x : Fin n → ℝ | ∑i,|x i| < δ/2} := by
  have h := volume_l1_ball_lower n (δ/2) (half_pos hδ)
  simpa only [show 2*(δ/2)=δ by ring] using h

end Lattice361379

open MeasureTheory Finset Set
open scoped BigOperators
namespace LatticePacking

/-- Packing in a coordinate box using separated open taxicab balls. -/
theorem packing_bound (n : ℕ) (T : Finset (Fin n → ℝ)) (N : Fin n → ℝ) (δ : ℝ)
    (hδ : 0 < δ) (hN : ∀ i, 0 ≤ N i)
    (hbox : ∀ x ∈ T, ∀ i, N i < x i ∧ x i ≤ 2*N i)
    (hsep : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → δ ≤ ∑ i, |x i-y i|)
    (hvol : ENNReal.ofReal (δ^n/(n.factorial:ℝ)) ≤
      volume {z : Fin n → ℝ | ∑ i, |z i| < δ/2}) :
    δ^n*(T.card:ℝ) ≤ (n.factorial:ℝ)*∏ i, (N i+δ) := by
  classical
  let A : (Fin n → ℝ) → Set (Fin n → ℝ) := fun x => {z | ∑ i, |z i-x i| < δ/2}
  let B : Set (Fin n → ℝ) := Set.pi Set.univ (fun i => Ioc (N i-δ/2) (2*N i+δ/2))
  have hmeas (x : Fin n → ℝ) : MeasurableSet (A x) := by
    apply IsOpen.measurableSet
    exact isOpen_lt (by fun_prop) continuous_const
  have hv (x : Fin n → ℝ) : volume (A x) = volume (A 0) := by
    have he : A x = (fun z : Fin n → ℝ => -x+z) ⁻¹' A 0 := by
      ext z
      simp [A, sub_eq_add_neg, add_comm]
    rw [he, measure_preimage_add]
  have hdis : Set.PairwiseDisjoint (↑T) A := by
    intro x hx y hy hxy
    apply Set.disjoint_left.mpr
    intro z hzx hzy
    have htri : (∑ i, |x i-y i|) ≤ (∑ i, |z i-x i|)+(∑ i, |z i-y i|) := by
      rw [← sum_add_distrib]
      apply sum_le_sum
      intro i hi
      simpa only [abs_sub_comm (x i) (z i)] using abs_sub_le (x i) (z i) (y i)
    have hxy' := hsep x hx y hy hxy
    change (∑ i, |z i-x i|)<δ/2 at hzx
    change (∑ i, |z i-y i|)<δ/2 at hzy
    linarith
  have hsub : (⋃ x ∈ T, A x) ⊆ B := by
    intro z hz
    obtain ⟨x,hx,hz⟩ := mem_iUnion₂.mp hz
    apply Set.mem_pi.mpr
    intro i hi
    have hcoord : |z i-x i| ≤ ∑ j, |z j-x j| := Finset.single_le_sum (f := fun j : Fin n => |z j-x j|) (fun j hj => abs_nonneg _) (Finset.mem_univ i)
    have hsmall : |z i-x i| < δ/2 := hcoord.trans_lt hz
    have hb := hbox x hx i
    have hpair := abs_lt.mp hsmall
    exact ⟨by linarith,by linarith⟩
  have hmeasure : (T.card:ENNReal)*volume (A 0) ≤ volume B := by
    calc
      _ = ∑ x ∈ T, volume (A x) := by simp only [hv, sum_const, nsmul_eq_mul]
      _ = volume (⋃ x ∈ T, A x) := (measure_biUnion_finset hdis (fun x hx => hmeas x)).symm
      _ ≤ volume B := measure_mono hsub
  have hB : volume B = ENNReal.ofReal (∏ i, (N i+δ)) := by
    rw [volume_pi_pi]
    simp only [Real.volume_Ioc]
    simp_rw [show ∀ i, (2*N i+δ/2)-(N i-δ/2)=N i+δ by intro i; ring]
    exact (ENNReal.ofReal_prod_of_nonneg (fun i hi => add_nonneg (hN i) hδ.le)).symm
  have hv0 : ENNReal.ofReal (δ^n/(n.factorial:ℝ)) ≤ volume (A 0) := by
    simpa only [A, Pi.zero_apply, sub_zero] using hvol
  have hreal : (T.card:ℝ)*(δ^n/(n.factorial:ℝ)) ≤ ∏ i, (N i+δ) := by
    have hh := (mul_le_mul' (le_refl (T.card:ENNReal)) hv0).trans hmeasure
    rw [hB, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)] at hh
    exact (ENNReal.ofReal_le_ofReal_iff (Finset.prod_nonneg (fun i hi => add_nonneg (hN i) hδ.le))).mp hh
  have hf : (0:ℝ)<n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hh := (div_le_iff₀ hf).mp (show (T.card:ℝ)*δ^n/(n.factorial:ℝ) ≤ ∏ i, (N i+δ) by simpa only [mul_div_assoc] using hreal)
  nlinarith

end LatticePacking

open Finset Set
open scoped BigOperators
namespace Lattice361379

/-- Normalized finite packing bound with the exact cross-polytope volume supplied. -/
theorem finite_packing_bound (n : ℕ) (T : Finset (Fin n → ℝ)) (N : Fin n → ℝ) (δ : ℝ)
    (hδ : 0 < δ) (hN : ∀ i, 0 ≤ N i)
    (hbox : ∀ x ∈ T, ∀ i, N i < x i ∧ x i ≤ 2*N i)
    (hsep : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → δ ≤ ∑ i, |x i-y i|) :
    (T.card:ℝ) ≤ (n.factorial:ℝ)*∏ i, ((N i+δ)/δ) := by
  have h := LatticePacking.packing_bound n T N δ hδ hN hbox hsep (volume_l1_half_lower n δ hδ)
  have hd : 0 < δ^n := pow_pos hδ _
  have hq := (le_div_iff₀ hd).mpr (show (T.card:ℝ)*δ^n ≤ (n.factorial:ℝ)*∏i,(N i+δ) by nlinarith)
  simpa only [prod_div_distrib, prod_const, card_univ, Fintype.card_fin, mul_div_assoc] using hq

/-- Separation forces finiteness even when the candidate set is not initially known finite. -/
theorem packing_finite_and_bound (n : ℕ) (V : Set (Fin n → ℝ)) (N : Fin n → ℝ) (δ : ℝ)
    (hδ : 0 < δ) (hN : ∀ i, 0 ≤ N i)
    (hbox : ∀ x ∈ V, ∀ i, N i < x i ∧ x i ≤ 2*N i)
    (hsep : ∀ x ∈ V, ∀ y ∈ V, x ≠ y → δ ≤ ∑ i, |x i-y i|) :
    V.Finite ∧ (V.ncard:ℝ) ≤ (n.factorial:ℝ)*∏ i, ((N i+δ)/δ) := by
  classical
  have hb (T : Finset (Fin n → ℝ)) (hT : ↑T ⊆ V) :
      (T.card:ℝ) ≤ (n.factorial:ℝ)*∏ i, ((N i+δ)/δ) :=
    finite_packing_bound n T N δ hδ hN (fun x hx => hbox x (hT hx))
      (fun x hx y hy => hsep x (hT hx) y (hT hy))
  have hf : V.Finite := by
    by_contra hi
    obtain ⟨k,hk⟩ := exists_nat_gt ((n.factorial:ℝ)*∏ i, ((N i+δ)/δ))
    obtain ⟨T,hT,hcard⟩ := (show V.Infinite from hi).exists_subset_card_eq k
    have hh := hb T hT
    rw [hcard] at hh
    linarith
  refine ⟨hf,?_⟩
  rw [Set.ncard_eq_toFinset_card V hf]
  exact hb hf.toFinset (by simp)

/-- The coarse constant used in the lattice application. -/
theorem packing_crude_bound (n : ℕ) (V : Set (Fin n → ℝ)) (N : Fin n → ℝ) (M C : ℝ)
    (hM : 0 < M) (hC : 1 ≤ C) (hN : ∀ i, M ≤ N i)
    (hbox : ∀ x ∈ V, ∀ i, N i < x i ∧ x i ≤ 2*N i)
    (hsep : ∀ x ∈ V, ∀ y ∈ V, x ≠ y → M/C ≤ ∑ i, |x i-y i|) :
    V.Finite ∧ (V.ncard:ℝ) ≤ 2^n*(n.factorial:ℝ)*C^n*∏ i, (N i/M) := by
  have hC0 : 0 < C := by linarith
  have hδ := div_pos hM hC0
  obtain ⟨hf,hb⟩ := packing_finite_and_bound n V N (M/C) hδ
    (fun i => hM.le.trans (hN i)) hbox hsep
  have hterm (i : Fin n) : (N i+M/C)/(M/C) ≤ 2*C*(N i/M) := by
    have hd : M/C ≤ M := div_le_self hM.le hC
    calc
      _ = (N i+M/C)*C/M := by field_simp
      _ ≤ (2*N i)*C/M := by gcongr; linarith [hN i]
      _ = _ := by ring
  have hp : (∏ i, (N i+M/C)/(M/C)) ≤ ∏ i, 2*C*(N i/M) :=
    prod_le_prod (fun i hi => div_nonneg (by linarith [hN i]) hδ.le) (fun i hi => hterm i)
  refine ⟨hf,hb.trans ?_⟩
  have hh := mul_le_mul_of_nonneg_left hp (by positivity : (0:ℝ) ≤ n.factorial)
  simpa only [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, mul_pow, mul_assoc, mul_left_comm, mul_comm] using hh

end Lattice361379

open Finset Matrix

namespace HelfgottBox

theorem coefficient_lower_bound {n : ℕ} (hn : 1 ≤ n) (A : Matrix (Fin n) (Fin n) ℤ)
    {C : ℝ} (hC : ∀ i j, (|A i j| : ℝ) ≤ C) (hdet : A.det ≠ 0) : 1 ≤ C := by
  classical
  let : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  by_contra! h
  have hzero : A=0 := by
    ext i j
    have hlt : (|A i j| : ℝ)<1 := (hC i j).trans_lt h
    have hz : |A i j| < 1 := by exact_mod_cast hlt
    change A i j = 0
    exact Int.abs_lt_one_iff.mp hz
  exact hdet (by simp [hzero])

theorem row_separation {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (hdet : A.det ≠ 0)
    {C M : ℝ} (hC : 0<C) (hM : 0<M) (bound : ∀ i j, (|A i j| : ℝ) ≤ C)
    (r : Fin n → ℤ) (hr : ∀ i, M ≤ r i) (b x y : Fin n → ℝ) (hne : x ≠ y)
    (hx : ∀ i, ∃ z : ℤ, ((A.map (Int.cast : ℤ → ℝ)).mulVec x + b) i = r i * z)
    (hy : ∀ i, ∃ z : ℤ, ((A.map (Int.cast : ℤ → ℝ)).mulVec y + b) i = r i * z) :
    M / C ≤ ∑ j, |x j - y j| := by
  let B := A.map (Int.cast : ℤ → ℝ)
  have hd : B.det ≠ 0 := by
    change ((Int.castRingHom ℝ).mapMatrix A).det ≠ 0
    rw [← RingHom.map_det]
    change (A.det : ℝ) ≠ 0
    exact_mod_cast hdet
  have hinj : Function.Injective B.mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr (B.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hd))
  have hne' : B.mulVec x ≠ B.mulVec y := fun h => hne (hinj h)
  obtain ⟨i,hi⟩ : ∃ i, B.mulVec x i ≠ B.mulVec y i := by
    by_contra! hf
    exact hne' (funext hf)
  obtain ⟨s,hs⟩ := hx i
  obtain ⟨t,ht⟩ := hy i
  change B.mulVec x i + b i = (r i:ℝ)*(s:ℝ) at hs
  change B.mulVec y i + b i = (r i:ℝ)*(t:ℝ) at ht
  have st : s ≠ t := by
    intro e
    apply hi
    rw [e] at hs
    linarith
  have hm : (1:ℝ) ≤ |(s:ℝ)-t| := by
    have h : (1:ℤ) ≤ |s-t| := Int.one_le_abs (sub_ne_zero.mpr st)
    exact_mod_cast h
  have he : B.mulVec x i - B.mulVec y i = (r i:ℝ)*((s:ℝ)-t) := by
    linear_combination hs - ht
  have hrow : M ≤ |B.mulVec x i - B.mulVec y i| := by
    rw [he, abs_mul, abs_of_pos (hM.trans_le (hr i))]
    exact (hr i).trans (le_mul_of_one_le_right (hM.trans_le (hr i)).le hm)
  apply (div_le_iff₀ hC).mpr
  calc
    M ≤ |B.mulVec x i - B.mulVec y i| := hrow
    _ = |∑ j, B i j * (x j - y j)| := by simp only [Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]
    _ ≤ ∑ j, |B i j * (x j - y j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, C * |x j - y j| := by
      apply sum_le_sum
      intro j _
      rw [abs_mul]
      gcongr
      simpa [B] using bound i j
    _ = (∑ j, |x j - y j|) * C := by rw [← Finset.mul_sum, mul_comm]

end HelfgottBox

/-! The affine shift obstructs replacing the minimum spacing by a product of
spacings without an additive error term. This concerns the second question of
MO361379, not its correctly registered first bound. -/
namespace Lattice361379Counterexample
open Matrix

lemma scalar_unique (r : ℕ) (hr : 1  ≤  r) (x : ℝ) (hlo : 1  <  x) (hhi : x  ≤  2)
    (h : ∃z:ℤ,x-2=(r:ℝ)*z) : x=2 := by
  obtain ⟨z,hz⟩ := h
  have hr' : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hprod : (r:ℝ)*z ≤ 0 := by linarith
  have hzn : z ≤ 0 := by
    by_contra hh
    have hz' : (0:ℝ) < z := by exact_mod_cast (show 0 < z by omega)
    have hm := mul_pos hr' hz'
    linarith
  have hzp : 0 ≤ z := by
    by_contra hh
    have hz' : (z:ℝ) ≤ -1 := by exact_mod_cast (show z ≤ -1 by omega)
    have hr1 : (1:ℝ) ≤ r := by exact_mod_cast hr
    have hm := mul_le_mul_of_nonneg_left hz' hr'.le
    nlinarith
  have hz0:z=0 := by omega
  rw [hz0] at hz
  norm_num at hz
  linarith

/-- The exact one-dimensional dyadic-box solution set for A=1,b=-2,N=1. -/
theorem solution_set (r : ℕ) (hr : 1  ≤  r) :
    {v : Fin 1 → ℝ | (∀i,1 < v i ∧ v i ≤ 2) ∧
      ∀i,∃z:ℤ,(((1 : Matrix (Fin 1) (Fin 1) ℤ).map (Int.cast : ℤ→ℝ)).mulVec v +
        (fun _ : Fin 1 => (-2:ℝ))) i = (r:ℝ)*z} = {fun _=> (2:ℝ)} := by
  ext v
  constructor
  · rintro ⟨hb,hl⟩
    apply Set.mem_singleton_iff.mpr
    funext i
    obtain ⟨z,hz⟩ := hl i
    have he : v i-2=(r:ℝ)*z := by simpa [sub_eq_add_neg] using hz
    exact scalar_unique r hr (v i) (hb i).1 (hb i).2 ⟨z,he⟩
  · rintro rfl
    constructor
    · norm_num
    · intro i
      exact ⟨0,by simp⟩

/-- For every nonnegative proposed constant, an integral spacing defeats the
K*N/r bound, despite a nonsingular bounded matrix and M=N=C=1. -/
theorem counterexample (K : ℝ) (hK : 0  ≤  K) :
    ∃r:ℕ,1 ≤ r ∧ K < (r:ℝ) ∧
      let S : Set (Fin 1→ℝ) :=
        {v | (∀i,1 < v i ∧ v i ≤ 2) ∧
          ∀i,∃z:ℤ,(((1 : Matrix (Fin 1) (Fin 1) ℤ).map (Int.cast : ℤ→ℝ)).mulVec v +
            (fun _ : Fin 1 => (-2:ℝ))) i=(r:ℝ)*z}
      S={fun _=>(2:ℝ)} ∧ S.Finite ∧ S.ncard=1 ∧ K/(r:ℝ) < (S.ncard:ℝ) := by
  obtain ⟨r,hr⟩ := exists_nat_gt K
  have hrpos : 0 < r := by exact_mod_cast (lt_of_le_of_lt hK hr)
  refine ⟨r,by omega,hr,?_⟩
  dsimp only
  rw [solution_set r (by omega)]
  simp only [Set.finite_singleton,Set.ncard_singleton,Nat.cast_one,true_and]
  exact (div_lt_one (by exact_mod_cast hrpos)).mpr hr

lemma datum_checks :
    (1 : Matrix (Fin 1) (Fin 1) ℤ).det≠0 ∧
    (∀i j : Fin 1, (|(1 : Matrix (Fin 1) (Fin 1) ℤ) i j|:ℝ) ≤ 1) := by
  simp

end Lattice361379Counterexample

open Finset Matrix

namespace HelfgottBox

/-- The translated lattice has only finitely many points in the box. Keeping the
individual enlarged side lengths gives a sharper bound than the proposed constant. -/
theorem lattice_count {n : ℕ} (M C : ℝ) (N : Fin n → ℝ) (r : Fin n → ℤ)
    (A : Matrix (Fin n) (Fin n) ℤ) (b : Fin n → ℝ)
    (hn : 1 ≤ n) (hM : 1 ≤ M) (hN : ∀ i, M ≤ N i) (hr : ∀ i, M ≤ r i)
    (hA : ∀ i j, (|A i j| : ℝ) ≤ C) (hdet : A.det ≠ 0) :
    let V := {v : Fin n → ℝ | (∀ i, N i < v i ∧ v i ≤ 2 * N i) ∧
      ∀ i, ∃ z : ℤ, ((A.map (Int.cast : ℤ → ℝ)).mulVec v + b) i = r i * z}
    V.Finite ∧ (V.ncard : ℝ) ≤ n.factorial * ∏ i, (1 + C * N i / M) ∧
      (V.ncard : ℝ) ≤ 2 ^ n * n.factorial * C ^ n * ∏ i, (N i / M) := by
  dsimp only
  let V := {v : Fin n → ℝ | (∀ i, N i < v i ∧ v i ≤ 2 * N i) ∧
    ∀ i, ∃ z : ℤ, ((A.map (Int.cast : ℤ → ℝ)).mulVec v + b) i = r i * z}
  have hC := coefficient_lower_bound hn A hA hdet
  have hCpos : 0 < C := by linarith
  have hMpos : 0 < M := by linarith
  have hbox : ∀ x ∈ V, ∀ i, N i < x i ∧ x i ≤ 2 * N i := fun _ hx => hx.1
  have hsep : ∀ x ∈ V, ∀ y ∈ V, x ≠ y → M / C ≤ ∑ j, |x j - y j| :=
    fun x hx y hy hxy => row_separation A hdet hCpos hMpos hA r hr b x y hxy hx.2 hy.2
  obtain ⟨hf, hs⟩ := Lattice361379.packing_finite_and_bound n V N (M/C) (div_pos hMpos hCpos)
    (fun i => hMpos.le.trans (hN i)) hbox hsep
  have he (i : Fin n) : (N i + M/C)/(M/C) = 1 + C * N i/M := by field_simp; ring
  simp only [he] at hs
  exact ⟨hf, hs, (Lattice361379.packing_crude_bound n V N M C hMpos hC hN hbox hsep).2⟩

end HelfgottBox

theorem OMA.solution : type_of% @OMA.S_mo_361379.main := by
  intro n M C N r A b hn hM hN hr hA hdet
  exact (HelfgottBox.lattice_count M C N r A b hn hM hN hr hA hdet).2.2
