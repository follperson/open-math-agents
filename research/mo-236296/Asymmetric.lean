import OMAStatements.S_mo_236296

/-!
# Finite-time bounds for the asymmetric self-adjusting random walk

For the two increment laws in the registered problem, write α for the magnitude
of the inward drift, σ² for their common variance, and q = α² + σ². The main
theorem checks the proposed first absolute moment bound q/α at all indices
0 through 4. It also gives a variance-dependent range at each parity. The
index is the number of increments from the initial point mass at zero.

Let aₙ be the first absolute moment and sₙ the second moment at time n. The
proof integrates the one-step quadratic expansion on the two sign branches
to obtain sₙ₊₁ = sₙ + q − 2αaₙ. The triangle inequality gives
α ≤ aₙ + aₙ₊₁ and aₙ₊₁ ≤ aₙ + √q. It follows that s₂ₖ ≤ 2kσ² and
s₂ₖ₊₁ ≤ α² + (2k+1)σ². The proof at n = 3 also uses the upper triangle
inequality. Deterministic increments −α and α attain q/α at every odd index.

## Credits

Kasper posed the original question at https://mathoverflow.net/questions/236296.
The registered Lean walk and theorem statement are due to GitHub user i-kacba.
Their project notes also describe the mirrored-law argument and a general
factor-two estimate. Oceanswave developed a separate project reduction for
reflected laws and an initial interval, in
https://github.com/lefttosolve2/open-math-agents/pull/183893.

Andrew Follmann (GitHub follperson), with OpenAI Codex (gpt-6.2-astra), developed these
asymmetric parity bounds and the four-step proof, formalized the sign-selected
measure, moment identities and finite-time estimates, and verified the
single-file result against the registered walk. The proofs use Mathlib.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators

open OMA.S_mo_236296
namespace OscillatingWalk

noncomputable section

variable (μA μB : ProbabilityMeasure ℝ)

/-- The one-step coupling of current position and the selected increment. -/
def walkPairLaw (n : ℕ) : Measure (ℝ × ℝ) :=
  (((walkLaw (μA : Measure ℝ) (μB : Measure ℝ) n).restrict (Set.Ici 0)).prod
      (μA : Measure ℝ)) +
    (((walkLaw (μA : Measure ℝ) (μB : Measure ℝ) n).restrict (Set.Iio 0)).prod
      (μB : Measure ℝ))

theorem walkLaw_succ_eq_map_pairLaw (n : ℕ) :
    walkLaw (μA : Measure ℝ) (μB : Measure ℝ) (n + 1) =
      Measure.map (fun p : ℝ × ℝ => p.1 + p.2) (walkPairLaw μA μB n) := by
  rw [walkLaw]
  dsimp [walkPairLaw]
  rw [Measure.map_add _ _ (by fun_prop)]

theorem walkPairLaw_univ (n : ℕ)
    (hμ : (walkLaw (μA : Measure ℝ) (μB : Measure ℝ) n) Set.univ = 1) :
    walkPairLaw μA μB n Set.univ = 1 := by
  simp only [walkPairLaw, Measure.add_apply]
  rw [← Set.univ_prod_univ]
  simp only [Measure.prod_prod, Measure.restrict_apply_univ,
    IsProbabilityMeasure.measure_univ, mul_one]
  have hd : Disjoint (Set.Iio (0 : ℝ)) (Set.Ici 0) := Set.Iio_disjoint_Ici le_rfl
  calc
    (walkLaw (μA : Measure ℝ) (μB : Measure ℝ) n) (Set.Ici 0) +
        (walkLaw (μA : Measure ℝ) (μB : Measure ℝ) n) (Set.Iio 0) =
        (walkLaw (μA : Measure ℝ) (μB : Measure ℝ) n) (Set.Iio 0 ∪ Set.Ici 0) := by
          rw [add_comm, measure_union hd measurableSet_Ici]
    _ = 1 := by simpa [Set.Iio_union_Ici] using hμ

theorem walkLaw_isProbabilityMeasure : ∀ n : ℕ,
    IsProbabilityMeasure (walkLaw (μA : Measure ℝ) (μB : Measure ℝ) n) := by
  intro n
  induction n with
  | zero => simpa [walkLaw] using (Measure.dirac.isProbabilityMeasure (x := (0 : ℝ)))
  | succ n ih =>
      rw [walkLaw_succ_eq_map_pairLaw]
      constructor
      rw [Measure.map_apply (by fun_prop) MeasurableSet.univ]
      exact walkPairLaw_univ μA μB n (IsProbabilityMeasure.measure_univ)

theorem walkPairLaw_integrable_add_sq {n : ℕ}
    (hX : MemLp (fun x : ℝ => x) 2 (walkLaw (μA : Measure ℝ) (μB : Measure ℝ) n))
    (hA : MemLp (fun x : ℝ => x) 2 (μA : Measure ℝ))
    (hB : MemLp (fun x : ℝ => x) 2 (μB : Measure ℝ)) :
    Integrable (fun p : ℝ × ℝ => (p.1 + p.2) ^ 2) (walkPairLaw μA μB n) := by
  let _ : IsProbabilityMeasure (walkLaw (μA : Measure ℝ) (μB : Measure ℝ) n) :=
    walkLaw_isProbabilityMeasure μA μB n
  apply Integrable.add_measure
  · have hx : MemLp (fun p : ℝ × ℝ => p.1) 2
        (((walkLaw (μA : Measure ℝ) (μB : Measure ℝ) n).restrict (Set.Ici 0)).prod
          (μA : Measure ℝ)) := by
      exact (hX.restrict (Set.Ici 0)).comp_fst _
    have hy : MemLp (fun p : ℝ × ℝ => p.2) 2
        (((walkLaw (μA : Measure ℝ) (μB : Measure ℝ) n).restrict (Set.Ici 0)).prod
          (μA : Measure ℝ)) := by
      exact hA.comp_snd _
    simpa only [Pi.add_apply] using (hx.add hy).integrable_sq
  · have hx : MemLp (fun p : ℝ × ℝ => p.1) 2
        (((walkLaw (μA : Measure ℝ) (μB : Measure ℝ) n).restrict (Set.Iio 0)).prod
          (μB : Measure ℝ)) := by
      exact (hX.restrict (Set.Iio 0)).comp_fst _
    have hy : MemLp (fun p : ℝ × ℝ => p.2) 2
        (((walkLaw (μA : Measure ℝ) (μB : Measure ℝ) n).restrict (Set.Iio 0)).prod
          (μB : Measure ℝ)) := by
      exact hB.comp_snd _
    simpa only [Pi.add_apply] using (hx.add hy).integrable_sq

theorem walkLaw_integrable_sq (hA : MemLp (fun x : ℝ => x) 2 (μA : Measure ℝ))
    (hB : MemLp (fun x : ℝ => x) 2 (μB : Measure ℝ)) :
    ∀ n : ℕ, Integrable (fun x : ℝ => x ^ 2)
      (walkLaw (μA : Measure ℝ) (μB : Measure ℝ) n) := by
  intro n
  induction n with
  | zero => simpa [walkLaw] using
      (integrable_dirac (f := fun x : ℝ => x ^ 2) (a := (0 : ℝ)) (by simp))
  | succ n ih =>
      rw [walkLaw_succ_eq_map_pairLaw]
      apply (integrable_map_measure (by fun_prop) (by fun_prop)).2
      have hX : MemLp (fun x : ℝ => x) 2 (walkLaw (μA : Measure ℝ) (μB : Measure ℝ) n) :=
        (memLp_two_iff_integrable_sq (by fun_prop)).2 ih
      simpa [Function.comp_def] using walkPairLaw_integrable_add_sq μA μB hX hA hB

theorem walkLaw_memLp_two (hA : MemLp (fun x : ℝ => x) 2 (μA : Measure ℝ))
    (hB : MemLp (fun x : ℝ => x) 2 (μB : Measure ℝ)) :
    ∀ n : ℕ, MemLp (fun x : ℝ => x) 2
      (walkLaw (μA : Measure ℝ) (μB : Measure ℝ) n) := by
  intro n
  exact (memLp_two_iff_integrable_sq (by fun_prop)).2
    (walkLaw_integrable_sq μA μB hA hB n)

end

end OscillatingWalk

open MeasureTheory ProbabilityTheory

namespace OscillatingWalk

variable {Ω : Type*} [MeasurableSpace Ω]

theorem absolute_jensen {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    (∫ x, |f x| ∂μ)^2 ≤ ∫ x, (f x)^2 ∂μ := by
  have hLp : MemLp (fun x => |f x|) 2 μ := hf.norm
  have h := variance_nonneg (X := fun x => |f x|) (μ := μ)
  rw [variance_eq_sub hLp] at h
  simpa only [Pi.pow_apply, sq_abs, sub_nonneg] using h

theorem increment_abs_bounds {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Ω → ℝ} {α q : ℝ} (hf : MemLp f 2 μ)
    (hmean : |∫ x, f x ∂μ| = α) (hm2 : (∫ x, (f x)^2 ∂μ) = q) :
    α ≤ (∫ x, |f x| ∂μ) ∧ (∫ x, |f x| ∂μ) ≤ Real.sqrt q := by
  constructor
  · rw [← hmean]
    exact norm_integral_le_integral_norm f
  · apply Real.le_sqrt_of_sq_le
    rw [← hm2]
    exact absolute_jensen hf

theorem pair_triangle_bounds {μ : Measure Ω} {x y : Ω → ℝ}
    (hx : Integrable x μ) (hy : Integrable y μ) :
    (∫ p, |y p| ∂μ) ≤ (∫ p, |x p| ∂μ) + ∫ p, |x p + y p| ∂μ ∧
    (∫ p, |x p + y p| ∂μ) ≤ (∫ p, |x p| ∂μ) + ∫ p, |y p| ∂μ := by
  have hs : Integrable (fun p => |x p + y p|) μ := (hx.add hy).abs
  constructor
  · rw [← integral_add hx.abs hs]
    apply integral_mono hy.abs (hx.abs.add hs)
    intro p
    calc
      |y p| = |(-x p) + (x p + y p)| := by ring_nf
      _ ≤ |x p| + |x p + y p| := by simpa using abs_add_le (-x p) (x p + y p)
  · rw [← integral_add hx.abs hy.abs]
    exact integral_mono hs (hx.abs.add hy.abs) fun p => abs_add_le (x p) (y p)

end OscillatingWalk

open MeasureTheory
namespace OscillatingWalk

variable {μ A B : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure A]
    [IsProbabilityMeasure B]

/-- Select the increment law from the sign of the current position. -/
noncomputable abbrev joint (μ A B : Measure ℝ) :=
  ((μ.restrict (Set.Ici 0)).prod A) + ((μ.restrict (Set.Iio 0)).prod B)

theorem joint_second_integral {f : ℝ → ℝ} (hA : Integrable f A) (hB : Integrable f B) :
    (∫ p : ℝ × ℝ, f p.2 ∂joint μ A B) =
      μ.real (Set.Ici 0) * (∫ x, f x ∂A) + μ.real (Set.Iio 0) * (∫ x, f x ∂B) := by
  have ha := hA.comp_snd (μ.restrict (Set.Ici 0))
  have hb := hB.comp_snd (μ.restrict (Set.Iio 0))
  rw [joint, integral_add_measure ha hb, integral_prod _ ha, integral_prod _ hb]
  simp [Measure.real]

theorem joint_second_between {f : ℝ → ℝ} (hA : Integrable f A) (hB : Integrable f B)
    {lo hi : ℝ} (ha : (∫ x, f x ∂A) ∈ Set.Icc lo hi)
    (hb : (∫ x, f x ∂B) ∈ Set.Icc lo hi) :
    (∫ p : ℝ × ℝ, f p.2 ∂joint μ A B) ∈ Set.Icc lo hi := by
  rw [joint_second_integral hA hB]
  have hmass : μ.real (Set.Ici 0) + μ.real (Set.Iio 0) = 1 := by
    simpa using (measureReal_add_measureReal_compl (μ := μ) (measurableSet_Ici (a := (0:ℝ))))
  have hp := measureReal_nonneg (μ := μ) (s := Set.Ici (0 : ℝ))
  have hn := measureReal_nonneg (μ := μ) (s := Set.Iio (0 : ℝ))
  constructor
  · calc
      lo = μ.real (Set.Ici 0) * lo + μ.real (Set.Iio 0) * lo := by rw [← add_mul, hmass, one_mul]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left ha.1 hp) (mul_le_mul_of_nonneg_left hb.1 hn)
  · calc
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left ha.2 hp) (mul_le_mul_of_nonneg_left hb.2 hn)
      _ = hi := by rw [← add_mul, hmass, one_mul]

theorem joint_first_integral {f : ℝ → ℝ} (h : Integrable f μ) :
    (∫ p : ℝ × ℝ, f p.1 ∂joint μ A B) = ∫ x, f x ∂μ := by
  have ha := (h.restrict (s := Set.Ici 0)).comp_fst A
  have hb := (h.restrict (s := Set.Iio 0)).comp_fst B
  rw [joint, integral_add_measure ha hb, integral_prod _ ha, integral_prod _ hb]
  simp only [integral_const, Measure.real, IsProbabilityMeasure.measure_univ, ENNReal.toReal_one, one_smul]
  rw [← integral_add_measure h.restrict h.restrict]
  rw [← Set.compl_Ici, Measure.restrict_add_restrict_compl measurableSet_Ici]

omit [IsProbabilityMeasure μ] in
theorem joint_first_integrable {f : ℝ → ℝ} (h : Integrable f μ) :
    Integrable (fun p : ℝ × ℝ => f p.1) (joint μ A B) :=
  ((h.restrict (s := Set.Ici 0)).comp_fst A).add_measure
    ((h.restrict (s := Set.Iio 0)).comp_fst B)

theorem joint_second_integrable {f : ℝ → ℝ} (hA : Integrable f A) (hB : Integrable f B) :
    Integrable (fun p : ℝ × ℝ => f p.2) (joint μ A B) :=
  (hA.comp_snd _).add_measure (hB.comp_snd _)

end OscillatingWalk

open MeasureTheory

namespace OscillatingWalk

theorem joint_cross_drift {μ A B : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure A] [IsProbabilityMeasure B] {α : ℝ}
    (h : Integrable (fun x : ℝ => x) μ) (hA : Integrable (fun x : ℝ => x) A)
    (hB : Integrable (fun x : ℝ => x) B)
    (hmA : (∫ x, x ∂A) = -α) (hmB : (∫ x, x ∂B) = α) :
    (∫ p : ℝ × ℝ, p.1*p.2 ∂joint μ A B) = -α * ∫ x, |x| ∂μ := by
  have hp : (∫ x in Set.Ici 0, |x| ∂μ) = ∫ x in Set.Ici 0, x ∂μ :=
    setIntegral_congr_fun measurableSet_Ici (fun _ hx => abs_of_nonneg hx)
  have hn : (∫ x in Set.Iio 0, |x| ∂μ) = -(∫ x in Set.Iio 0, x ∂μ) := by
    rw [← integral_neg]
    exact setIntegral_congr_fun measurableSet_Iio (fun _ hx => abs_of_neg hx)
  have hsplit : (∫ x in Set.Ici 0, |x| ∂μ) + (∫ x in Set.Iio 0, |x| ∂μ) = ∫ x, |x| ∂μ := by
    rw [← integral_add_measure h.abs.restrict h.abs.restrict]
    rw [← Set.compl_Ici, Measure.restrict_add_restrict_compl measurableSet_Ici]
  rw [hp, hn] at hsplit
  rw [joint, integral_add_measure (h.restrict.mul_prod hA) (h.restrict.mul_prod hB)]
  rw [integral_prod_mul (fun x : ℝ => x) (fun x : ℝ => x), integral_prod_mul (fun x : ℝ => x) (fun x : ℝ => x), hmA, hmB, ← hsplit]
  ring

end OscillatingWalk

open MeasureTheory ProbabilityTheory OMA.S_mo_236296

namespace OscillatingWalk

theorem joint_square_drift {μ A B : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure A] [IsProbabilityMeasure B] {α q : ℝ}
    (h : MemLp (fun x : ℝ => x) 2 μ) (hA : MemLp (fun x : ℝ => x) 2 A)
    (hB : MemLp (fun x : ℝ => x) 2 B)
    (hmA : (∫ x, x ∂A) = -α) (hmB : (∫ x, x ∂B) = α)
    (hqA : (∫ x, x^2 ∂A) = q) (hqB : (∫ x, x^2 ∂B) = q) :
    (∫ p : ℝ × ℝ, (p.1+p.2)^2 ∂joint μ A B) =
      (∫ x, x^2 ∂μ) + q - 2*α*(∫ x, |x| ∂μ) := by
  let C := joint μ A B
  have hxs : Integrable (fun p : ℝ × ℝ => p.1^2) C := joint_first_integrable h.integrable_sq
  have hys : Integrable (fun p : ℝ × ℝ => p.2^2) C :=
    joint_second_integrable hA.integrable_sq hB.integrable_sq
  have hxy : Integrable (fun p : ℝ × ℝ => p.1*p.2) C :=
    (((h.integrable one_le_two).restrict (s := Set.Ici 0)).mul_prod
      (hA.integrable one_le_two)).add_measure
    (((h.integrable one_le_two).restrict (s := Set.Iio 0)).mul_prod (hB.integrable one_le_two))
  have hyy : (∫ p : ℝ × ℝ, p.2^2 ∂C) = q := by
    have hq := joint_second_between (μ := μ) hA.integrable_sq hB.integrable_sq
      (show (∫ x, x^2 ∂A) ∈ Set.Icc q q by simp [hqA])
      (show (∫ x, x^2 ∂B) ∈ Set.Icc q q by simp [hqB])
    exact le_antisymm hq.2 hq.1
  have hform (p : ℝ × ℝ) : (p.1+p.2)^2 = (p.1^2 + 2*(p.1*p.2)) + p.2^2 := by ring
  change (∫ p : ℝ × ℝ, (p.1+p.2)^2 ∂C) = _
  simp_rw [hform]
  have hsub : Integrable (fun p : ℝ × ℝ => p.1^2 + 2*(p.1*p.2)) C := hxs.add (hxy.const_mul 2)
  rw [integral_add hsub hys, integral_add hxs (hxy.const_mul 2),
    integral_const_mul, joint_cross_drift (h.integrable one_le_two) (hA.integrable one_le_two)
      (hB.integrable one_le_two) hmA hmB, joint_first_integral h.integrable_sq, hyy]
  ring

theorem concrete_square_drift (A B : ProbabilityMeasure ℝ) {α σ : ℝ} (n : ℕ)
    (mass : IsProbabilityMeasure (walkLaw A B n))
    (h : MemLp (fun x : ℝ => x) 2 (walkLaw A B n)) (hA : MemLp (fun x : ℝ => x) 2 (A : Measure ℝ))
    (hB : MemLp (fun x : ℝ => x) 2 (B : Measure ℝ)) (hmA : (∫ x, x ∂(A : Measure ℝ)) = -α)
    (hmB : (∫ x, x ∂(B : Measure ℝ)) = α)
    (hvA : variance (fun x : ℝ => x) (A : Measure ℝ) = σ^2)
    (hvB : variance (fun x : ℝ => x) (B : Measure ℝ) = σ^2) :
    (∫ x, x^2 ∂walkLaw A B (n+1)) =
      (∫ x, x^2 ∂walkLaw A B n) + (α^2+σ^2) - 2*α*(∫ x, |x| ∂walkLaw A B n) := by
  let _ := mass
  have hs : walkLaw A B (n+1) = Measure.map (fun p : ℝ × ℝ => p.1+p.2)
      (joint (walkLaw A B n) (A : Measure ℝ) (B : Measure ℝ)) := by
    rw [walkLaw]
    exact (Measure.map_add _ _ (by fun_prop)).symm
  rw [hs, integral_map (by fun_prop) (by fun_prop)]
  apply joint_square_drift h hA hB hmA hmB
  · rw [variance_eq_sub hA] at hvA
    simp only [Pi.pow_apply, hmA] at hvA
    linarith [neg_sq α]
  · rw [variance_eq_sub hB] at hvB
    simp only [Pi.pow_apply, hmB] at hvB
    linarith

end OscillatingWalk

namespace OscillatingWalk

/-- Two applications of the quadratic drift bound the second moment on each parity. -/
theorem parity_second_moment (a s : ℕ → ℝ) (α v : ℝ) (hα : 0 ≤ α)
    (s0 : s 0 = 0) (a0 : a 0 = 0)
    (balance : ∀ n, s (n+1) = s n + (α^2+v) - 2*α*a n)
    (adj : ∀ n, α ≤ a n + a (n+1)) :
    ∀ k : ℕ, s (2*k) ≤ 2*k*v ∧ s (2*k+1) ≤ α^2+(2*k+1)*v := by
  have htwo (n : ℕ) : s (n+2) ≤ s n + 2*v := by
    rw [show n+2=(n+1)+1 by omega, balance, balance n]
    nlinarith [mul_nonneg hα (sub_nonneg.mpr (adj n))]
  intro k
  induction k with
  | zero => simp [s0, a0, balance 0]
  | succ k ih =>
    constructor
    · rw [show 2*(k+1)=2*k+2 by omega]
      have h := htwo (2*k)
      push_cast
      linarith [ih.1]
    · rw [show 2*(k+1)+1=(2*k+1)+2 by omega]
      have h := htwo (2*k+1)
      push_cast
      linarith [ih.2]

/-- The sharp conjectured first-moment estimate holds through four steps
for any laws with the exact inward drift and common increment variance. -/
theorem first_four (a s : ℕ → ℝ) (α v : ℝ) (hα : 0 < α) (hv : 0 ≤ v)
    (s0 : s 0 = 0) (a0 : a 0 = 0)
    (hJ : ∀ n, a n ^2 ≤ s n)
    (balance : ∀ n, s (n+1) = s n + (α^2+v) - 2*α*a n)
    (adj : ∀ n, α ≤ a n + a (n+1))
    (up : ∀ n, a (n+1) ≤ a n + Real.sqrt (α^2+v)) :
    ∀ n : ℕ, n ≤ 4 → a n ≤ (α^2+v)/α := by
  let q := α^2+v
  let r := Real.sqrt q
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r^2 = q := Real.sq_sqrt hq
  have hscale {x : ℝ} (h : x^2 * α^2 ≤ q^2) : x ≤ q/α := by
    apply (le_div_iff₀ hα).2
    by_contra! hh
    nlinarith [mul_pos (sub_pos.mpr hh) (show 0 < x*α+q by linarith)]
  have ev := parity_second_moment a s α v hα.le s0 a0 balance adj
  have bound_even {n : ℕ} (hn : s n ≤ 4*v) : a n ≤ q/α := by
    apply hscale
    have hh := mul_le_mul_of_nonneg_right ((hJ n).trans hn) (sq_nonneg α)
    dsimp [q]
    nlinarith [sq_nonneg (α^2-v)]
  intro n hn
  interval_cases n
  · rw [a0]; exact div_nonneg hq hα.le
  · apply hscale
    have hh := mul_le_mul_of_nonneg_right (hJ 1) (sq_nonneg α)
    have h1 := balance 0
    simp only [s0, a0, mul_zero, sub_zero, zero_add] at h1
    rw [h1] at hh
    dsimp [q]
    nlinarith [mul_nonneg hv (sq_nonneg α), sq_nonneg v]
  · apply bound_even
    have he := (ev 1).1
    norm_num at he
    linarith
  · by_contra! h
    change q/α < a 3 at h
    have hsmall : q < a 3 * α := (div_lt_iff₀ hα).mp h
    have hA : α ≤ a 1 := by simpa [a0] using adj 0
    have hu : a 3 ≤ a 2 + r := up 2
    have hsum : s 3 = 3*q-2*α*(a 1+a 2) := by
      dsimp [q]
      have h0 := balance 0
      have h1 := balance 1
      have h2 := balance 2
      norm_num [s0, a0] at h0 h1 h2
      linarith
    have haux : a 3 ^2 ≤ q - 2*α^2 + 2*α*r := by
      have h2 := mul_le_mul_of_nonneg_right hu hα.le
      have h1 := mul_le_mul_of_nonneg_right hA hα.le
      nlinarith [hJ 3]
    have cert : 0 ≤ (r-α)^2*(r^2+2*α*r+2*α^2) := by positivity
    apply (not_lt_of_ge (hscale ?_)) h
    have hh := mul_le_mul_of_nonneg_right haux (sq_nonneg α)
    calc
      _ ≤ (q-2*α^2+2*α*r)*α^2 := hh
      _ ≤ q^2 := by rw [← hr2]; nlinarith only [cert]
  · apply bound_even
    simpa only [Nat.cast_ofNat, Nat.reduceMul, Nat.reduceAdd, show (2:ℝ)*2=4 by norm_num] using (ev 2).1

end OscillatingWalk

namespace OscillatingWalk

/-- A second-moment bound on each parity gives an explicit window in the
dimensionless variance ratio. This statement includes zero variance. -/
theorem noise_windows (a s : ℕ → ℝ) {α v : ℝ} (hα : 0 < α) (hv : 0 ≤ v)
    (hJ : ∀ n, (a n)^2 ≤ s n)
    (hpar : ∀ k : ℕ, s (2*k) ≤ 2*k*v ∧ s (2*k+1) ≤ α^2+(2*k+1)*v) (k : ℕ) :
    (2*k*v*α^2 ≤ (α^2+v)^2 → a (2*k) ≤ (α^2+v)/α) ∧
    ((2*k+1)*v*α^2 ≤ 2*α^2*v+v^2 → a (2*k+1) ≤ (α^2+v)/α) := by
  have bound {x : ℝ} (h : x^2*α^2 ≤ (α^2+v)^2) : x ≤ (α^2+v)/α := by
    apply (le_div_iff₀ hα).2
    by_contra! hbad
    have hq : 0 ≤ α^2 + v := by positivity
    nlinarith only [h, mul_pos (sub_pos.mpr hbad) (show 0 < x*α+(α^2+v) by linarith)]
  constructor
  · intro hk
    exact bound ((mul_le_mul_of_nonneg_right ((hJ _).trans (hpar k).1) (sq_nonneg α)).trans hk)
  · intro hk
    apply bound
    have h := mul_le_mul_of_nonneg_right ((hJ _).trans (hpar k).2) (sq_nonneg α)
    nlinarith only [h, hk]

end OscillatingWalk

open MeasureTheory ProbabilityTheory OMA.S_mo_236296

namespace OscillatingWalk

/-- The only walk-dependent inputs here are preservation of finite variance,
total mass, and the one-step second-moment identity. -/
theorem finite_horizon_of_drift (A B : ProbabilityMeasure ℝ) (α σ : ℝ) (hα : 0 < α)
    (hA : MemLp (fun x : ℝ => x) 2 (A : Measure ℝ))
    (hB : MemLp (fun x : ℝ => x) 2 (B : Measure ℝ))
    (hmeanA : (∫ x, x ∂(A : Measure ℝ)) = -α) (hmeanB : (∫ x, x ∂(B : Measure ℝ)) = α)
    (hvA : variance (fun x : ℝ => x) (A : Measure ℝ) = σ^2)
    (hvB : variance (fun x : ℝ => x) (B : Measure ℝ) = σ^2)
    (mass : ∀ n, IsProbabilityMeasure (walkLaw A B n))
    (m2 : ∀ n, MemLp (fun x : ℝ => x) 2 (walkLaw A B n))
    (drift : ∀ n, (∫ x, x^2 ∂walkLaw A B (n+1)) =
      (∫ x, x^2 ∂walkLaw A B n) + (α^2+σ^2) - 2*α*(∫ x, |x| ∂walkLaw A B n)) :
    (∀ n : ℕ, n ≤ 4 → (∫ x, |x| ∂walkLaw A B n) ≤ (α^2+σ^2)/α) ∧
    (∀ k : ℕ, (∫ x, x^2 ∂walkLaw A B (2*k)) ≤ 2*k*σ^2 ∧
      (∫ x, x^2 ∂walkLaw A B (2*k+1)) ≤ α^2+(2*k+1)*σ^2) := by
  let a := fun n => ∫ x, |x| ∂walkLaw A B n
  let s := fun n => ∫ x, x^2 ∂walkLaw A B n
  have a0 : a 0 = 0 := by simp [a, walkLaw]
  have s0 : s 0 = 0 := by simp [s, walkLaw]
  have jensen (n : ℕ) : (a n)^2 ≤ s n := by
    let _ := mass n
    exact absolute_jensen (m2 n)
  have hmA : (∫ x, x^2 ∂(A : Measure ℝ)) = α^2 + σ^2 := by
    rw [variance_eq_sub hA] at hvA
    simp only [Pi.pow_apply, hmeanA] at hvA
    linarith [neg_sq α]
  have hmB : (∫ x, x^2 ∂(B : Measure ℝ)) = α^2 + σ^2 := by
    rw [variance_eq_sub hB] at hvB
    simp only [Pi.pow_apply, hmeanB] at hvB
    linarith
  have bA := increment_abs_bounds hA (show |∫ x, x ∂(A : Measure ℝ)| = α by
    rw [hmeanA, abs_neg, abs_of_pos hα]) hmA
  have bB := increment_abs_bounds hB (show |∫ x, x ∂(B : Measure ℝ)| = α by
    rw [hmeanB, abs_of_pos hα]) hmB
  have step (n : ℕ) : α ≤ a n + a (n+1) ∧ a (n+1) ≤ a n + Real.sqrt (α^2+σ^2) := by
    let μ := walkLaw A B n
    let _ : IsProbabilityMeasure μ := mass n
    let C := joint μ (A : Measure ℝ) (B : Measure ℝ)
    have hs : walkLaw A B (n+1) = Measure.map (fun p : ℝ × ℝ => p.1+p.2) C := by
      rw [walkLaw]
      exact (Measure.map_add _ _ (by fun_prop)).symm
    have hfirst : (∫ p : ℝ × ℝ, |p.1| ∂C) = a n :=
      joint_first_integral ((m2 n).integrable (by norm_num)).abs
    have hsum : (∫ p : ℝ × ℝ, |p.1+p.2| ∂C) = a (n+1) := by
      dsimp only [a]
      rw [hs, integral_map (by fun_prop) (by fun_prop)]
    have hincr : (∫ p : ℝ × ℝ, |p.2| ∂C) ∈ Set.Icc α (Real.sqrt (α^2+σ^2)) :=
      joint_second_between ((hA.integrable (by norm_num)).abs) ((hB.integrable (by norm_num)).abs)
        bA bB
    have hx : Integrable (fun p : ℝ × ℝ => p.1) C :=
      joint_first_integrable ((m2 n).integrable (by norm_num))
    have hy : Integrable (fun p : ℝ × ℝ => p.2) C :=
      joint_second_integrable (hA.integrable (by norm_num)) (hB.integrable (by norm_num))
    obtain ⟨hl, hu⟩ := pair_triangle_bounds hx hy
    rw [hfirst, hsum] at hl hu
    exact ⟨hincr.1.trans hl, hu.trans (add_le_add le_rfl hincr.2)⟩
  exact ⟨first_four a s α (σ^2) hα (sq_nonneg σ) s0 a0 jensen drift
    (fun n => (step n).1) (fun n => (step n).2),
    parity_second_moment a s α (σ^2) hα.le s0 a0 drift (fun n => (step n).1)⟩

end OscillatingWalk

open MeasureTheory ProbabilityTheory OMA.S_mo_236296
namespace OscillatingWalk

theorem deterministic_pair (α : ℝ) (hα : 0 < α) (k : ℕ) :
    walkLaw (Measure.dirac (-α)) (Measure.dirac α) (2*k) = Measure.dirac 0 ∧
    walkLaw (Measure.dirac (-α)) (Measure.dirac α) (2*k+1) = Measure.dirac (-α) := by
  classical
  have step {n : ℕ} {x : ℝ}
      (hx : walkLaw (Measure.dirac (-α)) (Measure.dirac α) n = Measure.dirac x) :
      walkLaw (Measure.dirac (-α)) (Measure.dirac α) (n+1) =
        Measure.dirac (if 0 ≤ x then x-α else x+α) := by
    rw [walkLaw, hx]
    by_cases h : 0 ≤ x
    · simp [restrict_dirac, Set.mem_Ici, Set.mem_Iio, h, not_lt.mpr h,
        Measure.dirac_prod_dirac, Measure.map_dirac' (show Measurable (fun p : ℝ × ℝ => p.1 + p.2) by fun_prop), sub_eq_add_neg]
    · simp [restrict_dirac, Set.mem_Ici, Set.mem_Iio, h, lt_of_not_ge h,
        Measure.dirac_prod_dirac, Measure.map_dirac' (show Measurable (fun p : ℝ × ℝ => p.1 + p.2) by fun_prop)]
  have next {n : ℕ}
      (hz : walkLaw (Measure.dirac (-α)) (Measure.dirac α) n = Measure.dirac 0) :
      walkLaw (Measure.dirac (-α)) (Measure.dirac α) (n+1) = Measure.dirac (-α) := by
    simpa using step hz
  induction k with
  | zero =>
      have h0 : walkLaw (Measure.dirac (-α)) (Measure.dirac α) 0 = Measure.dirac 0 := rfl
      exact ⟨h0, next h0⟩
  | succ k ih =>
      have hz : walkLaw (Measure.dirac (-α)) (Measure.dirac α) (2*(k+1)) = Measure.dirac 0 := by
        rw [show 2*(k+1)=(2*k+1)+1 by omega]
        simpa [(by linarith : ¬ 0 ≤ -α)] using step ih.2
      exact ⟨hz, next hz⟩

/-- At every odd step the nonnegative-branch convention attains the proposed bound. -/
theorem deterministic_attains_bound (α : ℝ) (hα : 0 < α) (k : ℕ) :
    (∫ x, |x| ∂walkLaw (Measure.dirac (-α)) (Measure.dirac α) (2*k+1)) = (α^2+0^2)/α := by
  rw [(deterministic_pair α hα k).2]
  simp [abs_of_pos hα, pow_two, hα.ne']

end OscillatingWalk

open MeasureTheory ProbabilityTheory OMA.S_mo_236296

namespace OscillatingWalk

/-- Rigorous finite horizons for the original, possibly asymmetric, increment laws. -/
theorem asymmetric_finite_horizons (A B : ProbabilityMeasure ℝ) {α σ : ℝ}
    (hα : 0 < α) (hA : MemLp (fun x : ℝ => x) 2 (A : Measure ℝ))
    (hB : MemLp (fun x : ℝ => x) 2 (B : Measure ℝ))
    (hmA : (∫ x, x ∂(A : Measure ℝ)) = -α) (hmB : (∫ x, x ∂(B : Measure ℝ)) = α)
    (hvA : variance (fun x : ℝ => x) (A : Measure ℝ) = σ^2)
    (hvB : variance (fun x : ℝ => x) (B : Measure ℝ) = σ^2) :
    (∀ n : ℕ, n ≤ 4 → (∫ x, |x| ∂walkLaw A B n) ≤ (α^2+σ^2)/α) ∧
    (∀ k : ℕ, (∫ x, x^2 ∂walkLaw A B (2*k)) ≤ 2*k*σ^2 ∧
      (∫ x, x^2 ∂walkLaw A B (2*k+1)) ≤ α^2+(2*k+1)*σ^2) ∧
    (∀ k : ℕ,
      (2*k*σ^2*α^2 ≤ (α^2+σ^2)^2 → (∫ x, |x| ∂walkLaw A B (2*k)) ≤ (α^2+σ^2)/α) ∧
      ((2*k+1)*σ^2*α^2 ≤ 2*α^2*σ^2+(σ^2)^2 →
        (∫ x, |x| ∂walkLaw A B (2*k+1)) ≤ (α^2+σ^2)/α)) := by
  have mass := walkLaw_isProbabilityMeasure A B
  have sqInt := walkLaw_memLp_two A B hA hB
  obtain ⟨hfour, hpar⟩ := finite_horizon_of_drift A B α σ hα hA hB hmA hmB hvA hvB mass sqInt
    (fun n => concrete_square_drift A B n (mass n) (sqInt n) hA hB hmA hmB hvA hvB)
  refine ⟨hfour, hpar, fun k => noise_windows (fun n => ∫ x, |x| ∂walkLaw A B n)
    (fun n => ∫ x, x^2 ∂walkLaw A B n) hα (sq_nonneg σ) ?_ hpar k⟩
  intro n
  let _ := mass n
  exact absolute_jensen (sqInt n)

end OscillatingWalk
