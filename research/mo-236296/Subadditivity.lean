import OMAStatements.S_mo_236296

/-!
# Failure of subadditivity for an asymmetric self-adjusting walk

Let aₙ be the expected absolute position after n increments of the registered
walk. For each t ≥ 1, the negative-mean law puts mass 4t²/(4t²+1) at −1/2,
with its remaining mass at −1−2t². The positive-mean law gives the same
probability to 1+t and 1−t. Their means are −1 and 1 and both variances are t².

The first increment is strictly negative, so the second increment always uses
the positive-mean law. The four pairs of possible increments give a₁ = 1 and
a₂ = (4t³+2t²)/(4t²+1) ≥ t. Consequently, any proposed universal coefficient
in a₂ ≤ C(a₁+a₁) fails for some t. At t = 3 these moments are 1 and 126/37.
The registered all-time bound (1+t² in this family) remains open.

## Credits

Kasper posed the original question at https://mathoverflow.net/questions/236296.
GitHub user i-kacba supplied the Lean statement and the subadditivity argument
for reflected increment laws. Oceanswave formalized a reduction including
the reflected case in https://github.com/lefttosolve2/open-math-agents/pull/183893.
Andrew Follmann (GitHub follperson), using OpenAI Codex (gpt-6.2-astra),
constructed this asymmetric family and formalized its moments and its
unbounded violation of subadditivity. The proof uses Mathlib.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace WalkAtoms

noncomputable def mix (p : ℝ) (x y : ℝ) : Measure ℝ :=
  ENNReal.ofReal p • Measure.dirac x + ENNReal.ofReal (1-p) • Measure.dirac y

variable {p x y : ℝ}

lemma mix_isProbabilityMeasure (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (mix p x y) := by
  constructor
  rw [mix, Measure.add_apply, Measure.smul_apply, Measure.smul_apply]
  simp [
    ← ENNReal.ofReal_add hp0 (by linarith : 0 ≤ 1-p)]

lemma integrable_smul_dirac {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (f : α → ℝ) (c : ℝ≥0∞) (hc : c ≠ ∞) (a : α) : Integrable f (c • Measure.dirac a) := by
  exact (integrable_dirac (f := f) (a := a) (by finiteness)).smul_measure hc

lemma integrable_mix (f : ℝ → ℝ) : Integrable f (mix p x y) := by
  apply (integrable_smul_dirac f (ENNReal.ofReal p) ENNReal.ofReal_ne_top x).add_measure
  exact integrable_smul_dirac f (ENNReal.ofReal (1-p)) ENNReal.ofReal_ne_top y

lemma integral_mix (f : ℝ → ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (∫ t, f t ∂mix p x y) = p * f x + (1-p) * f y := by
  rw [mix, integral_add_measure (integrable_smul_dirac f (ENNReal.ofReal p)
      ENNReal.ofReal_ne_top x)
    (integrable_smul_dirac f (ENNReal.ofReal (1-p)) ENNReal.ofReal_ne_top y),
    integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  simp [smul_eq_mul, ENNReal.toReal_ofReal, hp0, sub_nonneg.mpr hp1]

lemma memLp_two_mix : MemLp (fun t : ℝ => t) 2 (mix p x y) := by
  apply (memLp_two_iff_integrable_sq (by fun_prop)).2
  exact integrable_mix (fun t => t^2)

lemma mean_mix (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (∫ t, t ∂mix p x y) = p*x + (1-p)*y := by
  simpa using integral_mix (p := p) (x := x) (y := y) (fun t => t) hp0 hp1

lemma absMoment_mix (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (∫ t, |t| ∂mix p x y) = p*|x| + (1-p)*|y| := by
  simpa using integral_mix (p := p) (x := x) (y := y) (fun t => |t|) hp0 hp1

lemma secondMoment_mix (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (∫ t, t^2 ∂mix p x y) = p*x^2 + (1-p)*y^2 := by
  simpa using integral_mix (p := p) (x := x) (y := y) (fun t => t^2) hp0 hp1

lemma mix_prod_mix (p q x y z w : ℝ) :
    (mix p x y).prod (mix q z w) =
      (ENNReal.ofReal p * ENNReal.ofReal q) • Measure.dirac (x,z) +
      (ENNReal.ofReal p * ENNReal.ofReal (1-q)) • Measure.dirac (x,w) +
      (ENNReal.ofReal (1-p) * ENNReal.ofReal q) • Measure.dirac (y,z) +
      (ENNReal.ofReal (1-p) * ENNReal.ofReal (1-q)) • Measure.dirac (y,w) := by
  simp only [mix, Measure.add_prod, Measure.prod_add, Measure.prod_smul_left,
    Measure.prod_smul_right, Measure.dirac_prod_dirac]
  ext s hs
  simp only [Measure.add_apply, Measure.smul_apply, Measure.dirac_apply, smul_eq_mul]
  ring

lemma integral_prod_mix (p q x y z w : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (f : ℝ × ℝ → ℝ) :
    (∫ t, f t ∂((mix p x y).prod (mix q z w))) =
      p*q*f (x,z) + p*(1-q)*f (x,w) +
        (1-p)*q*f (y,z) + (1-p)*(1-q)*f (y,w) := by
  rw [mix_prod_mix]
  rw [← ENNReal.ofReal_mul hp0,
    ← ENNReal.ofReal_mul hp0,
    ← ENNReal.ofReal_mul (sub_nonneg.mpr hp1),
    ← ENNReal.ofReal_mul (sub_nonneg.mpr hp1)]
  have h1 : Integrable f (ENNReal.ofReal (p*q) • Measure.dirac (x,z)) :=
    integrable_smul_dirac f _ ENNReal.ofReal_ne_top (x,z)
  have h2 : Integrable f (ENNReal.ofReal (p*(1-q)) • Measure.dirac (x,w)) :=
    integrable_smul_dirac f _ ENNReal.ofReal_ne_top (x,w)
  have h3 : Integrable f (ENNReal.ofReal ((1-p)*q) • Measure.dirac (y,z)) :=
    integrable_smul_dirac f _ ENNReal.ofReal_ne_top (y,z)
  have h4 : Integrable f (ENNReal.ofReal ((1-p)*(1-q)) • Measure.dirac (y,w)) :=
    integrable_smul_dirac f _ ENNReal.ofReal_ne_top (y,w)
  have h23 : Integrable f
      (ENNReal.ofReal ((1-p)*q) • Measure.dirac (y,z) +
       ENNReal.ofReal ((1-p)*(1-q)) • Measure.dirac (y,w)) := h3.add_measure h4
  have h234 : Integrable f
      (ENNReal.ofReal (p * (1-q)) • Measure.dirac (x,w) +
       (ENNReal.ofReal ((1-p)*q) • Measure.dirac (y,z) +
        ENNReal.ofReal ((1-p)*(1-q)) • Measure.dirac (y,w))) := h2.add_measure h23
  have heq :
      ENNReal.ofReal (p*q) • Measure.dirac (x,z) +
        (ENNReal.ofReal (p*(1-q)) • Measure.dirac (x,w) +
          (ENNReal.ofReal ((1-p)*q) • Measure.dirac (y,z) +
            ENNReal.ofReal ((1-p)*(1-q)) • Measure.dirac (y,w))) =
      ENNReal.ofReal (p*q) • Measure.dirac (x,z) +
        ENNReal.ofReal (p*(1-q)) • Measure.dirac (x,w) +
          ENNReal.ofReal ((1-p)*q) • Measure.dirac (y,z) +
            ENNReal.ofReal ((1-p)*(1-q)) • Measure.dirac (y,w) := by abel
  rw [← heq, integral_add_measure h1 h234,
    integral_smul_measure, integral_dirac,
    integral_add_measure h2 h23, integral_smul_measure, integral_dirac,
    integral_add_measure h3 h4, integral_smul_measure, integral_dirac,
    integral_smul_measure, integral_dirac]
  simp [smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal, hp0,
    sub_nonneg.mpr hp1, hq0, sub_nonneg.mpr hq1, mul_assoc, mul_comm]
  ring

noncomputable def pairLaw (A B : Measure ℝ) (n : ℕ) : Measure (ℝ × ℝ) :=
  (((OMA.S_mo_236296.walkLaw A B n).restrict (Set.Ici 0)).prod A) +
    (((OMA.S_mo_236296.walkLaw A B n).restrict (Set.Iio 0)).prod B)

lemma walkLaw_succ_eq_map_pairLaw (A B : Measure ℝ) (n : ℕ) :
    OMA.S_mo_236296.walkLaw A B (n+1) =
      Measure.map (fun t : ℝ × ℝ => t.1+t.2) (pairLaw A B n) := by
  rw [OMA.S_mo_236296.walkLaw]
  dsimp [pairLaw]
  rw [Measure.map_add _ _ (by fun_prop)]

lemma restrict_dirac_of_mem {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {a : α} {s : Set α} (_hs : MeasurableSet s) (ha : a ∈ s) :
    (Measure.dirac a).restrict s = Measure.dirac a := by
  ext t ht
  rw [Measure.restrict_apply ht]
  simp only [Measure.dirac_apply]
  by_cases ht' : a ∈ t <;> simp [Set.indicator, Set.mem_inter_iff, ht', ha]

lemma restrict_dirac_of_notMem {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {a : α} {s : Set α} (_hs : MeasurableSet s) (ha : a ∉ s) :
    (Measure.dirac a).restrict s = 0 := by
  ext t ht
  rw [Measure.restrict_apply ht]
  simp [Measure.dirac_apply, Set.indicator, Set.mem_inter_iff, ha]

lemma mix_restrict_Ici_zero (hp : ℝ) (hx : x < 0) (hy : y < 0) :
    (mix hp x y).restrict (Set.Ici 0) = 0 := by
  rw [mix, Measure.restrict_add, Measure.restrict_smul, Measure.restrict_smul,
    restrict_dirac_of_notMem measurableSet_Ici (by change ¬ x ≥ 0; linarith),
    restrict_dirac_of_notMem measurableSet_Ici (by change ¬ y ≥ 0; linarith)]
  simp

lemma mix_restrict_Iio_self (hp : ℝ) (hx : x < 0) (hy : y < 0) :
    (mix hp x y).restrict (Set.Iio 0) = mix hp x y := by
  rw [mix, Measure.restrict_add, Measure.restrict_smul, Measure.restrict_smul,
    restrict_dirac_of_mem measurableSet_Iio (by exact Set.mem_Iio.mpr hx),
    restrict_dirac_of_mem measurableSet_Iio (by exact Set.mem_Iio.mpr hy)]

lemma walkLaw_one_eq_A (A B : Measure ℝ) [SFinite A] :
    OMA.S_mo_236296.walkLaw A B 1 = A := by
  simp only [OMA.S_mo_236296.walkLaw]
  rw [restrict_dirac_of_mem measurableSet_Ici (by norm_num : (0:ℝ) ∈ Set.Ici 0)]
  rw [restrict_dirac_of_notMem measurableSet_Iio (by norm_num : (0:ℝ) ∉ Set.Iio 0)]
  rw [Measure.dirac_prod]
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  have hfun : (fun p : ℝ × ℝ => p.1 + p.2) ∘ Prod.mk 0 = fun t : ℝ => t := by
    funext t
    simp
  have hzero : Measure.prod (0 : Measure ℝ) B = 0 := by simp
  rw [hfun, hzero]
  rw [show Measure.map (fun t : ℝ => t) A = A by
    ext t ht
    rw [Measure.map_apply (by fun_prop) ht]
    simp]
  have hmapzero : Measure.map (fun p : ℝ × ℝ => p.1 + p.2) (0 : Measure (ℝ × ℝ)) = 0 := by
    ext t ht
    rw [Measure.map_apply (by fun_prop) ht]
    simp
  rw [hmapzero, add_zero]

lemma walkLaw_two_eq_map_add (A B : Measure ℝ) [SFinite A]
    (hAneg : A.restrict (Set.Ici 0) = 0)
    (hApos : A.restrict (Set.Iio 0) = A) :
    OMA.S_mo_236296.walkLaw A B 2 =
      Measure.map (fun t : ℝ × ℝ => t.1+t.2) (A.prod B) := by
  rw [walkLaw_succ_eq_map_pairLaw]
  simp [pairLaw, walkLaw_one_eq_A, hAneg, hApos]

theorem walkLaw_absMoment_one (p q x y z w : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (_hq0 : 0 ≤ q) (_hq1 : q ≤ 1)
    (_hx : x < 0) (_hy : y < 0) :
    (∫ t, |t| ∂OMA.S_mo_236296.walkLaw (mix p x y) (mix q z w) 1) =
      p*|x|+(1-p)*|y| := by
  let _ : IsProbabilityMeasure (mix p x y) := mix_isProbabilityMeasure hp0 hp1
  rw [walkLaw_one_eq_A]
  exact absMoment_mix hp0 hp1

theorem walkLaw_absMoment_two (p q x y z w : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hx : x < 0) (hy : y < 0) :
    (∫ t, |t| ∂OMA.S_mo_236296.walkLaw (mix p x y) (mix q z w) 2) =
      p*(q*|x+z|+(1-q)*|x+w|)+(1-p)*(q*|y+z|+(1-q)*|y+w|) := by
  let _ : IsProbabilityMeasure (mix p x y) := mix_isProbabilityMeasure hp0 hp1
  let _ : IsProbabilityMeasure (mix q z w) := mix_isProbabilityMeasure hq0 hq1
  rw [walkLaw_two_eq_map_add _ _ (mix_restrict_Ici_zero p hx hy)
    (mix_restrict_Iio_self p hx hy)]
  rw [integral_map (by fun_prop) (by fun_prop)]
  rw [integral_prod_mix p q x y z w hp0 hp1 hq0 hq1 (fun t => |t.1+t.2|)]
  ring

end WalkAtoms

/-! Exact moments for a two-atom walk with opposite means and equal variances. -/

namespace WalkSubadditivity

noncomputable def weight (t : ℝ) : ℝ := 4*t^2/(4*t^2+1)
def far (t : ℝ) : ℝ := -1-2*t^2

theorem weight_bounds (t : ℝ) : 0 ≤ weight t ∧ weight t ≤ 1 := by
  have h : 0 < 4*t^2+1 := by positivity
  refine ⟨div_nonneg (by positivity) h.le, (div_le_one h).mpr (by linarith)⟩

theorem means (t : ℝ) :
    weight t * (-1/2) + (1-weight t)*far t = -1 ∧
    (1/2:ℝ)*(1+t)+(1-1/2)*(1-t) = 1 := by
  have h : 4*t^2+1 ≠ 0 := by positivity
  unfold weight far
  constructor
  · field_simp
    ring
  · ring

theorem squares (t : ℝ) :
    weight t * (-1/2)^2 + (1-weight t)*(far t)^2 = 1+t^2 ∧
    (1/2:ℝ)*(1+t)^2+(1-1/2)*(1-t)^2 = 1+t^2 := by
  have h : 4*t^2+1 ≠ 0 := by positivity
  unfold weight far
  constructor
  · field_simp
    ring
  · ring

theorem first_abs (t : ℝ) : weight t * |(-1/2:ℝ)| + (1-weight t)*|far t| = 1 := by
  have hf : far t ≤ 0 := by unfold far; nlinarith [sq_nonneg t]
  rw [abs_of_nonpos (by norm_num : (-1/2:ℝ) ≤ 0), abs_of_nonpos hf]
  linarith [(means t).1]

theorem two_abs {t : ℝ} (ht : 1 ≤ t) :
    weight t * ((1/2)*|(-1/2)+(1+t)|+(1-1/2)*|(-1/2)+(1-t)|) +
      (1-weight t)*((1/2)*|far t+(1+t)|+(1-1/2)*|far t+(1-t)|) =
      (4*t^3+2*t^2)/(4*t^2+1) := by
  have ht2 : t ≤ t^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr ht) (by linarith : 0 ≤ t)]
  have hp : 0 ≤ (-1/2)+(1+t) := by linarith
  have hn : (-1/2)+(1-t) ≤ 0 := by linarith
  have hfp : far t+(1+t) ≤ 0 := by unfold far; nlinarith
  have hfn : far t+(1-t) ≤ 0 := by unfold far; nlinarith
  rw [abs_of_nonneg hp, abs_of_nonpos hn, abs_of_nonpos hfp, abs_of_nonpos hfn]
  have h : 4*t^2+1 ≠ 0 := by positivity
  unfold weight far
  field_simp
  ring

theorem lower {t : ℝ} (ht : 1 ≤ t) :
    t ≤ (4*t^3+2*t^2)/(4*t^2+1) := by
  apply (le_div_iff₀ (by positivity)).mpr
  nlinarith [mul_nonneg (sub_nonneg.mpr ht) (by linarith : 0 ≤ t)]

end WalkSubadditivity

open MeasureTheory ProbabilityTheory OMA.S_mo_236296 WalkAtoms

namespace WalkSubadditivity

/-- The moment hypotheses of the registered walk, with drift magnitude one. -/
structure Matched (A B : ProbabilityMeasure ℝ) (t : ℝ) : Prop where
  squareA : MemLp (fun x : ℝ => x) 2 (A : Measure ℝ)
  squareB : MemLp (fun x : ℝ => x) 2 (B : Measure ℝ)
  meanA : (∫ x, x ∂(A : Measure ℝ)) = -1
  meanB : (∫ x, x ∂(B : Measure ℝ)) = 1
  varA : variance (fun x : ℝ => x) (A : Measure ℝ) = t^2
  varB : variance (fun x : ℝ => x) (B : Measure ℝ) = t^2

noncomputable def negLaw (t : ℝ) : ProbabilityMeasure ℝ :=
  ⟨mix (weight t) (-1/2) (far t), mix_isProbabilityMeasure (weight_bounds t).1 (weight_bounds t).2⟩

noncomputable def posLaw (t : ℝ) : ProbabilityMeasure ℝ :=
  ⟨mix (1/2) (1+t) (1-t), mix_isProbabilityMeasure (by norm_num) (by norm_num)⟩

theorem matched_moments (t : ℝ) : Matched (negLaw t) (posLaw t) t := by
  have ha := (weight_bounds t).1
  have hb := (weight_bounds t).2
  have h0 : (0:ℝ) ≤ 1/2 := by norm_num
  have h1 : (1/2:ℝ) ≤ 1 := by norm_num
  have mA : (∫ x, x ∂(negLaw t : Measure ℝ)) = -1 :=
    (mean_mix ha hb).trans (means t).1
  have mB : (∫ x, x ∂(posLaw t : Measure ℝ)) = 1 :=
    (mean_mix h0 h1).trans (means t).2
  have sA : (∫ x, x^2 ∂(negLaw t : Measure ℝ)) = 1+t^2 :=
    (secondMoment_mix ha hb).trans (squares t).1
  have sB : (∫ x, x^2 ∂(posLaw t : Measure ℝ)) = 1+t^2 :=
    (secondMoment_mix h0 h1).trans (squares t).2
  have lpA : MemLp (fun x : ℝ => x) 2 (negLaw t : Measure ℝ) := memLp_two_mix
  have lpB : MemLp (fun x : ℝ => x) 2 (posLaw t : Measure ℝ) := memLp_two_mix
  refine ⟨lpA, lpB, mA, mB, ?_, ?_⟩
  · rw [variance_eq_sub lpA]
    simp only [Pi.pow_apply, mA, sA]
    ring
  · rw [variance_eq_sub lpB]
    simp only [Pi.pow_apply, mB, sB]
    ring

end WalkSubadditivity

open MeasureTheory ProbabilityTheory OMA.S_mo_236296 WalkAtoms

namespace WalkSubadditivity

/-- The first absolute moment after n increments from zero. -/
noncomputable def moment (A B : ProbabilityMeasure ℝ) (n : ℕ) : ℝ :=
  ∫ x, |x| ∂walkLaw A B n

theorem exact_moments {t : ℝ} (ht : 1 ≤ t) :
    moment (negLaw t) (posLaw t) 1 = 1 ∧
    moment (negLaw t) (posLaw t) 2 = (4*t^3+2*t^2)/(4*t^2+1) := by
  have hy : far t < 0 := by unfold far; nlinarith [sq_nonneg t]
  constructor
  · unfold moment
    rw [walkLaw_one_eq_A]
    exact (absMoment_mix (weight_bounds t).1 (weight_bounds t).2).trans (first_abs t)
  · exact (walkLaw_absMoment_two (weight t) (1/2) (-1/2) (far t) (1+t) (1-t)
      (weight_bounds t).1 (weight_bounds t).2 (by norm_num) (by norm_num)
      (by norm_num) hy).trans (two_abs ht)

/-- No universal multiplicative constant extends the mirrored-law subadditivity
inequality to the two asymmetric increment laws, even for i = j = 1. -/
theorem unbounded_two_step_ratio (C : ℝ) :
    ∃ (A B : ProbabilityMeasure ℝ) (t : ℝ), 1 ≤ t ∧ Matched A B t ∧
      moment A B 1 = 1 ∧ C * (moment A B 1 + moment A B 1) < moment A B 2 := by
  let t := max 1 (2*C+1)
  have ht : 1 ≤ t := le_max_left _ _
  have hC : 2*C < t := by linarith [le_max_right (1:ℝ) (2*C+1)]
  obtain ⟨hOne, hTwo⟩ := exact_moments ht
  refine ⟨negLaw t, posLaw t, t, ht, matched_moments t, hOne, ?_⟩
  rw [hOne, hTwo]
  linarith [lower ht]

/-- With drift one and variance nine the two-step moment is 126/37. -/
theorem variance_nine :
    Matched (negLaw 3) (posLaw 3) 3 ∧
    moment (negLaw 3) (posLaw 3) 1 = 1 ∧
    moment (negLaw 3) (posLaw 3) 2 = 126/37 := by
  obtain ⟨h1, h2⟩ := exact_moments (show (1:ℝ) ≤ 3 by norm_num)
  exact ⟨matched_moments 3, h1, h2.trans (by norm_num)⟩

end WalkSubadditivity
