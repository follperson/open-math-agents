import OMAStatements.S_mo_424659

/-!
Silvinha posed the question on MathOverflow. @futurum-dev formalized it.
Earlier proofs by @mjkang-estrella and @caa1982 used the fixed point of
the affine recurrence. @follperson and OpenAI Codex give exact errors at
every iterate, in addition to the bounds and limits.
-/
open Filter Topology Finset
namespace MoserExponents

/-- The exact errors from both limiting exponents, at every finite iterate. -/
theorem errors {a F D : ℝ} (ha : 1<a) (hF : 0≤F) (hD : 0<D) (k : ℕ) :
    let R := F+a^k*D
    a/((a-1)*D) - (∑ i ∈ range k, a^(i+1))/R = a*(D+F)/((a-1)*D*R) ∧
    (D+F)/D - a^k*(D+F)/R = (D+F)*F/(D*R) := by
  have hr : 0<F+a^k*D := by positivity
  have hg : (∑ i ∈ range k, a^(i+1))=a*(a^k-1)/(a-1) := by
    simp_rw [pow_succ']
    rw [← mul_sum, geom_sum_eq ha.ne']
    ring
  dsimp only
  rw [hg]
  constructor <;> field_simp [ne_of_gt (sub_pos.mpr ha), ne_of_gt hD, hr.ne'] <;> ring

/-- For every k the exponents stay below their limits. Both errors decay
at least geometrically with the common factor 1 / a^k. -/
theorem error_bounds {a F D : ℝ} (ha : 1<a) (hF : 0≤F) (hD : 0<D) (k : ℕ) :
    let R := F+a^k*D
    let x := a/((a-1)*D) - (∑ i ∈ range k, a^(i+1))/R
    let y := (D+F)/D - a^k*(D+F)/R
    0≤x ∧ x≤(a*(D+F)/((a-1)*D^2))/a^k ∧
    0≤y ∧ y≤((D+F)*F/D^2)/a^k := by
  dsimp only
  obtain ⟨hx,hy⟩ := errors ha hF hD k
  rw [hx,hy,div_div,div_div]
  have ha' : 0<a-1 := sub_pos.mpr ha
  have hak : 0<a^k := pow_pos (by linarith) k
  refine ⟨by positivity,div_le_div_of_nonneg_left (by positivity) (by positivity) ?_,
    by positivity,div_le_div_of_nonneg_left (by positivity) (by positivity) ?_⟩
  · nlinarith [mul_nonneg (mul_nonneg ha'.le hD.le) hF]
  · nlinarith [mul_nonneg hD.le hF]

theorem OMA_bounds : type_of% @OMA.S_mo_424659.main := by
  intro N hN
  dsimp only
  let S : ℝ := 2*N/((N:ℝ)-2)
  let a := S/2
  change ∀ γ p q : ℝ, 1<γ → γ+2<S → γ+2<p → p<a*(γ+2) → γ+2<q → q < min p S → _
  intro γ p q hγ _ _ _ hq' hq r hr0 hrec
  let F := a*(q-2)/(a-1)
  let D := S-F
  change 0<D ∧ (∀ k : ℕ, (∑ i ∈ range k, a^(i+1)) = a*(a^k-1)/(a-1)) ∧
    Tendsto (fun k : ℕ => (∑ i ∈ range k, a^(i+1))/r k) atTop (𝓝 (a/((a-1)*D))) ∧
    Tendsto (fun k : ℕ => a^k*r 0/r k) atTop (𝓝 (S/D))
  change r 0 = S at hr0
  change ∀ k, r (k+1) = a*(r k+2-q) at hrec
  have hN' : (2:ℝ)<N := by exact_mod_cast hN
  have hS : 2<S := (lt_div_iff₀ (sub_pos.mpr hN')).2 (by linarith)
  have ha : 1<a := by dsimp [a]; linarith
  have ha0 : 0<a := by linarith
  have ha1 : 0<a-1 := sub_pos.mpr ha
  have hF : 0<F := div_pos (mul_pos ha0 (by linarith)) ha1
  have hqS := lt_of_lt_of_le hq (min_le_right p S)
  have hD : 0<D := by
    change 0<S-a*(q-2)/(a-1)
    apply sub_pos.mpr
    apply (div_lt_iff₀ ha1).2
    have eq : S=2*a := by dsimp [a]; ring
    nlinarith [mul_pos ha0 (sub_pos.mpr hqS)]
  have fixed : F=a*(F+2-q) := by
    dsimp [F]
    field_simp [ha1.ne']
    ring
  have closed (k : ℕ) : r k=F+a^k*D := by
    induction k with
    | zero => rw [hr0,pow_zero,one_mul]; dsimp [D]; ring
    | succ k ih =>
      rw [hrec,ih,pow_succ]
      linear_combination -fixed
  have geom (k : ℕ) : (∑ i ∈ range k, a^(i+1))=a*(a^k-1)/(a-1) := by
    simp_rw [pow_succ']
    rw [← mul_sum,geom_sum_eq ha.ne']
    ring
  have hg : Tendsto (fun k : ℕ => a^k) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt ha
  have limR : Tendsto r atTop atTop := by
    simp_rw [funext closed]
    exact tendsto_atTop_add_const_left _ F (hg.atTop_mul_const hD)
  have invR : Tendsto (fun k => (r k)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp limR
  have hs : D+F=S := by dsimp [D]; ring
  refine ⟨hD,geom,?_,?_⟩
  · have conv := (tendsto_const_nhds (x := a/((a-1)*D))).sub
        (invR.const_mul (a*S/((a-1)*D)))
    simp only [mul_zero,sub_zero] at conv
    apply conv.congr
    intro k
    have h := (errors ha hF.le hD k).1
    rw [←closed k,hs] at h
    simpa only [←div_eq_mul_inv,div_div] using (sub_eq_iff_eq_add.mp h |> fun hh => by linarith [hh] :
      a/((a-1)*D) - a*S/((a-1)*D*r k) = (∑ i ∈ range k, a^(i+1))/r k)
  · have conv := (tendsto_const_nhds (x := S/D)).sub (invR.const_mul (S*F/D))
    simp only [mul_zero,sub_zero] at conv
    apply conv.congr
    intro k
    have h := (errors ha hF.le hD k).2
    rw [←closed k,hs] at h
    rw [hr0]
    simpa only [←div_eq_mul_inv,div_div] using (show S/D-S*F/(D*r k)=a^k*S/r k by linarith)
end MoserExponents

theorem OMA.solution : type_of% @OMA.S_mo_424659.main := MoserExponents.OMA_bounds
