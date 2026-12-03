import OMAStatements.S_mo_118616

/-!
The registered target concerns abelian groups. Misha's 2013 answer on
MathOverflow gives an infinite-dihedral counterexample to the general implication
in the original first question. Here the function on the rotation subgroup is a
half-line indicator. Right differences have finite support, while the left
reflection changes the value on every positive rotation.

Question by user2412, dihedral construction by Misha, registered abelian statement
by @Genbox, and Lean proofs by @follperson with OpenAI Codex (gpt-6.2-astra).
Avraham-Re'em and Kosloff later classified the countable amenable case.

Original answer by Misha in 2013, https://mathoverflow.net/a/118642 .
Classification by Nachi Avraham-Re'em and Zemer Kosloff, https://arxiv.org/abs/2605.12360 .
The original question also asks about a smallest subspace; the counterexample here
settles the first implication.
-/

namespace RegularDifferences

open DihedralGroup

private abbrev rot : ℤ → DihedralGroup 0 := @r 0
private abbrev refl : ℤ → DihedralGroup 0 := @sr 0

private def rightHalf (z : ℤ) : ℂ := if 0 ≤ z then 1 else 0
private def leftHalf (z : ℤ) : ℂ := if z ≤ 0 then 1 else 0

/-- A half-line in the infinite dihedral group, constant on each pair of elements
that differ by right multiplication by the reflection at zero. -/
def halfLine : DihedralGroup 0 → ℂ
  | r i => rightHalf i
  | sr i => leftHalf i

private def band (j : ℤ) : Set (DihedralGroup 0) :=
  rot '' Set.Icc (-max j (-j)) (max j (-j)) ∪
    refl '' Set.Icc (-max j (-j)) (max j (-j))

private theorem finite_band (j : ℤ) : (band j).Finite :=
  ((Set.finite_Icc _ _).image _).union ((Set.finite_Icc _ _).image _)

private theorem outside_band {i j : ℤ} (hi : i ∉ Set.Icc (-max j (-j)) (max j (-j))) :
    (0 ≤ i ↔ 0 ≤ i+j) ∧ (i ≤ 0 ↔ i+j ≤ 0) ∧
    (0 ≤ i ↔ j-i ≤ 0) ∧ (i ≤ 0 ↔ 0 ≤ j-i) := by
  simp only [Set.mem_Icc] at hi
  omega

theorem right_summable (g : DihedralGroup 0) :
    Summable fun x => ‖halfLine (x*g)-halfLine x‖^2 := by
  obtain ⟨j, hg⟩ : ∃ j : ℤ, g = rot j ∨ g = refl j := by
    cases g with
    | r k => exact ⟨k, Or.inl rfl⟩
    | sr k => exact ⟨k, Or.inr rfl⟩
  apply summable_of_hasFiniteSupport
  apply (finite_band j).subset
  intro x hx
  by_contra hout
  cases x with
  | r i =>
    change ℤ at i
    have hi : i ∉ Set.Icc (-max j (-j)) (max j (-j)) := fun h =>
      hout (Or.inl ⟨i,h,rfl⟩)
    obtain ⟨h1, _, h3, _⟩ := outside_band hi
    rcases hg with rfl | rfl
    · change ‖rightHalf (i+j) - rightHalf i‖ ^ 2 ≠ 0 at hx
      simp only [rightHalf, ← h1] at hx
      simp at hx
    · change ‖leftHalf (j-i) - rightHalf i‖ ^ 2 ≠ 0 at hx
      simp only [leftHalf, rightHalf, ← h3] at hx
      simp at hx
  | sr i =>
    change ℤ at i
    have hi : i ∉ Set.Icc (-max j (-j)) (max j (-j)) := fun h =>
      hout (Or.inr ⟨i,h,rfl⟩)
    obtain ⟨_, h2, _, h4⟩ := outside_band hi
    rcases hg with rfl | rfl
    · change ‖leftHalf (i+j) - leftHalf i‖ ^ 2 ≠ 0 at hx
      simp only [leftHalf, ← h2] at hx
      simp at hx
    · change ‖rightHalf (j-i) - leftHalf i‖ ^ 2 ≠ 0 at hx
      simp only [leftHalf, rightHalf, ← h4] at hx
      simp at hx

theorem left_not_summable :
    ¬ Summable fun x => ‖halfLine ((sr (0 : ZMod 0))⁻¹*x)-halfLine x‖^2 := by
  intro h
  let ray (n : ℕ) : DihedralGroup 0 := rot ((n : ℤ) + 1)
  have hinj : Function.Injective ray := by
    intro m n heq
    have ha : (m : ℤ) + 1 = (n : ℤ) + 1 := DihedralGroup.r.inj heq
    omega
  have one (n : ℕ) : ‖halfLine ((sr (0 : ZMod 0))⁻¹*ray n)-halfLine (ray n)‖^2 = 1 := by
    have hp : (0:ℤ) < (n:ℤ)+1 := by omega
    change ‖leftHalf ((0 : ℤ)+((n : ℤ)+1)) - rightHalf ((n : ℤ)+1)‖ ^ 2 = 1
    simp [leftHalf, rightHalf, hp.le, hp.not_ge]
  have h' : Summable (fun _ : ℕ => (1 : ℝ)) :=
    (h.comp_injective hinj).congr one
  exact one_ne_zero ((summable_const_iff (1 : ℝ)).mp h')

/-- The unrestricted implication in the first question fails on the infinite
dihedral group. The single function works simultaneously for every right shift. -/
theorem dihedral_counterexample :
    ∃ f : DihedralGroup 0 → ℂ,
      (∀ g, Summable fun x => ‖f (x*g)-f x‖^2) ∧
      ∃ g, ¬ Summable fun x => ‖f (g⁻¹*x)-f x‖^2 :=
  ⟨halfLine, right_summable, sr 0, left_not_summable⟩

end RegularDifferences

theorem OMA.solution : type_of% @OMA.S_mo_118616.main := by
  intro G _ f h g
  simpa only [mul_comm (g⁻¹)] using h (g⁻¹)
