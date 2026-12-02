import OMAReductions.R_wp_mcmullen_problem_on_projectively_transforming_sets_of_points_into_convex_positio_R2

open Set MeasureTheory
open OMA.S_wp_mcmullen_problem_on_projectively_transforming_sets_of_points_into_convex_positio
namespace McMullenExtend

lemma avoid_spans {d n : ℕ} (x : Fin n → (Fin d → ℝ)) :
    ∃ z : Fin d → ℝ, ∀ s : Finset (Fin n), s.card ≤ d →
      z ∉ affineSpan ℝ (x '' (s : Set (Fin n))) := by
  classical
  let T := {s : Finset (Fin n) // s.card ≤ d}
  have proper (s : T) : affineSpan ℝ (x '' (s.val : Set (Fin n))) ≠ ⊤ := by
    intro heq
    by_cases hempty : s.val = ∅
    · simp [hempty] at heq
    have hpos : 0 < s.val.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hempty)
    have hdim := finrank_vectorSpan_image_finset_le ℝ x s.val
      (n := s.val.card - 1) (by omega)
    have hv : vectorSpan ℝ (x '' (s.val : Set (Fin n))) = ⊤ :=
      AffineSubspace.vectorSpan_eq_top_of_affineSpan_eq_top ℝ (Fin d → ℝ) (Fin d → ℝ) heq
    have hh : (s.val.image x : Set (Fin d → ℝ)) = x '' (s.val : Set (Fin n)) := by simp
    rw [hh, hv] at hdim
    simp only [finrank_top, Module.finrank_pi, Fintype.card_fin] at hdim
    omega
  have hnull : volume (⋃ s : T, (affineSpan ℝ (x '' (s.val : Set (Fin n))) : Set (Fin d → ℝ))) = 0 :=
    measure_iUnion_null fun s => Measure.addHaar_affineSubspace volume _ (proper s)
  have hne : (⋃ s : T, (affineSpan ℝ (x '' (s.val : Set (Fin n))) : Set (Fin d → ℝ))) ≠ univ := by
    intro h
    rw [h] at hnull
    exact (Measure.measure_univ_ne_zero.mpr (NeZero.ne volume)) hnull
  obtain ⟨z, hz⟩ := (Set.ne_univ_iff_exists_notMem _).mp hne
  refine ⟨z, fun s hs h => hz ?_⟩
  exact mem_iUnion.mpr ⟨⟨s,hs⟩,h⟩

lemma independent_small {d n : ℕ} (hn : d+1 ≤ n)
    {x : Fin n → (Fin d → ℝ)} (hx : GenPos x)
    {ι : Type} [Fintype ι] (f : ι → Fin n) (hf : Function.Injective f)
    (hc : Fintype.card ι ≤ d+1) : AffineIndependent ℝ (x ∘ f) := by
  classical
  let s := Finset.univ.image f
  have hs : s.card ≤ d+1 := (Finset.card_image_le).trans (by simpa using hc)
  obtain ⟨t, hst, ht⟩ := Finset.exists_superset_card_eq hs (by simpa using hn)
  let e : ι ↪ t := ⟨fun i => ⟨f i, hst (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)⟩,
    fun i j h => hf (congrArg Subtype.val h)⟩
  exact (hx t ht).comp_embedding e

/-- Extend a finite general-position family by avoiding its finitely many proper affine spans.
Statement: @Dugongue. Reduction: @kaitsbox37-pixel. -/
theorem extend {d n : ℕ} (hn : d+1 ≤ n)
    (x : Fin n → (Fin d → ℝ)) (hx : GenPos x) :
    ∃ x' : Fin (n+1) → (Fin d → ℝ), GenPos x' ∧ ∀ i : Fin n, x' i.castSucc = x i := by
  classical
  obtain ⟨z,hz⟩ := avoid_spans x
  let y : Fin (n+1) → (Fin d → ℝ) := Fin.lastCases z x
  have hy (i : Fin n) : y i.castSucc = x i := by simp [y]
  have hyl : y (Fin.last n) = z := by simp [y]
  refine ⟨y, ?_, hy⟩
  intro s hs
  by_cases hl : Fin.last n ∈ s
  · let l : s := ⟨Fin.last n, hl⟩
    let I := {i : s // i ≠ l}
    have hlt (i : I) : i.val.val.val < n := by
      have hi := i.val.val.isLt
      have hne : i.val.val ≠ Fin.last n := fun h => i.property (Subtype.ext h)
      have hnev : i.val.val.val ≠ n := fun h => hne (Fin.ext h)
      omega
    let f : I → Fin n := fun i => ⟨i.val.val.val, hlt i⟩
    have hf : Function.Injective f := by
      intro i j hij
      apply Subtype.ext; apply Subtype.ext; apply Fin.ext
      exact congrArg (fun z : Fin n => z.val) hij
    have hcard : Fintype.card I = d := by
      simp [I, Fintype.card_subtype_compl, hs]
    have he (i : I) : y i.val.val = x (f i) := by
      have hh : i.val.val = (f i).castSucc := Fin.ext rfl
      rw [hh, hy]
    have hind : AffineIndependent ℝ (fun i : I => y i.val.val) := by
      have hi := independent_small hn hx f hf (by omega)
      simpa only [Function.comp_def, ← he] using hi
    apply hind.affineIndependent_of_notMem_span (i := l)
    change y (Fin.last n) ∉ _
    rw [hyl]
    let t : Finset (Fin n) := Finset.univ.image f
    have ht : t.card ≤ d := Finset.card_image_le.trans (by simp [hcard])
    intro hzmem
    apply hz t ht
    apply (AffineSubspace.le_def' _ _).1 (affineSpan_mono ℝ ?_) z hzmem
    rintro _ ⟨i, hi, rfl⟩
    refine ⟨f ⟨i, hi⟩, ?_, (he ⟨i,hi⟩).symm⟩
    exact Finset.mem_image.mpr ⟨⟨i,hi⟩, Finset.mem_univ _,rfl⟩
  · have hlt (i : s) : i.val.val < n := by
      have hne : i.val ≠ Fin.last n := fun h => hl (h ▸ i.property)
      have hi := i.val.isLt
      have hnev : i.val.val ≠ n := fun h => hne (Fin.ext h)
      omega
    let f : s → Fin n := fun i => ⟨i.val.val,hlt i⟩
    have hf : Function.Injective f := by
      intro i j hij
      apply Subtype.ext; apply Fin.ext
      exact congrArg (fun z : Fin n => z.val) hij
    have hi := independent_small hn hx f hf (by simpa using hs.le)
    convert hi using 1
    funext i
    have hh : i.val = (f i).castSucc := Fin.ext rfl
    exact hh ▸ hy (f i)

end McMullenExtend


-- Statement credit: @Dugongue. Reduction credit: @kaitsbox37-pixel.
-- Extension proof: OpenAI Codex and @follperson, using mathlib's affine span
-- dimension bounds and the measure-zero theorem for proper affine subspaces.
theorem OMA.solution : OMA.R_wp_mcmullen_problem_on_projectively_transforming_sets_of_points_into_convex_positio_R2.H3 := by
  intro d n hn x hx
  exact McMullenExtend.extend hn x hx
