import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H2_R1_H3_R1_H2_R1_H2_R1

/-! Uniformly bounded indices for avoiding bounded finite exceptional sets.
This is an elementary finite-branching compactness argument; no arithmetic
properties of the underlying points or witness family are required. -/
namespace FiniteHittingCompactness

/-- If an indexed family of finite sets avoids every admissible set of at most
`k` points, a bounded initial segment of the family already has that property. -/
theorem bounded_indices {α : Type*} (k : ℕ) (allowed : α → Prop)
    (G : ℕ → Finset α → Prop)
    (h : ∀ D : Finset α, D.card ≤ k → (∀ p ∈ D, allowed p) →
      ∃ j C, G j C ∧ Disjoint C D) :
    ∃ B : ℕ, ∀ D : Finset α, D.card ≤ k → (∀ p ∈ D, allowed p) →
      ∃ j ≤ B, ∃ C, G j C ∧ Disjoint C D := by
  classical
  induction k generalizing G with
  | zero =>
    obtain ⟨j, C, hG, _⟩ := h ∅ (by simp) (by simp)
    refine ⟨j, fun D hD _ => ?_⟩
    have : D = ∅ := Finset.card_eq_zero.mp (by omega)
    subst D
    exact ⟨j, le_rfl, C, hG, by simp⟩
  | succ k ih =>
    obtain ⟨j₀, C₀, hG₀, _⟩ := h ∅ (by simp) (by simp)
    have local_bound (p : α) (hp : allowed p) :
        ∃ B : ℕ, ∀ D : Finset α, D.card ≤ k → (∀ q ∈ D, allowed q) →
          ∃ j ≤ B, ∃ C, (G j C ∧ p ∉ C) ∧ Disjoint C D := by
      apply ih (G := fun j C => G j C ∧ p ∉ C)
      intro D hD hallowed
      obtain ⟨j, C, hG, hd⟩ := h (insert p D)
        ((Finset.card_insert_le ..).trans (by omega))
        (fun q hq => by
          rcases Finset.mem_insert.mp hq with rfl | hq
          · exact hp
          · exact hallowed q hq)
      refine ⟨j, C, ⟨hG, ?_⟩, hd.mono_right (Finset.subset_insert ..)⟩
      intro hpc
      exact Finset.disjoint_left.mp hd hpc (Finset.mem_insert_self ..)
    let b (p : α) : ℕ := if hp : allowed p then (local_bound p hp).choose else 0
    have hb (p : α) (hp : allowed p) :
        ∀ D : Finset α, D.card ≤ k → (∀ q ∈ D, allowed q) →
          ∃ j ≤ b p, ∃ C, (G j C ∧ p ∉ C) ∧ Disjoint C D := by
      simpa only [b, dif_pos hp] using (local_bound p hp).choose_spec
    refine ⟨max j₀ (C₀.sup b), fun D hD hallowed => ?_⟩
    by_cases hd : Disjoint C₀ D
    · exact ⟨j₀, le_max_left .., C₀, hG₀, hd⟩
    · obtain ⟨p, hpC, hpD⟩ := Finset.not_disjoint_iff.mp hd
      obtain ⟨j, hj, C, ⟨hG, hpnot⟩, hCD⟩ := hb p (hallowed p hpD) (D.erase p)
        (by rw [Finset.card_erase_of_mem hpD]; omega)
        (fun q hq => hallowed q (Finset.mem_of_mem_erase hq))
      refine ⟨j, hj.trans ((Finset.le_sup hpC).trans (le_max_right ..)), C, hG, ?_⟩
      apply Finset.disjoint_left.mpr
      intro q hqC hqD
      by_cases hqp : q = p
      · exact hpnot (hqp ▸ hqC)
      · exact Finset.disjoint_left.mp hCD hqC (Finset.mem_erase.mpr ⟨hqp, hqD⟩)

end FiniteHittingCompactness

/-! Credit: @Cameron-Lyons for the registered reduction and exact bounded
hitting-set formulation. Independent generic finite-branching proof developed
by @follperson with OpenAI Codex. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro k allowed G h
  exact FiniteHittingCompactness.bounded_indices k allowed G h
