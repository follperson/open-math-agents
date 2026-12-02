import OMAStatements.S_mo_346454
import Mathlib

/-!
# Polynomial structure and uniform even-degree obstruction for slicing and stacking

Original question: Marty, MathOverflow346454, https://mathoverflow.net/questions/346454 .
Ilya Bogdanov's comment identified the zero-integral issue. AndrewG179 already provided
an integer quadratic counterexample in closedPR#134896 (fixedhead
ab30f7c850a873b8fdaecddcf49942704d6546de); the earlier root disproof is credited to him.

Independent reusable strengthening by @follperson with OpenAI Codex:
every polynomial admits an actual infinite polynomial orbit; every nonzero even-degree
polynomial of mean zero remains of the same degree and mean along every valid orbit,
and no iterate is one-sided. No root disproof is declared in this companion module.
-/


-- stacking-sign/Sign.lean
open Polynomial Set
namespace StackingEven

/-- A polynomial with mean zero and a single sign on the unit interval vanishes. -/
theorem not_one_sided_of_mean_zero (p : ℝ[X]) (hp : p ≠ 0)
    (hmean : (∫ x in (0:ℝ)..1, p.eval x) = 0) :
    ¬ ((∀ x ∈ Icc (0:ℝ) 1, 0 ≤ p.eval x) ∨
       (∀ x ∈ Icc (0:ℝ) 1, p.eval x ≤ 0)) := by
  have hex : ∃ c ∈ Icc (0:ℝ) 1, p.eval c ≠ 0 := by
    by_contra! h
    apply hp
    apply p.eq_of_infinite_eval_eq 0
    exact (Icc_infinite (by norm_num : (0:ℝ)<1)).mono fun c hc => by simpa using h c hc
  obtain ⟨c,hc,hn⟩ := hex
  intro h
  rcases h with h | h
  · have hpos := intervalIntegral.integral_pos (f := fun x => p.eval x)
        (by norm_num : (0:ℝ)<1) p.continuous.continuousOn
        (fun x hx => h x (Ioc_subset_Icc_self hx))
        ⟨c,hc,lt_of_le_of_ne (h c hc) hn.symm⟩
    linarith
  · have hneg := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
        (f := fun x => p.eval x) (g := fun _ => (0:ℝ))
        (by norm_num : (0:ℝ)<1) p.continuous.continuousOn continuousOn_const
        (fun x hx => h x (Ioc_subset_Icc_self hx))
        ⟨c,hc,lt_of_le_of_ne (h c hc) hn⟩
    simp [hmean] at hneg
end StackingEven

-- stacking-even/PolyStack.lean
namespace StackingEven
open Polynomial

noncomputable def affine (rev : Bool) (a b : ℝ) : ℝ[X] :=
  C (if rev then b else a) + C (if rev then -(b-a) else b-a)*X

noncomputable def polyStack (p : ℝ[X]) : Bool → ℝ → List ℝ → ℝ[X]
  | _, _, [] => 0
  | rev, a, b::bs => C (b-a)*(p.comp (affine rev a b)) + polyStack p (!rev) b bs

def widthPower (d : ℕ) : ℝ → List ℝ → ℝ
  | _, [] => 0
  | a, b::bs => (b-a)^d+widthPower d b bs

lemma affine_degree (rev : Bool) (a b : ℝ) (hab : a<b) : (affine rev a b).natDegree=1 := by
  unfold affine
  rw [natDegree_C_add, natDegree_C_mul_X]
  cases rev <;> simp_all [sub_ne_zero.mpr hab.ne']
  linarith

lemma affine_coeff (rev : Bool) (a b : ℝ) :
    (affine rev a b).coeff 1 = if rev then -(b-a) else b-a := by
  simp [affine]

lemma affine_degree_le (rev : Bool) (a b : ℝ) : (affine rev a b).natDegree≤1 := by
  unfold affine
  rw [natDegree_C_add]
  exact (natDegree_mul_le.trans (by simp))

lemma polyStack_degree_le (p : ℝ[X]) (rev : Bool) (a : ℝ) (bs : List ℝ) :
    (polyStack p rev a bs).natDegree ≤ p.natDegree := by
  induction bs generalizing rev a with
  | nil => simp [polyStack]
  | cons b bs ih =>
    change (C (b-a)*(p.comp (affine rev a b)) + polyStack p (!rev) b bs).natDegree ≤ _
    refine (natDegree_add_le _ _).trans (max_le ?_ (ih (!rev) b))
    apply natDegree_mul_le.trans
    simp only [natDegree_C, zero_add]
    exact natDegree_comp_le.trans (by simpa using Nat.mul_le_mul_left p.natDegree (affine_degree_le rev a b))

lemma affine_comp_coeff (p : ℝ[X]) (he : Even p.natDegree)
    (rev : Bool) (a b : ℝ) (hab : a<b) :
    (C (b-a)*(p.comp (affine rev a b))).coeff p.natDegree =
      p.leadingCoeff*(b-a)^(p.natDegree+1) := by
  rw [coeff_C_mul]
  have hd := affine_degree rev a b hab
  have h := coeff_comp_degree_mul_degree (p:=p) (q:=affine rev a b) (by omega)
  rw [hd, Nat.mul_one] at h
  rw [h]
  have hl : (affine rev a b).leadingCoeff = if rev then -(b-a) else b-a := by
    rw [leadingCoeff, hd, affine_coeff]
  rw [hl]
  cases rev <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · rw [pow_succ]
    ring
  · rw [he.neg_pow, pow_succ]
    ring

lemma polyStack_coeff (p : ℝ[X]) (he : Even p.natDegree)
    (rev : Bool) (a : ℝ) (bs : List ℝ) (hs : (a::bs).Pairwise (·<·)) :
    (polyStack p rev a bs).coeff p.natDegree =
      p.leadingCoeff*widthPower (p.natDegree+1) a bs := by
  induction bs generalizing rev a with
  | nil => simp [polyStack,widthPower]
  | cons b bs ih =>
    obtain ⟨hab,hbs⟩ := List.pairwise_cons.mp hs
    rw [polyStack, coeff_add, affine_comp_coeff p he rev a b (hab b (by simp)),
      ih (!rev) b hbs, widthPower]
    ring

lemma widthPower_nonneg (d : ℕ) (a : ℝ) (bs : List ℝ) (hs : (a::bs).Pairwise (·<·)) :
    0≤widthPower d a bs := by
  induction bs generalizing a with
  | nil => simp [widthPower]
  | cons b bs ih =>
    obtain ⟨hab,hbs⟩ := List.pairwise_cons.mp hs
    exact add_nonneg (pow_nonneg (sub_nonneg.mpr (hab b (by simp)).le) d) (ih b hbs)

lemma widthPower_pos (d : ℕ) (a : ℝ) (bs : List ℝ) (hne : bs≠[])
    (hs : (a::bs).Pairwise (·<·)) : 0<widthPower d a bs := by
  cases bs with
  | nil => contradiction
  | cons b bs =>
    obtain ⟨hab,hbs⟩ := List.pairwise_cons.mp hs
    exact add_pos_of_pos_of_nonneg (pow_pos (sub_pos.mpr (hab b (by simp))) d)
      (widthPower_nonneg d b bs hbs)

/-- Every nonempty genuine cutting of a nonzero even-degree polynomial keeps its degree. -/
theorem polyStack_degree (p : ℝ[X]) (hp : p≠0) (he : Even p.natDegree)
    (rev : Bool) (a : ℝ) (bs : List ℝ) (hne : bs≠[])
    (hs : (a::bs).Pairwise (·<·)) :
    (polyStack p rev a bs).natDegree=p.natDegree ∧ polyStack p rev a bs≠0 := by
  have hc : (polyStack p rev a bs).coeff p.natDegree≠0 := by
    rw [polyStack_coeff p he rev a bs hs]
    exact mul_ne_zero (leadingCoeff_ne_zero.mpr hp) (widthPower_pos _ a bs hne hs).ne'
  exact ⟨natDegree_eq_of_le_of_coeff_ne_zero (polyStack_degree_le p rev a bs) hc,
    fun hz => by simp [hz] at hc⟩
end StackingEven

-- stacking-even/IntegralStack.lean
namespace StackingEven
open Polynomial

lemma piece_integral (p : ℝ[X]) (rev : Bool) (a b : ℝ) :
    (∫ x in (0:ℝ)..1, (C (b-a)*(p.comp (affine rev a b))).eval x) =
      ∫ x in a..b, p.eval x := by
  cases rev
  · simp only [affine, Bool.false_eq_true, ↓reduceIte, eval_mul, eval_C, eval_comp, eval_add, eval_X]
    rw [intervalIntegral.integral_const_mul]
    have h := intervalIntegral.smul_integral_comp_add_mul (fun x => p.eval x) (a:=0) (b:=1) (b-a) a
    simp only [smul_eq_mul, mul_zero, add_zero, mul_one] at h
    have he : a+(b-a)=b := by ring
    simpa only [he] using h
  · simp only [affine, ↓reduceIte, eval_mul, eval_C, eval_comp, eval_add, eval_X]
    rw [intervalIntegral.integral_const_mul]
    have h := intervalIntegral.smul_integral_comp_sub_mul (fun x => p.eval x) (a:=0) (b:=1) (b-a) b
    simp only [smul_eq_mul, mul_zero, sub_zero, mul_one] at h
    have he : b-(b-a)=a := by ring
    rw [he] at h
    simpa only [sub_eq_add_neg, neg_mul] using h

/-- Stacking a polynomial preserves its integral across the entire cut interval. -/
theorem polyStack_integral (p : ℝ[X]) (rev : Bool) (a : ℝ) (bs : List ℝ) :
    (∫ x in (0:ℝ)..1, (polyStack p rev a bs).eval x) =
      ∫ x in a..bs.getLastD a, p.eval x := by
  induction bs generalizing rev a with
  | nil => simp [polyStack]
  | cons b bs ih =>
    have he : (b::bs).getLastD a=bs.getLastD b := by cases bs <;> rfl
    rw [he]
    simp only [polyStack, eval_add]
    rw [intervalIntegral.integral_add
      ((C (b-a)*(p.comp (affine rev a b))).continuous.intervalIntegrable _ _)
      ((polyStack p (!rev) b bs).continuous.intervalIntegrable _ _), piece_integral, ih]
    exact intervalIntegral.integral_add_adjacent_intervals
      (p.continuous.intervalIntegrable _ _) (p.continuous.intervalIntegrable _ _)
end StackingEven

-- stacking-even/Representation.lean
namespace StackingEven
open Polynomial Set

/-- A polynomial representation on the unit interval suffices for every valid cut. -/
lemma stack_eq_poly_on (p : ℝ[X]) (f : ℝ → ℝ)
    (hf : ∀ x ∈ Icc (0:ℝ) 1, f x=p.eval x) (rev : Bool) (a : ℝ) (bs : List ℝ)
    (hs : (a::bs).Pairwise (·<·))
    (hb : ∀ c ∈ a::bs, c∈Icc (0:ℝ) 1) :
    ∀ x ∈ Icc (0:ℝ) 1, OMA.S_mo_346454.stack f x rev a bs=(polyStack p rev a bs).eval x := by
  induction bs generalizing rev a with
  | nil => simp [OMA.S_mo_346454.stack,polyStack]
  | cons b bs ih =>
    intro x hx
    obtain ⟨hab,hbs⟩ := List.pairwise_cons.mp hs
    have hab' : a<b := hab b (by simp)
    have ha := hb a (by simp)
    have hb' := hb b (by simp)
    have h0 := mul_nonneg (sub_nonneg.mpr hab'.le) hx.1
    have h1 := mul_le_mul_of_nonneg_left hx.2 (sub_nonneg.mpr hab'.le)
    have harg : (if rev then b-(b-a)*x else a+(b-a)*x)∈Icc (0:ℝ) 1 := by
      cases rev <;> simp only [Bool.false_eq_true, ↓reduceIte, mem_Icc]
      all_goals constructor <;> nlinarith [ha.1,ha.2,hb'.1,hb'.2]
    have haff : (affine rev a b).eval x=if rev then b-(b-a)*x else a+(b-a)*x := by
      cases rev <;> simp [affine]
      ring
    have htail := ih (!rev) b hbs (fun c hc => hb c (by simp only [List.mem_cons] at hc ⊢; tauto)) x hx
    simp only [OMA.S_mo_346454.stack,polyStack,eval_add,eval_mul,eval_C,eval_comp]
    rw [htail,hf _ harg,haff]

lemma cut_bounds (roots : List ℝ) (hs : ((0:ℝ)::(roots++[1])).Pairwise (·<·)) :
    ∀ c ∈ (0:ℝ)::(roots++[1]), c∈Icc (0:ℝ) 1 := by
  obtain ⟨h0,htail⟩ := List.pairwise_cons.mp hs
  have ha := List.pairwise_append.mp htail
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · exact ⟨le_rfl,by norm_num⟩
  have hlo := h0 c hc
  rcases List.mem_append.mp hc with hroot | h1
  · exact ⟨hlo.le,(ha.2.2 c hroot 1 (by simp)).le⟩
  · have he : c=1 := List.mem_singleton.mp h1
    rw [he]
    exact ⟨by norm_num,le_rfl⟩

/-- A nonzero even-degree polynomial remains a nonzero polynomial of the same degree
under each step in the registered model. -/
theorem step_polynomial (p : ℝ[X]) (hp : p≠0) (he : Even p.natDegree)
    (f g : ℝ → ℝ) (hf : ∀ x ∈ Icc (0:ℝ) 1, f x=p.eval x)
    (hstep : OMA.S_mo_346454.Step f g) :
    ∃ q : ℝ[X], q.natDegree=p.natDegree ∧ q≠0 ∧
      (∀ x ∈ Icc (0:ℝ) 1, g x=q.eval x) ∧
      (∫ x in (0:ℝ)..1, q.eval x)=(∫ x in (0:ℝ)..1, p.eval x) := by
  rcases hstep with hzero | ⟨roots,hs,hr,hg⟩
  · exfalso
    apply hp
    apply p.eq_of_infinite_eval_eq 0
    exact (Icc_infinite (by norm_num : (0:ℝ)<1)).mono fun x hx => by
      simpa using (hf x hx).symm.trans (hzero.1 x hx)
  · refine ⟨polyStack p false 0 (roots++[1]),?_,?_,?_,?_⟩
    · exact (polyStack_degree p hp he false 0 (roots++[1]) (by simp) hs).1
    · exact (polyStack_degree p hp he false 0 (roots++[1]) (by simp) hs).2
    · intro x hx
      rw [hg x hx]
      exact stack_eq_poly_on p f hf false 0 (roots++[1]) hs (cut_bounds roots hs) x hx
    · rw [polyStack_integral]
      simp
end StackingEven

-- stacking-existence/Existence.lean
/-! Finite polynomial roots give all the cuts required by the registered Step.
This construction uses only the elementary finite-root theorem; even degree and
mean zero are needed for preservation/obstruction, not for a single step. -/
namespace StackingEven
open Polynomial Set

lemma polynomial_root_list (p : ℝ[X]) (hp : p≠0) :
    ∃ roots : List ℝ, ((0:ℝ)::(roots++[1])).Pairwise (·<·) ∧
      ∀ x, x∈roots ↔ x∈Ioo (0:ℝ) 1 ∧ p.eval x=0 := by
  classical
  let s := p.roots.toFinset.filter (fun x => (0:ℝ)<x ∧ x<1)
  let roots := s.sort (·≤·)
  have hmem (x : ℝ) : x∈roots ↔ x∈Ioo (0:ℝ) 1 ∧ p.eval x=0 := by
    simp only [roots,Finset.mem_sort,s,Finset.mem_filter,Multiset.mem_toFinset,
      Polynomial.mem_roots hp,Polynomial.IsRoot.def,mem_Ioo]
    tauto
  refine ⟨roots,?_,hmem⟩
  apply List.pairwise_cons.mpr
  constructor
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact (hmem x |>.mp hx).1.1
    · have hx1 : x=1 := by simpa only [List.mem_singleton] using hx
      rw [hx1]
      norm_num
  · apply List.pairwise_append.mpr
    refine ⟨s.sortedLT_sort.pairwise,by simp,?_⟩
    intro x hx y hy
    have hy1 : y=1 := by simpa only [List.mem_singleton] using hy
    rw [hy1]
    exact (hmem x |>.mp hx).1.2

/-- Every function represented by a real polynomial on the interval admits a
registered stacking step, including the identically zero polynomial. -/
theorem polynomial_step_exists (p : ℝ[X]) (f : ℝ → ℝ)
    (hf : ∀ x∈Icc (0:ℝ) 1, f x=p.eval x) :
    ∃ g : ℝ → ℝ, OMA.S_mo_346454.Step f g := by
  by_cases hp : p=0
  · refine ⟨fun _ => 0,Or.inl ⟨?_,?_⟩⟩
    · intro x hx
      simpa only [hp,eval_zero] using hf x hx
    · intro x hx
      rfl
  · obtain ⟨roots,hs,hr⟩ := polynomial_root_list p hp
    refine ⟨fun x => OMA.S_mo_346454.stack f x false 0 (roots++[1]),
      Or.inr ⟨roots,hs,?_,?_⟩⟩
    · intro x
      rw [hr]
      constructor
      · rintro ⟨hx,hz⟩
        exact ⟨hx,(hf x ⟨hx.1.le,hx.2.le⟩).trans hz⟩
      · rintro ⟨hx,hz⟩
        exact ⟨hx,(hf x ⟨hx.1.le,hx.2.le⟩).symm.trans hz⟩
    · intro x hx
      rfl

end StackingEven

-- stacking-existence/Orbit.lean
namespace StackingEven
open Polynomial Set

/-- Only the restriction of the output to the unit interval matters to Step. -/
lemma step_congr_right {f g h : ℝ → ℝ} (hstep : OMA.S_mo_346454.Step f g)
    (heq : ∀ x∈Icc (0:ℝ) 1, g x=h x) : OMA.S_mo_346454.Step f h := by
  rcases hstep with hzero | ⟨roots,hs,hr,hg⟩
  · exact Or.inl ⟨hzero.1,fun x hx => (heq x hx).symm.trans (hzero.2 x hx)⟩
  · exact Or.inr ⟨roots,hs,hr,fun x hx => (heq x hx).symm.trans (hg x hx)⟩

/-- A closed class of polynomial representatives admits an entire genuine orbit.
The choice is made once as a successor function on the subtype, then iterated. -/
theorem polynomial_orbit_exists (P : ℝ[X] → Prop)
    (hnext : ∀ p, P p → ∃ q, P q ∧
      OMA.S_mo_346454.Step (fun x => p.eval x) (fun x => q.eval x))
    (p : ℝ[X]) (hp : P p) :
    ∃ orbit : ℕ → ℝ → ℝ, orbit 0=(fun x => p.eval x) ∧
      (∀ n, OMA.S_mo_346454.Step (orbit n) (orbit (n+1))) ∧
      ∀ n, ∃ q : ℝ[X], P q ∧ orbit n=(fun x => q.eval x) := by
  classical
  let next (s : {q : ℝ[X] // P q}) : {q : ℝ[X] // P q} :=
    ⟨Classical.choose (hnext s.val s.property),
      (Classical.choose_spec (hnext s.val s.property)).1⟩
  have hstep (s : {q : ℝ[X] // P q}) :
      OMA.S_mo_346454.Step (fun x => s.val.eval x) (fun x => (next s).val.eval x) :=
    (Classical.choose_spec (hnext s.val s.property)).2
  let seed : {q : ℝ[X] // P q} := ⟨p,hp⟩
  let orbit (n : ℕ) (x : ℝ) := ((next^[n] seed).val).eval x
  refine ⟨orbit,rfl,?_,?_⟩
  · intro n
    dsimp only [orbit]
    rw [Function.iterate_succ_apply']
    exact hstep _
  · intro n
    exact ⟨(next^[n] seed).val,(next^[n] seed).property,rfl⟩

end StackingEven

-- stacking-existence/AllPolynomials.lean
namespace StackingEven
open Polynomial Set

/-- Polynomial outputs can be chosen globally, not just represented on the interval. -/
lemma polynomial_successor (p : ℝ[X]) :
    ∃ q : ℝ[X], OMA.S_mo_346454.Step (fun x => p.eval x) (fun x => q.eval x) := by
  by_cases hp : p=0
  · refine ⟨0,Or.inl ⟨?_,?_⟩⟩ <;> intro x hx <;> simp [hp]
  · obtain ⟨roots,hs,hr⟩ := polynomial_root_list p hp
    refine ⟨polyStack p false 0 (roots++[1]),Or.inr ⟨roots,hs,hr,?_⟩⟩
    intro x hx
    exact (stack_eq_poly_on p (fun y => p.eval y) (fun _ _ => rfl)
      false 0 (roots++[1]) hs (cut_bounds roots hs) x hx).symm

/-- Every real polynomial has a complete orbit in the actual registered model.
No degree parity, nonzero, or mean-zero hypothesis is needed for existence. -/
theorem all_polynomial_orbits_exist (p : ℝ[X]) :
    ∃ orbit : ℕ → ℝ → ℝ, orbit 0=(fun x => p.eval x) ∧
      (∀ n, OMA.S_mo_346454.Step (orbit n) (orbit (n+1))) ∧
      ∀ n, ∃ q : ℝ[X], orbit n=(fun x => q.eval x) := by
  have hnext (q : ℝ[X]) (_ : True) :
      ∃ r : ℝ[X], True ∧ OMA.S_mo_346454.Step (fun x => q.eval x) (fun x => r.eval x) := by
    obtain ⟨r,hr⟩ := polynomial_successor q
    exact ⟨r,trivial,hr⟩
  obtain ⟨orbit,hinit,hstep,hpoly⟩ := polynomial_orbit_exists (fun _ => True) hnext p trivial
  refine ⟨orbit,hinit,hstep,?_⟩
  intro n
  obtain ⟨q,_,hq⟩ := hpoly n
  exact ⟨q,hq⟩

end StackingEven

-- stacking-even/Obstruction.lean
namespace StackingEven
open Polynomial Set

/-- Each valid orbit beginning at an even-degree nonzero polynomial remains polynomial
on the unit interval, of the same degree and with the same mean. -/
theorem orbit_polynomial (p : ℝ[X]) (hp : p≠0) (he : Even p.natDegree)
    (orbit : ℕ → ℝ → ℝ)
    (hinit : ∀ x ∈ Icc (0:ℝ) 1, orbit 0 x=p.eval x)
    (hstep : ∀ n, OMA.S_mo_346454.Step (orbit n) (orbit (n+1))) :
    ∀ n, ∃ q : ℝ[X], q.natDegree=p.natDegree ∧ q≠0 ∧
      (∀ x ∈ Icc (0:ℝ) 1, orbit n x=q.eval x) ∧
      (∫ x in (0:ℝ)..1, q.eval x)=(∫ x in (0:ℝ)..1, p.eval x) := by
  intro n
  induction n with
  | zero => exact ⟨p,rfl,hp,hinit,rfl⟩
  | succ n ih =>
    obtain ⟨q,hd,hq,hrep,hm⟩ := ih
    have heq : Even q.natDegree := hd.symm ▸ he
    obtain ⟨r,hrd,hr,hrep',hm'⟩ := step_polynomial q hq heq (orbit n) (orbit (n+1)) hrep (hstep n)
    exact ⟨r,hrd.trans hd,hr,hrep',hm'.trans hm⟩

/-- Every nonzero even-degree polynomial of mean zero defeats finite stabilization,
for every orbit satisfying the precise registered stacking step. -/
theorem even_degree_never_stabilizes (p : ℝ[X]) (hp : p≠0) (he : Even p.natDegree)
    (hmean : (∫ x in (0:ℝ)..1, p.eval x)=0)
    (orbit : ℕ → ℝ → ℝ)
    (hinit : ∀ x ∈ Icc (0:ℝ) 1, orbit 0 x=p.eval x)
    (hstep : ∀ n, OMA.S_mo_346454.Step (orbit n) (orbit (n+1))) :
    ∀ n, ¬ ((∀ x ∈ Icc (0:ℝ) 1, 0≤orbit n x) ∨
      (∀ x ∈ Icc (0:ℝ) 1, orbit n x≤0)) := by
  intro n hsign
  obtain ⟨q,hd,hq,hrep,hm⟩ := orbit_polynomial p hp he orbit hinit hstep n
  apply not_one_sided_of_mean_zero q hq (hm.trans hmean)
  rcases hsign with hpos | hneg
  · exact Or.inl (fun x hx => by rw [←hrep x hx]; exact hpos x hx)
  · exact Or.inr (fun x hx => by rw [←hrep x hx]; exact hneg x hx)
end StackingEven

-- stacking-even/ExistsOrbit.lean
namespace StackingEven
open Polynomial Set

/-- The obstruction is nonvacuous: every nonzero even-degree polynomial of mean zero
has a genuine infinite orbit in the registered model, and every iterate has both signs. -/
theorem exists_even_degree_orbit (p : ℝ[X]) (hp : p≠0) (he : Even p.natDegree)
    (hmean : (∫ x in (0:ℝ)..1, p.eval x)=0) :
    ∃ orbit : ℕ → ℝ → ℝ, orbit 0=(fun x => p.eval x) ∧
      (∀ n, OMA.S_mo_346454.Step (orbit n) (orbit (n+1))) ∧
      ∀ n, ¬ ((∀ x ∈ Icc (0:ℝ) 1, 0≤orbit n x) ∨
        (∀ x ∈ Icc (0:ℝ) 1, orbit n x≤0)) := by
  obtain ⟨orbit,h0,hstep,hpoly⟩ := all_polynomial_orbits_exist p
  exact ⟨orbit,h0,hstep,even_degree_never_stabilizes p hp he hmean orbit
    (fun x _ => congrFun h0 x) hstep⟩
end StackingEven


/-!
# A nonzero integral whose rational stacking orbit never stabilizes

For t>0, put F_t(x)=(x−1)((t+3)x−1)/t. Its unique interior root is
1/(t+3). One stacking step maps F_t to F_{t(t+3)}. Each F_t has
integral −1/6 on the unit interval and takes both signs.
Marty posed the question. AndrewG179 formalized it and submitted an
earlier disproof using a quadratic of integral zero. Ilya Bogdanov suggested
examining zero integrals. The nonzero-integral family and its Lean proof are by @follperson and
OpenAI Codex.
-/

open OMA.S_mo_346454 Set Polynomial
namespace StackingNonzero

noncomputable def profile (t x : ℝ) : ℝ := (x-1)*((t+3)*x-1)/t

theorem step (t : ℝ) (ht : 0<t) : Step (profile t) (profile (t*(t+3))) := by
  let c : ℝ := 1/(t+3)
  have hu : 0<t+3 := by linarith
  have hc0 : 0<c := by dsimp [c]; positivity
  have hc1 : c<1 := by dsimp [c]; apply (div_lt_iff₀ hu).mpr; linarith
  right
  refine ⟨[c], ?_, ?_, ?_⟩
  · simpa [List.pairwise_cons] using
      (show 0<c ∧ (0:ℝ)<1 ∧ c<1 from ⟨hc0,by norm_num,hc1⟩)
  · intro x
    simp only [List.mem_singleton]
    constructor
    · rintro rfl
      refine ⟨⟨hc0,hc1⟩,?_⟩
      dsimp [profile,c]
      field_simp
      ring
    · rintro ⟨hx,h⟩
      unfold profile at h
      rcases mul_eq_zero.mp ((div_eq_zero_iff.mp h).resolve_right ht.ne') with h | h
      · linarith [hx.2]
      · apply (eq_div_iff hu.ne').mpr
        linarith
  · intro x _
    simp only [profile,stack,List.cons_append,List.nil_append,
      Bool.false_eq_true,Bool.not_false,ite_false,ite_true]
    dsimp only [c]
    field_simp [ht.ne',hu.ne']
    ring

theorem signs (t : ℝ) (ht : 0<t) :
    0 < profile t 0 ∧ profile t (1/2) < 0 := by
  constructor
  · simpa [profile] using (one_div_pos.mpr ht)
  · apply div_neg_of_neg_of_pos _ ht
    apply mul_neg_of_neg_of_pos <;> linarith

/-- At each iteration the numerator of the root denominator grows at least fourfold. -/
def parameter (m : ℕ) : ℕ → ℕ
  | 0 => m
  | n+1 => parameter m n*(parameter m n+3)

theorem parameter_bound (m n : ℕ) (hm : 1 ≤ m) : m*4^n ≤ parameter m n := by
  induction n with
  | zero => simp [parameter]
  | succ n ih =>
    have hb : 1 ≤ parameter m n := le_trans (Nat.mul_pos hm (by positivity)) ih
    rw [parameter,pow_succ,←Nat.mul_assoc]
    exact Nat.mul_le_mul ih (by omega)

theorem orbit_step (m n : ℕ) (hm : 1 ≤ m) :
    Step (profile (parameter m n)) (profile (parameter m (n+1))) := by
  have hb := parameter_bound m n hm
  have hp : 0<parameter m n := lt_of_lt_of_le (Nat.mul_pos hm (by positivity)) hb
  simpa [parameter] using step (parameter m n : ℝ) (by exact_mod_cast hp)

theorem mean (t : ℝ) (ht : 0<t) : (∫ x in (0:ℝ)..1, profile t x) = -(1/6) := by
  let A (x : ℝ) := (((t+3)/3)*x^3 - ((t+4)/2)*x^2 + x)/t
  have hd (x : ℝ) : HasDerivAt A (profile t x) x := by
    have h := ((((hasDerivAt_pow 3 x).const_mul ((t+3)/3)).sub
      ((hasDerivAt_pow 2 x).const_mul ((t+4)/2))).add (hasDerivAt_id x)).div_const t
    convert h using 1 <;> first | rfl | (unfold profile; dsimp; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (by apply Continuous.intervalIntegrable; unfold profile; fun_prop)]
  dsimp [A]
  field_simp
  ring

/-- After the first step, the parameter grows at least doubly exponentially. -/
theorem parameter_double (n : ℕ) : 4^(2^n) ≤ parameter 1 (n+1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    change 4^(2^(n+1)) ≤ parameter 1 (n+1)*(parameter 1 (n+1)+3)
    rw [pow_succ 2 n,pow_mul,pow_two]
    exact Nat.mul_le_mul ih (by omega)

/-- The largest pointwise error occurs at the left endpoint. -/
theorem sharp_error (t : ℝ) (ht : 0<t) :
    (∀ x ∈ Icc (0:ℝ) 1, |profile t x-x*(x-1)| ≤ 1/t) ∧ profile t 0=1/t := by
  constructor
  · intro x hx
    have he : profile t x-x*(x-1)=(x-1)*(3*x-1)/t := by
      unfold profile
      field_simp
      ring
    rw [he,abs_div,abs_of_pos ht]
    apply div_le_div_of_nonneg_right _ ht.le
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (3*x-2),mul_nonneg hx.1 (sub_nonneg.mpr hx.2)]
  · simp [profile]

theorem uniform_limit_error (n : ℕ) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    |profile (parameter 1 (n+1)) x-x*(x-1)| ≤ 1/(4:ℝ)^(2^n) := by
  have hb : (4:ℝ)^(2^n) ≤ (parameter 1 (n+1) : ℝ) := by exact_mod_cast parameter_double n
  have h4 : 0<(4:ℝ)^(2^n) := by positivity
  exact ((sharp_error _ (h4.trans_le hb)).1 x hx).trans (one_div_le_one_div_of_le h4 hb)

/-- A rational initial polynomial of nonzero mean and a fully specified infinite orbit. -/
theorem nonzero_mean_orbit :
    ∃ (p : ℤ[X]) (orbit : ℕ → ℝ → ℝ),
      (∀ x, orbit 0 x=p.eval₂ (Int.castRingHom ℝ) x) ∧
      (∀ n, Step (orbit n) (orbit (n+1))) ∧
      (∀ n, (∫ x in (0:ℝ)..1, orbit n x) = -(1/6)) ∧
      ∀ n, 0<orbit n 0 ∧ orbit n (1/2)<0 := by
  refine ⟨(X-1)*(4*X-1),fun n => profile (parameter 1 n),?_,fun n => orbit_step 1 n (by decide),?_,?_⟩
  · intro x
    norm_num [profile,parameter]
  · intro n
    apply mean
    exact_mod_cast (lt_of_lt_of_le (by positivity : 0<1*4^n) (parameter_bound 1 n (by decide)))
  · intro n
    apply signs
    exact_mod_cast (lt_of_lt_of_le (by positivity : 0<1*4^n) (parameter_bound 1 n (by decide)))

end StackingNonzero

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_346454.main) := by
  rintro ⟨B,hB⟩
  obtain ⟨p,f,h0,hs,_,hsign⟩ := StackingNonzero.nonzero_mean_orbit
  have hq : ∀ x ∈ Icc (0:ℝ) 1, (1:ℤ[X]).eval₂ (Int.castRingHom ℝ) x ≠ 0 := by simp
  have hstart : ∀ x ∈ Icc (0:ℝ) 1, f 0 x =
      p.eval₂ (Int.castRingHom ℝ) x/(1:ℤ[X]).eval₂ (Int.castRingHom ℝ) x := by simp [h0]
  let n := B (max p.natDegree (1:ℤ[X]).natDegree) (max (height p) (height (1:ℤ[X])))
  rcases hB p 1 hq f hstart hs n (le_refl n) with h | h
  · exact (not_lt_of_ge (h (1/2) (by constructor <;> norm_num))) (hsign n).2
  · exact (not_lt_of_ge (h 0 (by constructor <;> norm_num))) (hsign n).1
