import OMAStatements.S_mo_346454
import Mathlib

/-!
# When slicing and stacking preserves both signs

Marty asked whether repeated stacking eventually puts a rational function on one
side of the axis. Ilya Bogdanov suggested considering zero integrals. AndrewG179
formalized the question and refuted it with (1−x)(1−3x) in PR 134896.

@follperson and OpenAI Codex prove three stronger statements. Every nonzero
even-degree polynomial of mean zero keeps both signs along every orbit. The
integer polynomial (x−1)(4x−1) also keeps both signs, with mean −1/6. More
generally, for c > 0 every orbit starting at (x−1)(x−c) reaches one sign if and
only if c > 1/3. The proofs give a time bound in the stabilizing case and a
uniform error estimate for the nonzero-mean counterexample.

Original question https://mathoverflow.net/questions/346454
Earlier disproof https://github.com/lefttosolve2/open-math-agents/pull/134896
-/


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


/-!
# Finite stabilization of the complementary positive-mean quadratic family

Marty posed the slicing-and-stacking problem, MathOverflow346454.
AndrewG179's earlier root disproof (#134896) uses a zero-mean eigenquadratic;
that result is credited to its original author. Parent work by @follperson with
OpenAI Codex supplies a nonzero negative-mean family and its normalized root map.
This companion proves the complementary positive-mean classification, with an
explicit logarithmic bound and uniqueness for every actual Step orbit on [0,1].

For f_c(x)=(x−1)(x−c), c>1/3, every actual orbit is nonnegative by time
Nat.clog 2 (ceil(c/(3c−1))) + 1. A genuine deterministic orbit exists, has constant
positive mean c/2−1/6, and is literally constant after that bound. The proof uses
z=3−1/c: freeze z after reaching2; before reaching1 it grows at least twofold,
and the following step reaches2. No OMA.disproof is declared here.
-/

namespace StackingPositive

noncomputable def advance (z : ℝ) : ℝ := if z<2 then z*(3-z) else z
noncomputable def parameter (z : ℝ) : ℕ → ℝ
  | 0 => z
  | n+1 => advance (parameter z n)

lemma advance_pos {z : ℝ} (hz : 0<z) : 0<advance z := by
  unfold advance
  split_ifs with h
  · exact mul_pos hz (by linarith)
  · exact hz

lemma advance_ge {z : ℝ} (hz : 0≤z) : z≤advance z := by
  unfold advance
  split_ifs with h
  · nlinarith [mul_nonneg hz (show 0≤2-z by linarith)]
  · exact le_rfl

lemma parameter_pos {z : ℝ} (hz : 0<z) (n : ℕ) : 0<parameter z n := by
  induction n with
  | zero => exact hz
  | succ n ih => exact advance_pos ih

lemma parameter_mono {z : ℝ} (hz : 0<z) : Monotone (parameter z) := by
  apply monotone_nat_of_le_succ
  intro n
  exact advance_ge (parameter_pos hz n).le

lemma growth_before_one {z : ℝ} (hz : 0<z) (n : ℕ) (hn : parameter z n<1) :
    (2:ℝ)^n*z≤parameter z n := by
  induction n with
  | zero => simp [parameter]
  | succ n ih =>
    have hn0 : parameter z n<1 := (parameter_mono hz (Nat.le_succ n)).trans_lt hn
    have hi := ih hn0
    have hp := parameter_pos hz n
    rw [parameter,advance,if_pos (show parameter z n<2 by linarith),pow_succ]
    nlinarith [mul_nonneg hp.le (show 0≤1-parameter z n by linarith)]

lemma reaches_one {z : ℝ} (hz : 0<z) (K : ℕ) (hK : 1≤(2:ℝ)^K*z) :
    1≤parameter z K := by
  by_contra! hh
  have h := growth_before_one hz K hh
  linarith

lemma advance_ge_two {z : ℝ} (hz : 1≤z) : 2≤advance z := by
  unfold advance
  split_ifs with h
  · nlinarith [mul_nonneg (sub_nonneg.mpr hz) (show 0≤2-z by linarith)]
  · linarith

lemma reaches_two {z : ℝ} (hz : 0<z) (K : ℕ) (hK : 1≤(2:ℝ)^K*z) :
    2≤parameter z (K+1) := advance_ge_two (reaches_one hz K hK)

lemma parameter_stable {z : ℝ} (T : ℕ) (hT : 2≤parameter z T) :
    ∀ n, T≤n → parameter z n=parameter z T := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    simp only [parameter,ih,advance,if_neg (not_lt.mpr hT)]

lemma logarithmic_bound {z : ℝ} (hz : 0<z) :
    1≤(2:ℝ)^(Nat.clog 2 ⌈1/z⌉₊)*z := by
  have hn : ⌈1/z⌉₊ ≤ 2^(Nat.clog 2 ⌈1/z⌉₊) := Nat.le_pow_clog (by norm_num) _
  have hcast : (⌈1/z⌉₊:ℝ) ≤ (2:ℝ)^(Nat.clog 2 ⌈1/z⌉₊) := by exact_mod_cast hn
  have hr : 1/z≤(⌈1/z⌉₊:ℝ) := Nat.le_ceil _
  have hm := mul_le_mul_of_nonneg_right (hr.trans hcast) hz.le
  simpa only [one_div,inv_mul_cancel₀ hz.ne'] using hm
end StackingPositive

namespace StackingPositive
open OMA.S_mo_346454 Set

noncomputable def profile (z x : ℝ) : ℝ := (x-1)*((3-z)*x-1)/z

lemma step_mixed {z : ℝ} (hz : 0<z) (hz2 : z<2) :
    Step (profile z) (profile (z*(3-z))) := by
  let c : ℝ := 1/(3-z)
  have hu : 0<3-z := by linarith
  have hc0 : 0<c := by dsimp [c]; positivity
  have hc1 : c<1 := by dsimp [c]; apply (div_lt_iff₀ hu).mpr; linarith
  right
  refine ⟨[c],?_,?_,?_⟩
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
      rcases mul_eq_zero.mp ((div_eq_zero_iff.mp h).resolve_right hz.ne') with h | h
      · linarith [hx.2]
      · apply (eq_div_iff hu.ne').mpr
        linarith
  · intro x _
    simp only [profile,stack,List.cons_append,List.nil_append,
      Bool.false_eq_true,Bool.not_false,ite_false,ite_true]
    dsimp only [c]
    field_simp [hz.ne',hu.ne']
    ring

lemma profile_nonneg {z : ℝ} (hz : 2≤z) (x : ℝ) (hx : x∈Icc (0:ℝ) 1) :
    0≤profile z x := by
  have hm := mul_nonpos_of_nonpos_of_nonneg (show 2-z≤0 by linarith) hx.1
  have hb : (3-z)*x-1≤0 := by nlinarith [hx.2]
  exact div_nonneg (mul_nonneg_of_nonpos_of_nonpos (by linarith [hx.2]) hb) (by linarith)

lemma profile_ne_zero {z : ℝ} (hz : 2≤z) (x : ℝ) (hx : x∈Ioo (0:ℝ) 1) :
    profile z x≠0 := by
  have hm := mul_nonpos_of_nonpos_of_nonneg (show 2-z≤0 by linarith) hx.1.le
  have hb : (3-z)*x-1<0 := by nlinarith [hx.2]
  exact div_ne_zero (mul_ne_zero (by linarith [hx.2]) hb.ne) (by linarith)

lemma step_stable {z : ℝ} (hz : 2≤z) : Step (profile z) (profile z) := by
  right
  refine ⟨[],by simp [List.pairwise_cons],?_,?_⟩
  · intro x
    simp only [List.not_mem_nil,false_iff]
    rintro ⟨hx,hh⟩
    exact profile_ne_zero hz x hx hh
  · intro x _
    simp [stack]

lemma orbit_step {z : ℝ} (hz : 0<z) (n : ℕ) :
    Step (profile (parameter z n)) (profile (parameter z (n+1))) := by
  change Step (profile (parameter z n)) (profile (advance (parameter z n)))
  by_cases h : parameter z n<2
  · rw [advance,if_pos h]
    exact step_mixed (parameter_pos hz n) h
  · rw [advance,if_neg h]
    exact step_stable (by linarith)

lemma mean {z : ℝ} (hz : 0<z) : (∫ x in (0:ℝ)..1, profile z x)=1/6 := by
  let A (x : ℝ) := (((3-z)/3)*x^3-((4-z)/2)*x^2+x)/z
  have hd (x : ℝ) : HasDerivAt A (profile z x) x := by
    have h := ((((hasDerivAt_pow 3 x).const_mul ((3-z)/3)).sub
      ((hasDerivAt_pow 2 x).const_mul ((4-z)/2))).add (hasDerivAt_id x)).div_const z
    convert h using 1 <;> first | rfl | (unfold profile; dsimp; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (by apply Continuous.intervalIntegrable; unfold profile; fun_prop)]
  dsimp [A]
  field_simp
  ring
end StackingPositive

namespace StackingPositive
open OMA.S_mo_346454 Set

lemma stack_mul (A : ℝ) (f : ℝ → ℝ) (x : ℝ) (rev : Bool) (a : ℝ) (bs : List ℝ) :
    stack (fun y => A*f y) x rev a bs=A*stack f x rev a bs := by
  induction bs generalizing rev a with
  | nil => simp [stack]
  | cons b bs ih =>
    simp only [stack,ih]
    ring

lemma step_mul (A : ℝ) (hA : A≠0) {f g : ℝ → ℝ} (h : Step f g) :
    Step (fun x => A*f x) (fun x => A*g x) := by
  rcases h with hzero | ⟨roots,hs,hr,hg⟩
  · exact Or.inl ⟨fun x hx => by change A*f x=0; rw [hzero.1 x hx,mul_zero],
      fun x hx => by change A*g x=0; rw [hzero.2 x hx,mul_zero]⟩
  · right
    refine ⟨roots,hs,?_,?_⟩
    · intro x
      simpa only [mul_eq_zero,hA,false_or] using hr x
    · intro x hx
      change A*g x=_
      rw [stack_mul,hg x hx]
end StackingPositive

namespace StackingPositive
open OMA.S_mo_346454 Set

noncomputable def normalizedOrbit (z : ℝ) (n : ℕ) (x : ℝ) : ℝ := profile (parameter z n) x
noncomputable def timeBound (z : ℝ) : ℕ := Nat.clog 2 ⌈1/z⌉₊+1

/-- A positive-mean normalized family stabilizes by a logarithmic stopping time. -/
theorem normalized_stabilization (z : ℝ) (hz : 0<z) :
    (∀ n, Step (normalizedOrbit z n) (normalizedOrbit z (n+1))) ∧
    (∀ n, (∫ x in (0:ℝ)..1, normalizedOrbit z n x)=1/6) ∧
    ∀ n, timeBound z≤n → normalizedOrbit z n=normalizedOrbit z (timeBound z) ∧
      ∀ x∈Icc (0:ℝ) 1, 0≤normalizedOrbit z n x := by
  refine ⟨fun n => orbit_step hz n,fun n => mean (parameter_pos hz n),?_⟩
  intro n hn
  have hT : 2≤parameter z (timeBound z) := reaches_two hz _ (logarithmic_bound hz)
  have he := parameter_stable (timeBound z) hT n hn
  constructor
  · funext x
    simp only [normalizedOrbit,he]
  · intro x hx
    change 0≤profile (parameter z n) x
    rw [he]
    exact profile_nonneg hT x hx

/-- For every c>1/3, the original quadratic has a genuine orbit which is constant
and nonnegative after at most clog₂(ceil(c/(3c−1)))+1 steps. Every iterate has the
same strictly positive mean c/2−1/6. -/
theorem positive_family_stabilizes (c : ℝ) (hc0 : 1/3<c) :
    ∃ orbit : ℕ → ℝ → ℝ,
      orbit 0=(fun x => (x-1)*(x-c)) ∧
      (∀ n, Step (orbit n) (orbit (n+1))) ∧
      (∀ n, (∫ x in (0:ℝ)..1, orbit n x)=c/2-1/6) ∧
      (∀ n, 0<orbit n 0) ∧
      ∀ n, Nat.clog 2 ⌈c/(3*c-1)⌉₊+1≤n →
        orbit n=orbit (Nat.clog 2 ⌈c/(3*c-1)⌉₊+1) ∧
        ∀ x∈Icc (0:ℝ) 1, 0≤orbit n x := by
  let z : ℝ := 3-1/c
  let A : ℝ := 3*c-1
  have hc : 0<c := by linarith
  have hA : 0<A := by dsimp [A]; linarith
  have hz : 0<z := by
    have h := (div_lt_iff₀ hc).mpr (show (1:ℝ)<3*c by linarith)
    dsimp [z]
    linarith
  have hAz : A=c*z := by
    dsimp [A,z]
    field_simp [hc.ne']
  have hden : 1/z=c/A := by
    apply (div_eq_div_iff hz.ne' hA.ne').mpr
    simpa using hAz
  have htime : timeBound z=Nat.clog 2 ⌈c/(3*c-1)⌉₊+1 := by
    unfold timeBound
    rw [hden]
  obtain ⟨hs,hm,hstable⟩ := normalized_stabilization z hz
  let orbit (n : ℕ) (x : ℝ) := A*normalizedOrbit z n x
  refine ⟨orbit,?_,?_,?_,?_,?_⟩
  · funext x
    change A*profile z x=(x-1)*(x-c)
    have hcz : 3-z=1/c := by dsimp [z]; ring
    rw [profile,hAz,hcz]
    field_simp [hz.ne',hc.ne']
  · intro n
    exact step_mul A hA.ne' (hs n)
  · intro n
    change (∫ x in (0:ℝ)..1, A*normalizedOrbit z n x)=_
    rw [intervalIntegral.integral_const_mul,hm]
    dsimp [A]
    ring
  · intro n
    change 0<A*profile (parameter z n) 0
    simpa [profile] using mul_pos hA (one_div_pos.mpr (parameter_pos hz n))
  · intro n hn
    have hstable' := hstable n (by simpa only [htime] using hn)
    constructor
    · funext x
      change A*normalizedOrbit z n x=A*normalizedOrbit z (Nat.clog 2 ⌈c/(3*c-1)⌉₊+1) x
      rw [hstable'.1,htime]
    · intro x hx
      exact mul_nonneg hA.le (hstable'.2 x hx)
end StackingPositive

namespace StackingPositive
open OMA.S_mo_346454 Set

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

lemma stack_congr_on (f g : ℝ → ℝ) (hf : ∀ x∈Icc (0:ℝ) 1, f x=g x)
    (rev : Bool) (a : ℝ) (bs : List ℝ) (hs : (a::bs).Pairwise (·<·))
    (hb : ∀ c∈a::bs, c∈Icc (0:ℝ) 1) :
    ∀ x∈Icc (0:ℝ) 1, stack f x rev a bs=stack g x rev a bs := by
  induction bs generalizing rev a with
  | nil => simp [stack]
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
    have htail := ih (!rev) b hbs (fun c hc => hb c (by simp only [List.mem_cons] at hc ⊢; tauto)) x hx
    simp only [stack]
    rw [hf _ harg,htail]

/-- For a nonzero input on the interval, the registered next step is unique there. -/
theorem step_unique_on {f₁ f₂ g₁ g₂ : ℝ → ℝ}
    (hf : ∀ x∈Icc (0:ℝ) 1, f₁ x=f₂ x)
    (hne : ∃ x∈Icc (0:ℝ) 1, f₁ x≠0)
    (h₁ : Step f₁ g₁) (h₂ : Step f₂ g₂) :
    ∀ x∈Icc (0:ℝ) 1, g₁ x=g₂ x := by
  rcases h₁ with hzero | ⟨r₁,hs₁,hr₁,hg₁⟩
  · obtain ⟨x,hx,hn⟩ := hne
    exact (hn (hzero.1 x hx)).elim
  rcases h₂ with hzero | ⟨r₂,hs₂,hr₂,hg₂⟩
  · obtain ⟨x,hx,hn⟩ := hne
    exact (hn ((hf x hx).trans (hzero.1 x hx))).elim
  have hroots : ∀ x, x∈r₁ ↔ x∈r₂ := by
    intro x
    rw [hr₁,hr₂]
    constructor
    · rintro ⟨hx,hz⟩
      exact ⟨hx,(hf x ⟨hx.1.le,hx.2.le⟩).symm.trans hz⟩
    · rintro ⟨hx,hz⟩
      exact ⟨hx,(hf x ⟨hx.1.le,hx.2.le⟩).trans hz⟩
  have hlist := hs₁.eq_of_mem_iff hs₂ (fun x => by
    simp only [List.mem_cons,List.mem_append,hroots])
  have ht : r₁++[1]=r₂++[1] := (List.cons.inj hlist).2
  intro x hx
  rw [hg₁ x hx,hg₂ x hx,←ht]
  exact stack_congr_on f₁ f₂ hf false 0 (r₁++[1]) hs₁ (cut_bounds r₁ hs₁) x hx
end StackingPositive

namespace StackingPositive
open OMA.S_mo_346454 Set

/-- Every actual orbit of the positive-mean quadratic becomes nonnegative by the
same explicit logarithmic time, irrespective of its values outside the unit interval. -/
theorem all_positive_family_stabilize (c : ℝ) (hc : 1/3<c)
    (orbit : ℕ → ℝ → ℝ)
    (hinit : ∀ x∈Icc (0:ℝ) 1, orbit 0 x=(x-1)*(x-c))
    (hstep : ∀ n, Step (orbit n) (orbit (n+1))) :
    ∀ n, Nat.clog 2 ⌈c/(3*c-1)⌉₊+1≤n → ∀ x∈Icc (0:ℝ) 1, 0≤orbit n x := by
  obtain ⟨det,h0,hs,hm,hpos,hstable⟩ := positive_family_stabilizes c hc
  have heq : ∀ n, ∀ x∈Icc (0:ℝ) 1, orbit n x=det n x := by
    intro n
    induction n with
    | zero => intro x hx; rw [hinit x hx,h0]
    | succ n ih =>
      apply step_unique_on ih _ (hstep n) (hs n)
      refine ⟨0,⟨by norm_num,by norm_num⟩,?_⟩
      rw [ih 0 ⟨by norm_num,by norm_num⟩]
      exact (hpos n).ne'
  intro n hn x hx
  rw [heq n x hx]
  exact (hstable n hn).2 x hx
end StackingPositive


open OMA.S_mo_346454 Set
namespace StackingClassification

noncomputable def raw (a t x : ℝ) : ℝ := a*((x-1)*((t+3)*x-1))

theorem step_raw (a t : ℝ) (ha : 0<a) (ht : 0≤t) :
    Step (raw a t) (raw (a/(t+3)) (t*(t+3))) := by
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
      dsimp [raw,c]
      field_simp
      ring
    · rintro ⟨hx,h⟩
      unfold raw at h
      rcases mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left ha.ne') with h | h
      · linarith [hx.2]
      · apply (eq_div_iff hu.ne').mpr
        linarith
  · intro x _
    simp only [raw,stack,List.cons_append,List.nil_append,
      Bool.false_eq_true,Bool.not_false,ite_false,ite_true]
    dsimp only [c]
    field_simp [hu.ne']
    ring


noncomputable def parameters (c : ℝ) : ℕ → ℝ × ℝ
  | 0 => (c,1/c - 3)
  | n+1 => let (a,t) := parameters c n
           (a/(t+3),t*(t+3))

theorem parameters_valid (c : ℝ) (hc : 0<c) (hsmall : c≤1/3) (n : ℕ) :
    0<(parameters c n).1 ∧ 0≤(parameters c n).2 := by
  induction n with
  | zero =>
    refine ⟨hc,sub_nonneg.mpr ?_⟩
    apply (le_div_iff₀ hc).mpr
    linarith
  | succ n ih =>
    dsimp only [parameters]
    exact ⟨div_pos ih.1 (by linarith [ih.2]),mul_nonneg ih.2 (by linarith [ih.2])⟩

/-- Every admissible orbit keeps both signs when the interior root starts at or below a third. -/
theorem small_root_signs (c : ℝ) (hc : 0<c) (hsmall : c≤1/3)
    (f : ℕ → ℝ → ℝ) (hf : ∀ x∈Icc (0:ℝ) 1, f 0 x=(x-1)*(x-c))
    (hs : ∀ n, Step (f n) (f (n+1))) (n : ℕ) : 0<f n 0 ∧ f n (1/2)<0 := by
  let g (k : ℕ) := raw (parameters c k).1 (parameters c k).2
  have valid := parameters_valid c hc hsmall
  have hsg (k : ℕ) : Step (g k) (g (k+1)) := step_raw _ _ (valid k).1 (valid k).2
  have pos0 (k : ℕ) : 0<g k 0 := by simpa [g,raw] using (valid k).1
  have agree (k : ℕ) : ∀ x∈Icc (0:ℝ) 1, f k x=g k x := by
    induction k with
    | zero =>
      intro x hx
      rw [hf x hx]
      dsimp [g,parameters,raw]
      field_simp
      ring
    | succ k ih =>
      apply StackingPositive.step_unique_on ih _ (hs k) (hsg k)
      refine ⟨0,by norm_num [mem_Icc],?_⟩
      rw [ih 0 (by norm_num [mem_Icc])]
      exact (pos0 k).ne'
  rw [agree n 0 (by norm_num [mem_Icc]),agree n (1/2) (by norm_num [mem_Icc])]
  refine ⟨pos0 n,mul_neg_of_pos_of_neg (valid n).1 (mul_neg_of_neg_of_pos (by norm_num) ?_)⟩
  linarith [(valid n).2]

/-- Exact stabilization criterion for the entire one-parameter family with an interior root. -/
theorem stabilizes_iff (c : ℝ) (hc : 0<c) (f : ℕ → ℝ → ℝ)
    (hf : ∀ x∈Icc (0:ℝ) 1, f 0 x=(x-1)*(x-c))
    (hs : ∀ n, Step (f n) (f (n+1))) :
    (∃ n, (∀ x∈Icc (0:ℝ) 1, 0≤f n x) ∨ (∀ x∈Icc (0:ℝ) 1, f n x≤0)) ↔ 1/3<c := by
  constructor
  · rintro ⟨n,h⟩
    by_contra! hsmall
    have hsign := small_root_signs c hc hsmall f hf hs n
    rcases h with h | h
    · exact hsign.2.not_ge (h (1/2) (by norm_num [mem_Icc]))
    · exact hsign.1.not_ge (h 0 (by norm_num [mem_Icc]))
  · intro h
    exact ⟨_,Or.inl (StackingPositive.all_positive_family_stabilize c h f hf hs _ le_rfl)⟩
end StackingClassification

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
