import OMAStatements.S_oeis_a143589
import OMAStatements.S_oeis_a143590
import OMAStatements.S_oeis_a111090

/-!
# The three registered alternating Kolakoski growth conjectures

Benoit Cloitre proposed the growth conjecture at A111090. Clark Kimberling identified
the fan and length relation at A143589 and A143590. The registered Lean statements
are by @max-otc and Sudharsan Rajendiran. The Lean comparison and limit transfer
were verified by @follperson with OpenAI Codex (gpt-6.2-astra).
-/

namespace KolakoskiBridge

open OMA.S_oeis_a143589 OMA.S_oeis_a143590

theorem expand_range_eq_expand_rec (c : ℕ) (hc : c ≤ 3) (l : List ℕ) :
    OMA.S_oeis_a143589.expand c l = OMA.S_oeis_a143590.expand c l := by
  induction l generalizing c with
  | nil => simp [OMA.S_oeis_a143589.expand, OMA.S_oeis_a143590.expand]
  | cons e l ih =>
      simp only [OMA.S_oeis_a143589.expand, OMA.S_oeis_a143590.expand,
        List.length_cons]
      rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
      simp only [List.getD_cons_zero, List.getD_cons_succ]
      have hparity (j : ℕ) :
          (if (j + 1) % 2 = 0 then c else 3 - c) =
            (if j % 2 = 0 then 3 - c else c) := by
        by_cases h : j % 2 = 0
        · have h' : (j + 1) % 2 = 1 := by omega
          simp [h, h']
        · have h' : (j + 1) % 2 = 0 := by omega
          simp [h, h']
      have htail :
          (fun j : ℕ => List.replicate (l.getD j 0)
            (if (j + 1) % 2 = 0 then c else 3 - c)) =
          (fun j : ℕ => List.replicate (l.getD j 0)
            (if j % 2 = 0 then 3 - c else c)) := by
        funext j
        rw [hparity]
      rw [htail]
      have hc' : 3 - c ≤ 3 := by omega
      have hflip : 3 - (3 - c) = c := Nat.sub_sub_self hc
      simp only [if_true]
      calc
        List.replicate e c ++
            List.flatMap (fun j => List.replicate (l.getD j 0)
              (if j % 2 = 0 then 3 - c else c)) (List.range l.length) =
          List.replicate e c ++ OMA.S_oeis_a143589.expand (3 - c) l := by
            congr 1
            simp [OMA.S_oeis_a143589.expand, hflip]
        _ = List.replicate e c ++ OMA.S_oeis_a143590.expand (3 - c) l := by
          rw [ih (3 - c) hc']

private theorem start_eq (n : ℕ) :
    OMA.S_oeis_a143589.s (n + 2) =
      (if n % 2 = 0 then 2 else 1) := by
  by_cases h : n % 2 = 0
  · have h' : (n + 2) % 2 = 0 := by omega
    simp [OMA.S_oeis_a143589.s, h, h']
  · have h' : (n + 2) % 2 = 1 := by omega
    simp [OMA.S_oeis_a143589.s, h, h']

/-- The A143589 and A143590 fan rows agree at exactly the same 1-based row index.
Row zero is the shared empty placeholder. -/
theorem row_eq : ∀ n : ℕ,
    OMA.S_oeis_a143589.row n = OMA.S_oeis_a143590.row n
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
      simp only [OMA.S_oeis_a143589.row, OMA.S_oeis_a143590.row]
      have hc : OMA.S_oeis_a143589.s (n + 2) ≤ 3 := by
        rw [start_eq]
        split <;> omega
      rw [expand_range_eq_expand_rec _ hc _]
      rw [row_eq (n + 1), start_eq]

/-- The registered A143589 and A143590 length functions are termwise equal,
including their zero-index placeholders. -/
theorem length_eq (n : ℕ) :
    OMA.S_oeis_a143589.L n = OMA.S_oeis_a143590.a n := by
  simpa [OMA.S_oeis_a143589.L, OMA.S_oeis_a143590.a] using
    congrArg List.length (row_eq n)

/-- Both registered limits use the same n=0 placeholder and the same power of 2/3. -/
theorem normalized_eq (n : ℕ) :
    (OMA.S_oeis_a143589.L n : ℝ) * (2 / 3 : ℝ) ^ n =
      (OMA.S_oeis_a143590.a n : ℝ) * (2 / 3 : ℝ) ^ n := by
  rw [length_eq]

private theorem runs_eq_expand (c : ℕ) (xs : List ℕ) :
    OMA.S_oeis_a111090.runs c xs = OMA.S_oeis_a143590.expand c xs := by
  induction xs generalizing c with
  | nil => rfl
  | cons x xs ih =>
    simp only [OMA.S_oeis_a111090.runs, OMA.S_oeis_a143590.expand, ih]

private def first (n : ℕ) : ℕ := if n % 2 = 0 then 1 else 2

private theorem first_succ (n : ℕ) :
    first (n + 1) = if first n = 2 then 1 else 2 := by
  unfold first
  split_ifs <;> omega

private theorem expand_head (c x : ℕ) (hx : 0 < x) (t : List ℕ) :
    ∃ u, OMA.S_oeis_a143590.expand c (x :: t) = c :: u := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hx)
  simp [OMA.S_oeis_a143590.expand, List.replicate_succ]

/-- The initial digit determines the next generation's parity rule. -/
theorem generation_and_row (n : ℕ) :
    OMA.S_oeis_a111090.seq n = OMA.S_oeis_a143590.row (n + 1) ∧
    ∃ u, OMA.S_oeis_a111090.seq n = first n :: u := by
  induction n with
  | zero => exact ⟨rfl, [], rfl⟩
  | succ n ih =>
    obtain ⟨hrow, u, hfirst⟩ := ih
    have hpos : 0 < first n := by unfold first; split <;> decide
    have hstep : OMA.S_oeis_a111090.seq (n + 1) =
        OMA.S_oeis_a143590.expand (first (n + 1)) (first n :: u) := by
      simp [OMA.S_oeis_a111090.seq, OMA.S_oeis_a111090.next, hfirst,
        first_succ, runs_eq_expand]
    constructor
    · have hpar : first (n + 1) = (if n % 2 = 0 then 2 else 1) := by
        rw [first_succ]
        unfold first
        split <;> decide
      rw [hstep, ← hfirst, hrow, hpar]
      rfl
    · rw [hstep]
      exact expand_head _ _ hpos _

/-- All positive row indices agree across the registrations. A111090 fills its
zero index with the seed while the other two registrations use the empty list. -/
theorem word_eq {n : ℕ} (hn : 0 < n) :
    OMA.S_oeis_a111090.a n = OMA.S_oeis_a143590.row n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  simpa [OMA.S_oeis_a111090.a] using (generation_and_row k).1

theorem fan_limits_iff :
    (type_of% @OMA.S_oeis_a143589.main) ↔ (type_of% @OMA.S_oeis_a143590.main) := by
  simp only [length_eq]

open Filter Asymptotics

/-- At each positive coefficient the two asymptotic conventions are equivalent. -/
theorem equivalent_iff_length_limit (c : ℝ) (hc : 0 < c) :
    IsEquivalent atTop (fun n : ℕ => ((OMA.S_oeis_a111090.a n).length : ℝ))
      (fun n : ℕ => c * (3 / 2 : ℝ) ^ n) ↔
    Tendsto (fun n : ℕ => (OMA.S_oeis_a143590.a n : ℝ) * (2 / 3 : ℝ) ^ n)
      atTop (nhds c) := by
  rw [isEquivalent_iff_tendsto_one (Eventually.of_forall (fun n => by positivity))]
  have heq : (fun n : ℕ => (OMA.S_oeis_a143590.a n : ℝ) * (2 / 3 : ℝ) ^ n) =ᶠ[atTop]
      (fun n : ℕ => ((OMA.S_oeis_a111090.a n).length : ℝ) /
        (c * (3 / 2 : ℝ) ^ n) * c) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [word_eq hn, OMA.S_oeis_a143590.a]
    have hinv : (2 / 3 : ℝ) = (3 / 2 : ℝ)⁻¹ := by norm_num
    rw [hinv, inv_pow]
    field_simp
  rw [tendsto_congr' heq]
  change Tendsto (fun n : ℕ => ((OMA.S_oeis_a111090.a n).length : ℝ) / (c * (3 / 2 : ℝ) ^ n)) atTop (nhds 1) ↔ _
  constructor
  · intro h
    simpa using h.mul_const c
  · intro h
    simpa [hc.ne'] using h.div_const c

/-- The stronger A111090 statement yields both registered fan limits. The exact
extra condition on the fan limit is positivity of its limiting value. -/
theorem positive_limit_iff :
    (type_of% @OMA.S_oeis_a111090.main) ↔
      ∃ c : ℝ, 0 < c ∧ Tendsto
        (fun n : ℕ => (OMA.S_oeis_a143590.a n : ℝ) * (2 / 3 : ℝ) ^ n)
        atTop (nhds c) := by
  exact exists_congr fun c => and_congr_right fun hc => equivalent_iff_length_limit c hc

theorem fan_limits_of_length_asymptotic (h : type_of% @OMA.S_oeis_a111090.main) :
    (type_of% @OMA.S_oeis_a143589.main) ∧ (type_of% @OMA.S_oeis_a143590.main) := by
  obtain ⟨c, _, ht⟩ := positive_limit_iff.mp h
  exact ⟨fan_limits_iff.mpr ⟨c, ht⟩, c, ht⟩

end KolakoskiBridge
