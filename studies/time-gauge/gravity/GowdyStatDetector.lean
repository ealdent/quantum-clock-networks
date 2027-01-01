import GowdyStatExponential

/-! # Robust comparison of scaled squared radii

Allow arbitrary bit flips when the true statistic lies within a fixed
rational band around one. The exact hit frequency can then be bracketed
between empirical frequencies at the edges. No stochastic model for
detector errors is required.
-/
noncomputable section
namespace ADM.Gowdy.UV.Stat
open Real MeasureTheory ProbabilityTheory Set Filter ADM.Quantum.HJ
open scoped Topology NNReal
set_option maxHeartbeats 1150000

open ADM.Cone.Volume.Read

variable {s t a b : ℝ} {N : ℕ}

def power (n : ℕ) (z : Paired) := freq n * (radii z n)^2

def above (n : ℕ) (a : ℝ) := radii ⁻¹' panel n a

def empirical (n : ℕ) (a : ℝ) (ω : Data N) :=
  Trials.average (observeEvent (above n a)) ω

theorem above_measurable (n : ℕ) (a : ℝ) : MeasurableSet (above n a) :=
  measurable_radii (panel_measurable _ _)

theorem above_probability (hs : 0 < s) (ht : 0 < t) (n : ℕ) (ha : 0 ≤ a) :
    (bothY s t).real (above n a) = exp (-a/(scaled (freq n) s t).position) := by
  have h := scaled_tail hs ht n ha
  rw [scaledRadiusLaw,measureReal_def,Measure.map_apply measurable_radii
    (panel_measurable n a)] at h
  exact h

theorem empirical_measurable (n : ℕ) (a : ℝ) (N : ℕ) :
    Measurable (empirical n a (N := N)) :=
  Trials.average_measurable (fun i => (measurable_pi_apply i) (above_measurable _ _))

theorem empirical_mono (n : ℕ) {ω ω' : Data N}
    (h : ∀ i, a < power n (ω i) → b < power n (ω' i)) :
    empirical n a ω ≤ empirical n b ω' := by
  unfold empirical Trials.average
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => ?_) (Nat.cast_nonneg _)
  have hi : ω ∈ observeEvent (above n a) i → ω' ∈ observeEvent (above n b) i := h i
  by_cases he : ω ∈ observeEvent (above n a) i
  · simp [Trials.hit,he,hi he]
  · simp only [Trials.hit,Set.indicator_of_notMem he]
    exact Set.indicator_nonneg (fun _ _ => zero_le_one) _

/-- Uniform threshold sensitivity over all positive variance parameters. -/
theorem tail_gap {v : ℝ} (hv : 0 < v) (ha : 1/2 ≤ a) (hab : a ≤ b) :
    exp (-a/v) - exp (-b/v) ≤ 2*(b-a) := by
  have hp : exp (-a/v)*exp ((a-b)/v) = exp (-b/v) := by
    rw [← exp_add]
    congr 1
    ring
  have he : 1-exp ((a-b)/v) ≤ (b-a)/v := by
    linarith [add_one_le_exp ((a-b)/v),show (b-a)/v = -((a-b)/v) by ring]
  have hs : 1/v ≤ 2*exp (a/v) := by
    have hu : 1/v ≤ 2*a/v := div_le_div_of_nonneg_right (by linarith) hv.le
    rw [mul_div_assoc] at hu
    linarith [add_one_le_exp (a/v)]
  rw [← hp,← mul_one_sub]
  refine (mul_le_mul_of_nonneg_left he (exp_pos _).le).trans ?_
  rw [neg_div, exp_neg, inv_mul_le_iff₀ (exp_pos _)]
  calc
    _ = (b-a)*(1/v) := by ring
    _ ≤ (b-a)*(2*exp (a/v)) := mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hab)
    _ = _ := by ring

/-- The band is independent of the number of draws and the confidence budget. -/
def Test.band (T : Test) : ℚ := min (1/2) (T.tol/4)

theorem Test.band_pos (T : Test) : (0:ℝ) < T.band := by
  have hp := T.pos
  exact_mod_cast (show 0 < T.band by unfold band; positivity)

theorem Test.band_le (T : Test) : (T.band:ℝ) ≤ 1/2 ∧ 2*(T.band:ℝ) ≤ (T.tol:ℝ)/2 := by
  constructor
  · have h : (T.band:ℝ) ≤ ((1/2:ℚ):ℝ) := by
      exact_mod_cast (show T.band ≤ 1/2 from min_le_left _ _)
    push_cast at h
    exact h
  · have h : (T.band:ℝ) ≤ T.tol/4 := by
      exact_mod_cast (show T.band ≤ T.tol/4 from min_le_right _ _)
    linarith

/-- Outside the band the comparator must agree with the true bit.
Inside, errors can depend on the entire data set. -/
def Test.Admits (T : Test) (ω ω' : Data N) : Prop :=
  ∀ i (n : T.modes),
    (1+(T.band:ℝ) < power n.val (ω i) → 1 < power n.val (ω' i)) ∧
    (1 < power n.val (ω' i) → 1-(T.band:ℝ) < power n.val (ω i))

theorem Test.admits_of_error (T : Test) {ω ω' : Data N}
    (h : ∀ i (n : T.modes), |power n.val (ω i) - power n.val (ω' i)| ≤ T.band) :
    T.Admits ω ω' := by
  intro i n
  obtain ⟨ha,hb⟩ := abs_le.mp (h i n)
  constructor <;> intro <;> linarith

theorem Test.Admits.bracket {T : Test} {ω ω' : Data N} (h : T.Admits ω ω') (n : T.modes) :
    empirical n.val (1+(T.band:ℝ)) ω ≤ ((T.observe ω' n).val:ℝ)/N ∧
    ((T.observe ω' n).val:ℝ)/N ≤ empirical n.val (1-(T.band:ℝ)) ω := by
  rw [← T.count_eq]
  exact ⟨empirical_mono n.val (b := 1) (ω' := ω') fun i => (h i n).1,
    empirical_mono n.val (a := 1) (ω := ω') fun i => (h i n).2⟩

#print axioms above_probability
#print axioms empirical_measurable
#print axioms empirical_mono
#print axioms tail_gap
#print axioms Test.band_pos
#print axioms Test.band_le
#print axioms Test.admits_of_error
#print axioms Test.Admits.bracket
end ADM.Gowdy.UV.Stat
