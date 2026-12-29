import Profiles
import RelationalTransition

/-!
# Sharp readings and a coherent test on the relative-profile sector

Given T₁ = t, the condition T₂ ≤ c is d ≤ c − t. These projections
are commuting multiplication operators. A further coherent measurement
on the profile Hilbert space can test a relative phase.
-/

noncomputable section
namespace RelativeProfiles
open MeasureTheory Filter Set Relational
open scoped InnerProductSpace Topology ComplexConjugate

def cutoff (r : ℝ) (y : H) : H :=
  ((Lp.memLp y).indicator (measurableSet_Iic (a := r))).toLp _

theorem cutoff_ae (r : ℝ) (y : H) :
    ⇑(cutoff r y) =ᵐ[ν] (Iic r).indicator (⇑y) := (MemLp.coeFn_toLp _)

def cut (r : ℝ) : H →ₗ[ℂ] H where
  toFun := cutoff r
  map_add' f g := by
    apply Lp.ext
    filter_upwards [cutoff_ae r (f+g), cutoff_ae r f, cutoff_ae r g,
      Lp.coeFn_add f g, Lp.coeFn_add (cutoff r f) (cutoff r g)] with x a b c h k
    rw [a, k, Pi.add_apply, b, c]
    by_cases p : x ∈ Iic r
    · rw [indicator_of_mem p, indicator_of_mem p, indicator_of_mem p, h]; rfl
    · simp [p]
  map_smul' z f := by
    apply Lp.ext
    filter_upwards [cutoff_ae r (z • f), cutoff_ae r f, Lp.coeFn_smul z f,
      Lp.coeFn_smul z (cutoff r f)] with x a b h k
    by_cases p : x ∈ Iic r <;> simp [a, b, h, k, p]

theorem contract (r : ℝ) (y : H) : ‖cutoff r y‖ ≤ ‖y‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [cutoff_ae r y] with x h
  by_cases p : x ∈ Iic r <;> simp [p, h]

/-- Test the event that the second reading is at most c given the first is t. -/
def read (t c : ℝ) : H →L[ℂ] H :=
  (cut (c - t)).mkContinuous 1 (fun y => by rw [one_mul]; exact contract _ _)

theorem read_ae (t c : ℝ) (y : H) :
    ⇑(read t c y) =ᵐ[ν] fun x => if t + x ≤ c then y x else 0 := by
  refine (cutoff_ae _ y).trans (Eventually.of_forall fun x => ?_)
  simp only [indicator, mem_Iic, le_sub_iff_add_le']

theorem sharp (t c : ℝ) (y : H) : read t c (read t c y) = read t c y := by
  apply Lp.ext
  filter_upwards [read_ae t c (read t c y), read_ae t c y] with x a b
  by_cases p : t + x ≤ c <;> simp [a, b, p]

theorem symmetric (t c : ℝ) (y z : H) :
    ⟪read t c y, z⟫_ℂ = ⟪y, read t c z⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [read_ae t c y, read_ae t c z] with x a b
  by_cases p : t + x ≤ c <;> simp [a, b, p]

theorem commute (t c u b : ℝ) (y : H) : read t c (read u b y) = read u b (read t c y) := by
  apply Lp.ext
  filter_upwards [read_ae t c (read u b y), read_ae u b (read t c y), read_ae t c y,
    read_ae u b y] with x a h k q
  by_cases p : t + x ≤ c <;> by_cases w : u + x ≤ b <;> simp [a, h, k, q, p, w]

def probability (t c : ℝ) (y : H) := ‖read t c y‖ ^ 2 / ‖y‖ ^ 2

theorem bounds (t c : ℝ) (y : H) : 0 ≤ probability t c y ∧ probability t c y ≤ 1 := by
  unfold probability
  refine ⟨by positivity, ?_⟩
  by_cases n : y = 0
  · simp [n]
  rw [div_le_one (by positivity)]
  exact pow_le_pow_left₀ (norm_nonneg _) (contract _ y) _

theorem norm_sq (y : H) : ‖y‖ ^ 2 = ∫ d, ‖y d‖ ^ 2 ∂ν := by
  have h : ((‖y‖ ^ 2 : ℝ) : ℂ) = ((∫ d, ‖y d‖ ^ 2 ∂ν : ℝ) : ℂ) := by
    have a : ⟪y,y⟫_ℂ = ((‖y‖ ^ 2 : ℝ) : ℂ) := by rw [inner_self_eq_norm_sq_to_K]; norm_cast
    rw [← a, L2.inner_def, ← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun d => ?_)
    beta_reduce
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  exact_mod_cast h

def flat : H := packet (fun _ => 1) (differentiable_const _)

theorem flat_ae : ⇑flat =ᵐ[ν] fun _ => 1 := packet_ae _ _

theorem unit_of_modulus {y : H} (h : ∀ᵐ x ∂ν, ‖y x‖ = 1) : ‖y‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [norm_sq]
  calc
    _ = ∫ _ : ℝ, (1 : ℝ) ^ 2 ∂ν := integral_congr_ae (h.mono fun d e => by rw [e])
    _ = _ := by simp

theorem flat_unit : ‖flat‖ = 1 :=
  unit_of_modulus (flat_ae.mono fun d h => by rw [h, norm_one])

theorem flat_ne : flat ≠ 0 := norm_ne_zero_iff.mp (by rw [flat_unit]; exact one_ne_zero)

def clip (r : ℝ) := max (min r 1) 0

/-- The entire conditional distribution is computed in the same state. -/
theorem cdf {y : H} (h : ∀ᵐ x ∂ν, ‖y x‖ = 1) (t c : ℝ) :
    probability t c y = clip (c - t) := by
  rw [probability, unit_of_modulus h, one_pow, div_one, norm_sq]
  have e : Iic (c - t) ∩ Icc (0 : ℝ) 1 = Icc 0 (min (c - t) 1) := by
    ext d
    simp only [mem_inter_iff, mem_Iic, mem_Icc, le_min_iff]
    exact and_left_comm
  calc
    _ = ∫ x, (Iic (c - t)).indicator (1 : ℝ → ℝ) x ∂ν := by
      apply integral_congr_ae
      filter_upwards [cutoff_ae (c - t) y, h] with x a b
      show ‖cutoff (c - t) y x‖ ^ 2 = _
      by_cases n : x ∈ Iic (c - t) <;> simp [a, n, b]
    _ = _ := by
      rw [integral_indicator_one measurableSet_Iic, Measure.real, ν,
        Measure.restrict_apply measurableSet_Iic, e, Real.volume_Icc, ENNReal.toReal_ofReal', sub_zero]
      rfl

theorem flat_cdf (t c : ℝ) : probability t c flat = clip (c - t) :=
  cdf (flat_ae.mono fun d h => by rw [h, norm_one]) t c

/-- Any two distinct positive first readings can be distinguished by one
    threshold on the second reading, with the same normalized profile. -/
theorem separates {s t : ℝ} (hs : 0 < s) (hst : s < t) :
    ∃ c : ℝ, 0 < c ∧ probability s c flat = 1 ∧ probability t c flat < 1 := by
  refine ⟨s + 1, by positivity, ?_, ?_⟩
  · rw [flat_cdf, clip, add_sub_cancel_left, min_self, max_eq_left zero_le_one]
  · rw [flat_cdf, clip, max_lt_iff]
    exact ⟨(min_le_left _ _).trans_lt (by linarith), zero_lt_one⟩

#print axioms sharp
#print axioms symmetric
#print axioms commute
#print axioms bounds
#print axioms flat_unit
#print axioms flat_cdf
#print axioms separates
end RelativeProfiles
