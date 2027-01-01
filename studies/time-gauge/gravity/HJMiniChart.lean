import HJMiniScale

/-!
# A tensor line normalized to exactly fixed total volume

A single global metric dilation compensates the nonlinear volume change
of the line of configuration perturbations. Its derivative contributes
both to the shape tangent and to the momentum normalization.
-/

noncomputable section
namespace ADM.Quantum.HJ.Mini
open TorusSpace Wheeler Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 850000

def raw (v : Fields J) (u : ℝ) : Q := region.move background v u

def factor (α : ℝ) (v : Fields J) (u : ℝ) : ℝ :=
  2*α - (2/3) * Real.log (volume.val (raw v u))

def rate (v : Fields J) (u : ℝ) : ℝ :=
  -(2/3) * (pairing (momentumAt (raw v u) volume) v / volume.val (raw v u))

def jac (v : Fields J) (u : ℝ) : ℝ := 1 + u * rate v u

def point (α : ℝ) (v : Fields J) (u : ℝ) : Q :=
  rescale (factor α v u) (raw v u)

def shapeVector (α : ℝ) (v : Fields J) (u : ℝ) : Fields J :=
  stretch (factor α v u) v + rate v u • metricDilation.X (point α v u)

variable (α : ℝ) (v : Fields J)

theorem factor_zero : factor α v 0 = 2*α := by
  rw [factor, raw, Region.start, volume_unit, Real.log_one, mul_zero, sub_zero]

theorem point_zero : point α v 0 = rescale (2*α) background := by
  rw [point, factor_zero, raw, Region.start]

theorem raw_smul (x t : ℝ) :
    raw v (t*x) = region.move background (x • v) t := by
  have e : background.val + (t*x) • project region.flip v =
      background.val + t • project region.flip (x • v) := by rw [map_smul, smul_smul]
  by_cases h : background.val + (t*x) • project region.flip v ∈ region.carrier
  · have g : background.val + t • project region.flip (x • v) ∈ region.carrier := e ▸ h
    rw [raw, Region.move, Region.move, dif_pos h, dif_pos g]
    exact Subtype.ext e
  · have g : background.val + t • project region.flip (x • v) ∉ region.carrier := e ▸ h
    rw [raw, Region.move, Region.move, dif_neg h, dif_neg g]

theorem point_volume (u : ℝ) : volume.val (point α v u) = (Real.exp α)^3 := by
  rw [point, finite_weight _ _ volume_weight, factor,
    show 3 / 2 * (2*α - 2/3 * Real.log (volume.val (raw v u))) =
      3*α - Real.log (volume.val (raw v u)) by ring,
    Real.exp_sub, Real.exp_log (volume_pos _), div_mul_cancel₀ _ (volume_pos _).ne',
    ← Real.exp_nat_mul]
  norm_num

theorem shape_volume (u : ℝ) :
    pairing (momentumAt (point α v u) volume) (shapeVector α v u) = 0 := by
  have e : pairing (momentumAt (point α v u) volume) (metricDilation.X (point α v u)) =
      3/2 * volume.val (point α v u) :=
    congrFun (congrArg Subtype.val volume_weight) _
  have f : pairing (momentumAt (point α v u) volume) (stretch (factor α v u) v) =
      Real.exp (3/2 * factor α v u) * pairing (momentumAt (raw v u) volume) v :=
    finite_momentum _ _ volume_weight _
  have h := (volume_pos (raw v u)).ne'
  rw [shapeVector, map_add, map_smul, smul_eq_mul, e, f, rate, point,
    finite_weight _ _ volume_weight]
  field_simp
  ring

theorem factor_deriv :
    ∀ᶠ u : ℝ in 𝓝 0, HasDerivAt (factor α v) (rate v u) u := by
  filter_upwards [line_derivative volume background v] with u hu
  have h := ((hu.log (volume_pos (raw v u)).ne').const_mul (2/3 : ℝ)).const_sub (2*α)
  rw [← neg_mul] at h
  exact h

theorem factor_limit : Tendsto (factor α v) (𝓝 0) (𝓝 (2*α)) := by
  have h := (factor_deriv α v).self_of_nhds.continuousAt.tendsto
  rwa [factor_zero] at h

theorem jac_limit : Tendsto (jac v) (𝓝 0) (𝓝 1) := by
  have h₁ : ContinuousAt (fun t => pairing (momentumAt (raw v t) volume) v) 0 :=
    (hessianAt_deriv background volume v v).continuousAt
  have h₂ : ContinuousAt (fun t => volume.val (raw v t)) 0 :=
    (momentumAt_deriv background volume v).continuousAt
  have h₃ : ContinuousAt (rate v) 0 :=
    continuousAt_const.mul (h₁.div h₂ (volume_pos (raw v 0)).ne')
  have h₄ : ContinuousAt (jac v) 0 :=
    continuousAt_const.add (continuousAt_id.mul h₃)
  simpa only [show jac v 0 = 1 by rw [jac, zero_mul, add_zero]] using h₄.tendsto

theorem jac_ne : ∀ᶠ u : ℝ in 𝓝 0, jac v u ≠ 0 :=
  (jac_limit v).eventually (eventually_ne_nhds one_ne_zero)

theorem point_scale_deriv (u : ℝ) (a : Integrated) :
    HasDerivAt (fun β => a.val (point β v u))
      (pairing (momentumAt (point α v u) a) (scaleVector (point α v u))) α := by
  have d : HasDerivAt (fun β => factor β v u) 2 α := by
    simpa only [factor, mul_one] using
      (((hasDerivAt_id' α).const_mul 2).sub_const (2/3 * Real.log (volume.val (raw v u))))
  have h := (dilation_deriv a (factor α v u) (raw v u)).comp α d
  rw [scaleAt, directionAt_eval, mul_comm] at h
  rw [scaleVector, map_smul, smul_eq_mul]
  exact h

#print axioms point_zero
#print axioms raw_smul
#print axioms point_volume
#print axioms shape_volume
#print axioms factor_deriv
#print axioms factor_limit
#print axioms jac_limit
#print axioms jac_ne
#print axioms point_scale_deriv

end ADM.Quantum.HJ.Mini
