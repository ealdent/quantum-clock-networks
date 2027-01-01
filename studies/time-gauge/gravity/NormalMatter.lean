import NormalMatterBase

/-! # The scalar force and metric principal part imply one fixed squeeze, on every metric -/
noncomputable section
namespace ADM.Quantum.NormalField
open TorusSpace Wheeler HJ Weight
open scoped InnerProductSpace
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048

variable {D : Type*} [AddCommGroup D] [Module ℂ D] {K : Op D} {M : L → Op D}
  {u : Interaction}

/-- Seven more entries of the kinetic symbol. These are properties of
ultralocal metric directions acting on the usual scalar-force labels. -/
structure PrincipalForce (K : Op D) (M : L → Op D) (u : Interaction) : Prop
    extends Kinematics K M where
  first : ∀ f, Principal K M squareDensity (spatialForce (metricCoeff metric.v) f)
  second : ∀ f, Principal K M squareDensity (matter metric.v u f)
  grad : ∀ f, Principal K M metric.v (spatialForce (metricCoeff squareDensity) f)
  potential : ∀ f, Principal K M metric.v (matter squareDensity u f)
  trace : ∀ f, Principal K M metricTrace (spatialForce (metricCoeff squareDensity) f)
  raise : ∀ f, Principal K M squareDensity (spatialForce (diagCoeff metric.v) f)
  lower : ∀ f, Principal K M metric.w (spatialForce (diagCoeff squareDensity) f)

theorem canonical_force_symbol (u : Interaction) (r : ℝ) :
    PrincipalForce (H u r 1) mult u :=
  ⟨wave_kinematics u r,fun _ => wave_principal _ _ _ _,fun _ => wave_principal _ _ _ _,
    fun _ => wave_principal _ _ _ _,fun _ => wave_principal _ _ _ _,
    fun _ => wave_principal _ _ _ _,fun _ => wave_principal _ _ _ _,
    fun _ => wave_principal _ _ _ _⟩

/-- The other dynamical input is the Heisenberg force on the recovered
canonical momentum. The force and this momentum commute with the four
metric functions, as in the unreduced classical canonical coordinates. -/
structure MatterDynamics (K : Op D) (M : L → Op D) (u : Interaction) : Prop
    extends PrincipalForce K M u where
  independent : ∀ a, Pilot a → ∀ f, move (M a) (momentum K M f) = 0
  config : ∀ a, Pilot a → ∀ f, move (M a) (move K (momentum K M f)) = 0
  force : ∀ f, move K (momentum K M f) =
    (-1:ℂ) • (M (spatialForce (metricCoeff metric.v) f) + M (matter metric.v u f))

variable (h : MatterDynamics K M u)
include h

theorem MatterDynamics.slot {a : L} (ha : Pilot a) (f : R) :
    (setup K M).MetricSlot (M (fieldTest f)) (M a) := by
  refine ⟨h.neutral ha f,?_⟩
  change move (move K (M a)) (momentum K M f) = 0
  rw [move_move,h.independent _ ha,h.config _ ha,move_zero,sub_zero]

theorem MatterDynamics.laws (n : ℕ) :
    (setup K M).Laws (M (fieldTest (mode n))) (forceCoeffs M u (mode n)) ((n:ℝ)^2) := by
  let f := mode n
  refine ⟨h.slot .vol f,h.slot .sq f,h.slot .tr f,h.slot .inv f,h.force f,
    ?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [Complex.ofReal_div,Complex.ofReal_neg,Complex.ofReal_one,
      Complex.ofReal_ofNat,neg_div] using (h.first f).sends h.toLabels (raise_force f)
  · simpa only [Complex.ofReal_div,Complex.ofReal_neg,Complex.ofReal_ofNat,neg_div] using
      (h.second f).sends h.toLabels (raise_matter u f)
  · simpa only [Complex.ofReal_neg,Complex.ofReal_one] using
      (h.grad f).sends h.toLabels (degree_force f)
  · simpa only [Complex.ofReal_div,Complex.ofReal_neg,Complex.ofReal_ofNat,neg_div] using
      (h.potential f).sends h.toLabels (degree_matter u f)
  · simpa only [Complex.ofReal_neg,Complex.ofReal_ofNat] using
      (h.trace f).sends h.toLabels (erase_metric f)
  · simpa only [Complex.ofReal_div,Complex.ofReal_neg,Complex.ofReal_ofNat,neg_div] using
      (h.raise f).sends h.toLabels (raise_diagonal f)
  · simpa only [Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_ofNat] using
      (h.lower f).sends h.toLabels (lower_diagonal n)

theorem MatterDynamics.heat (n : ℕ) :
    move (setup K M).squeeze (M (fieldTest (mode n))) =
      (((n:ℝ)^2:ℝ):ℂ) • M (fieldTest (mode n)) := (h.laws n).heat

#print axioms canonical_force_symbol
#print axioms MatterDynamics.slot
#print axioms MatterDynamics.laws
#print axioms MatterDynamics.heat
end ADM.Quantum.NormalField
