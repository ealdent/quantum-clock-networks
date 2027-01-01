import TorusQuadraticBridgeMass

/-! The clipped quadratic equation on every mode, with zero added mass. -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic
open Filter Set MeasureTheory
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
open Real (exp log)
open LatticeCharge (Site idx)
open TensorForm (Index K K_pos K_ge_one)
open LatticeAtlas (envelope envelope_pos site coefficient)
open TorusAtlas (Atlas Coord weaken weakCoord cutoff)
open TorusAtlas.Clip (Window domain domain_iff)
open AntiWick (Fock)
open AntiWick.Infinite (AllMode neutral analyze law)
open AntiWick.Infinite.Packet (Labels)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
variable {a s c t L : ℝ} {u : Atlas s c}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {w : Window u a} {S : Finset Site} {l : ℝ}

open Noise
variable (β ρ w)

def positionProbe := probeZero β ρ w position position_smooth.continuous

theorem position_value (t : ℝ) (z : Labels) :
    (positionProbe β ρ w).value z = position (weaken (phasePoint β ρ w t z)) := rfl

def pureCost (t : ℝ) := minus (meter β ρ w t) (positionProbe β ρ w)

theorem pureCost_value (t : ℝ) (z : Labels) :
    (pureCost β ρ w t).value z = quad 0 (weaken (phasePoint β ρ w t z)) := by
  change (meter β ρ w t).value z - (positionProbe β ρ w).value z = _
  rw [meter_value,position_value β ρ w t,energy,position,vacuumEnergy,quad]
  ring

theorem pureCost_op (t : ℝ) :
    (pureCost β ρ w t).op = (meter β ρ w t).op - (positionProbe β ρ w).op :=
  sub_op (fun _ => rfl)

theorem pureCost_limit (t : ℝ) (z : Labels) :
    Tendsto (fun S => (cost β ρ w S 0 t).value z) atTop (𝓝 ((pureCost β ρ w t).value z)) := by
  simp only [cost_value,pureCost_value]
  let d := phasePoint β ρ w t z
  have he := (ContinuousLinearMap.apply ℝ ChartState d).continuous.tendsto weaken
  exact (quad_smooth 0).continuous.continuousAt.tendsto.comp (he.comp TorusAtlas.operator_limit)

/-- The quadratic generator uses exactly the input clip and time coordinate
of the full evolution on the observation window. All sites are retained. -/
def oscillator (t : ℝ) : Detector where
  toProbe := times (-exp (s+t)/c) (pureCost β ρ w t)
  invariant j τ z := by
    apply congrArg ((-exp (s+t)/c) * ·)
    exact tendsto_nhds_unique (pureCost_limit β ρ w t _)
      ((pureCost_limit β ρ w t z).congr' (Eventually.of_forall fun S => by
        simp only [cost_value,quad_turn]))

theorem oscillator_value (t : ℝ) (z : Labels) :
    (oscillator β ρ w t).value z =
      (-exp (s+t)/c) * quad 0 (weaken (phasePoint β ρ w t z)) :=
  congrArg ((-exp (s+t)/c) * ·) (pureCost_value _ _ _ _ _)

theorem oscillator_op (t : ℝ) :
    (oscillator β ρ w t).op = ((-exp (s+t)/c:ℝ):ℂ) •
      ((meter β ρ w t).op - (positionProbe β ρ w).op) := by
  rw [← pureCost_op]
  exact times_op _ _

theorem oscillator_regular : TimeContinuous (oscillator β ρ w) := by
  let f := fun t : ℝ => -exp (s+t)/c
  let g := fun t : ℝ => f t * (inertia s - inertia (s+t))
  have hf : Continuous f := by unfold f; fun_prop
  have hg : Continuous g := by unfold g inertia; fun_prop
  let A := minus (start β ρ w) (positionProbe β ρ w)
  let B := mom β ρ w
  intro t ε hε
  have hc : Continuous fun q => |f q - f t| * A.cap + |g q - g t| * B.cap := by fun_prop
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds (by
    simpa using hε : |f t - f t| * A.cap + |g t - g t| * B.cap < ε))] with q hq z
  refine lt_of_le_of_lt ?_ hq
  rw [show (oscillator β ρ w q).value z - (oscillator β ρ w t).value z =
      (f q - f t)*A.value z - (g q - g t)*B.value z by
    change f q * ((start β ρ w).value z - (inertia s - inertia (s+q)) * B.value z -
      (positionProbe β ρ w).value z) - f t * ((start β ρ w).value z -
       (inertia s - inertia (s+t)) * B.value z - (positionProbe β ρ w).value z) = _
    simp only [g,A,minus]
    ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (A.bounded z) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (B.bounded z) (abs_nonneg _))

def evolution (t : ℝ) : ↥neutral ≃ₗᵢ[ℂ] ↥neutral :=
  (oscillator_regular β ρ w).path.evolve β.hbar⁻¹ 0 t

def path (x : ↥neutral) (t : ℝ) : Fock AllMode := (evolution β ρ w t x).val

theorem path_start (x : ↥neutral) : path β ρ w x 0 = x.val :=
  congrArg Subtype.val (evolved_start (oscillator_regular β ρ w).path β.hbar x)

theorem path_norm (x : ↥neutral) (t : ℝ) : ‖path β ρ w x t‖ = ‖x‖ :=
  (evolution β ρ w t).norm_map x

theorem path_deriv {x : ↥neutral} (hx : ‖x‖ ≤ 1) (t : ℝ) :
    HasDerivAt (path β ρ w x)
      ((-Complex.I / (β.hbar:ℂ)) • (oscillator β ρ w t).op (path β ρ w x t)) t := by
  have hs := evolved_solves (T:=|t|) (oscillator_regular β ρ w).path β.hbar_pos hx
  exact ((neutral.subtypeL.restrictScalars ℝ).hasFDerivAt).comp_hasDerivAt t
    (hs.evolution t le_rfl)

#print axioms oscillator_value
#print axioms oscillator_regular
#print axioms path_deriv
#print axioms path_start
end ADM.Quantum.Osgood.Quadratic
