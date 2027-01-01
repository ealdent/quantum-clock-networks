import TorusQuadraticBridgeOrbit

/-! Independent neutral evolution of the clipped oscillator energies. The
regularizing mass and spectral cutoff remain parameters at this stage. -/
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

open Noise (minus times)
variable (β ρ w S l)

def initialProbe := Noise.probeZero β ρ w (fun y => quad l (cutoff S y))
  ((quad_smooth l).continuous.comp (cutoff S).continuous)

def momentumProbe := Noise.probeZero β ρ w (fun y => physicalMass (cutoff S y).2.2)
  (physicalMass_smooth.continuous.comp (cutoff S).continuous.snd.snd)

def cost (t : ℝ) : Probe AllMode :=
  minus (initialProbe β ρ w S l)
    (times (inertia s - inertia (s+t)) (momentumProbe β ρ w S))

theorem cost_value (t : ℝ) (z : Labels) :
    (cost β ρ w S l t).value z =
      quad l (weaken (cutoff S (Noise.phasePoint β ρ w t z))) := by
  change quad l (cutoff S (weaken (Noise.phasePoint β ρ w 0 z))) -
    (inertia s - inertia (s+t)) *
      physicalMass (cutoff S (weaken (Noise.phasePoint β ρ w 0 z))).2.2 = _
  rw [← TorusAtlas.Clip.commute,quad_eval,quad_eval]
  change _ - _ * physicalMass (weakCoord (cutoff S (Noise.phasePoint β ρ w 0 z)).2.2) = _
  simp only [TorusAtlas.cutoff_apply,Noise.phasePoint,TorusAtlas.Clip.data,add_zero]
  ring

theorem cost_deriv (t : ℝ) :
    HasDerivAt (fun q => (cost β ρ w S l q).op)
      ((-4 * inertia (s+t)) • (momentumProbe β ρ w S).op) t := by
  have hd : HasDerivAt (fun r => inertia s - inertia (s+r)) (4 * inertia (s+t)) t := by
    convert (((inertia_deriv (s+t)).comp t ((hasDerivAt_id' t).const_add s)).const_sub
      (inertia s)) using 1
    ring
  have ho (q : ℝ) : (cost β ρ w S l q).op = (initialProbe β ρ w S l).op -
      (inertia s - inertia (s+q)) • (momentumProbe β ρ w S).op := by
    rw [Noise.sub_op (A:=initialProbe β ρ w S l) (B:=times (inertia s - inertia (s+q))
      (momentumProbe β ρ w S)) (D:=cost β ρ w S l q) (fun _ => rfl),
      Noise.times_op,Complex.coe_smul]
  simp only [ho]
  convert (hd.smul_const (momentumProbe β ρ w S).op).const_sub (initialProbe β ρ w S l).op using 1
  rw [neg_mul,neg_smul]

def driver (t : ℝ) : Detector where
  toProbe := times (-exp (s+t)/c) (cost β ρ w S l t)
  invariant j τ z := by
    change _ * (cost β ρ w S l t).value _ = _ * (cost β ρ w S l t).value _
    rw [cost_value,cost_value,quad_turn]

theorem driver_value (t : ℝ) (z : Labels) :
    (driver β ρ w S l t).value z =
      (-exp (s+t)/c) * quad l (weaken (cutoff S (Noise.phasePoint β ρ w t z))) :=
  congrArg ((-exp (s+t)/c) * ·) (cost_value β ρ w S l t z)

theorem driver_op (t : ℝ) : (driver β ρ w S l t).op =
    ((-exp (s+t)/c:ℝ):ℂ) • (cost β ρ w S l t).op := Noise.times_op _ _

theorem driver_regular : TimeContinuous (driver β ρ w S l) := by
  let f := fun t : ℝ => -exp (s+t)/c
  let g := fun t : ℝ => f t * (inertia s - inertia (s+t))
  have hf : Continuous f := by unfold f; fun_prop
  have hg : Continuous g := by unfold g inertia; fun_prop
  let A := initialProbe β ρ w S l
  let B := momentumProbe β ρ w S
  intro t ε hε
  have hc : Continuous fun q => |f q - f t| * A.cap + |g q - g t| * B.cap := by fun_prop
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds (by
    simpa using hε : |f t - f t| * A.cap + |g t - g t| * B.cap < ε))] with q hq z
  refine lt_of_le_of_lt ?_ hq
  change |f q * (A.value z - (inertia s - inertia (s+q)) * B.value z) -
    f t * (A.value z - (inertia s - inertia (s+t)) * B.value z)| ≤ _
  rw [show f q * (A.value z - (inertia s - inertia (s+q)) * B.value z) -
    f t * (A.value z - (inertia s - inertia (s+t)) * B.value z) =
    (f q - f t)*A.value z - (g q - g t)*B.value z by unfold g; ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (A.bounded z) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (B.bounded z) (abs_nonneg _))

def flow (t : ℝ) : ↥neutral ≃ₗᵢ[ℂ] ↥neutral :=
  (driver_regular β ρ w S l).path.evolve β.hbar⁻¹ 0 t

def state (x : ↥neutral) (t : ℝ) : Fock AllMode := (flow β ρ w S l t x).val

theorem state_start (x : ↥neutral) : state β ρ w S l x 0 = x.val :=
  congrArg Subtype.val (evolved_start (driver_regular β ρ w S l).path β.hbar x)

theorem state_norm (x : ↥neutral) (t : ℝ) : ‖state β ρ w S l x t‖ = ‖x‖ :=
  (flow β ρ w S l t).norm_map x

theorem state_deriv {x : ↥neutral} (hx : ‖x‖ ≤ 1) (t : ℝ) :
    HasDerivAt (state β ρ w S l x)
      ((-Complex.I / (β.hbar:ℂ)) • (driver β ρ w S l t).op (state β ρ w S l x t)) t := by
  have hs := evolved_solves (T:=|t|) (driver_regular β ρ w S l).path β.hbar_pos hx
  exact ((neutral.subtypeL.restrictScalars ℝ).hasFDerivAt).comp_hasDerivAt t
    (hs.evolution t le_rfl)

#print axioms driver_value
#print axioms cost_deriv
#print axioms state_start
#print axioms state_deriv
end ADM.Quantum.Osgood.Quadratic
