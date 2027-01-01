import SliceKickError
import TorusSharpSeat
import TorusMotionFlowReadout

/-! # Coherent momentum pulses on the entire neutral Hilbert space -/
noncomputable section
namespace ADM.Slice.Kick
open Filter MeasureTheory Set
open scoped Topology InnerProductSpace ComplexConjugate Real
open Quantum Quantum.Sharp
open ADM.Gowdy.Weyl (phase phase_norm phase_add phase_cont)
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1200000

open AntiWick.Infinite (End neutral vacuum)
open Motion.Readout (meter detector hermitian contraction)
variable {a h r p : ℝ} {j : Fin 5} {ρ : TorusQuantum.Width}

def inclusion (j : Fin 5) : Position →ₗᵢ[ℂ] ↥neutral :=
  (seat j).comp transform.symm.toLinearIsometry

def frequency (ρ : TorusQuantum.Width) (h : ℝ) :=
  1 / (Real.sqrt 2 * ρ.val * Real.sqrt h)

def packet (ρ : TorusQuantum.Width) (j : Fin 5) (h r : ℝ) : ↥neutral :=
  inclusion j (line (r * frequency ρ h))

theorem packet_eq (ρ : TorusQuantum.Width) (j : Fin 5) (h r : ℝ) :
    packet ρ j h r = seat j (vector ((↑(r * frequency ρ h) : ℂ) * Complex.I)) := by
  change seat j (transform.symm (wave _)) = _
  rw [← transform_vector,LinearIsometryEquiv.symm_apply_apply]

@[simp] theorem packet_zero (ρ : TorusQuantum.Width) (j : Fin 5) (h : ℝ) :
    packet ρ j h 0 = vacuum := by
  rw [packet_eq,zero_mul,Complex.ofReal_zero,zero_mul,seat_vacuum]

@[simp] theorem packet_norm (ρ : TorusQuantum.Width) (j : Fin 5) (h r : ℝ) :
    ‖packet ρ j h r‖ = 1 := by
  rw [packet_eq,LinearIsometry.norm_map,vector,AntiWick.coherent_norm]

def variation (ρ : TorusQuantum.Width) (j : Fin 5) (h r : ℝ) : ↥neutral :=
  inclusion j (frequency ρ h • tangent (r * frequency ρ h))

theorem packet_deriv (ρ : TorusQuantum.Width) (j : Fin 5) (h r : ℝ) :
    HasDerivAt (packet ρ j h) (variation ρ j h r) r := by
  have hp := (line_deriv (r * frequency ρ h)).scomp r
    ((hasDerivAt_id' r).mul_const (frequency ρ h))
  rw [one_mul] at hp
  exact ((inclusion j).toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt r hp

def gain (a : ℝ) (ρ : TorusQuantum.Width) := a⁻¹ * (Real.sqrt 2 / ρ.val)

/-- The bounded metric meter becomes multiplication by a Gaussian convolution. -/
theorem meter_action (a : ℝ) (ρ : TorusQuantum.Width) (j : Fin 5) (h : ℝ)
    (v : Position) :
    meter a ρ j h (inclusion j v) =
      inclusion j (image (gain a ρ * Real.sqrt h) v) := by
  let k := gain a ρ * Real.sqrt h
  have ht (z : AntiWick.Infinite.AllMode → ℂ) :
      ((detector a ρ j).dilate (Real.sqrt h)).value z = symbol k (z (.inl j)).re := by
    change TorusAtlas.Clip.single 1 ((a⁻¹ • Osgood.shearX ρ)
      ((Real.sqrt h • z) (.inl j))) = TorusAtlas.Clip.single 1 _
    simp only [Osgood.shearX,ContinuousLinearMap.smul_apply,Complex.reCLM_apply,
      Pi.smul_apply,Complex.smul_re,smul_eq_mul,k,gain]
    congr 1
    ring
  change ((detector a ρ j).dilate (Real.sqrt h)).act (seat j (transform.symm v)) =
    seat j (transform.symm (image k v))
  rw [seat_act j (symbol_cont k) (symbol_bound k) _ ht]
  apply congrArg (seat j)
  apply transform.injective
  change transform (quant (symbol_cont k) (symbol_bound k) (transform.symm v)) = _
  rw [transform_quant,LinearIsometryEquiv.apply_symm_apply,
    LinearIsometryEquiv.apply_symm_apply]
  rfl

private theorem scale_identity (ρ : TorusQuantum.Width) (ha : 0 < a) (hh : 0 < h) :
    a/h * (gain a ρ * Real.sqrt h)/2 = frequency ρ h := by
  have hr := ρ.property
  have h2 : 0 < Real.sqrt 2 := by positivity
  have hs := Real.sqrt_pos.mpr hh
  unfold gain frequency
  field_simp
  nlinarith only [Real.sq_sqrt hh.le,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),
    congrArg (fun x : ℝ => x * (Real.sqrt h)^2)
      (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2))]

def price (a : ℝ) (ρ : TorusQuantum.Width) :=
  32 * a * (gain a ρ)^3 * ‖envelope‖

theorem price_nn (ha : 0 < a) (ρ : TorusQuantum.Width) : 0 ≤ price a ρ := by
  have hr := ρ.property
  unfold price gain
  positivity

theorem generator_error (ha : 0 < a) (ρ : TorusQuantum.Width) (j : Fin 5)
    (hh : 0 < h) (r : ℝ) :
    ‖variation ρ j h r - (Complex.I * (↑(a/h) : ℂ)) •
      meter a ρ j h (packet ρ j h r)‖ ≤ price a ρ * Real.sqrt h := by
  have hr := ρ.property
  have hk : 0 ≤ gain a ρ * Real.sqrt h := by unfold gain; positivity
  have he := position_error hk (div_pos ha hh).le (r * frequency ρ h)
  rw [scale_identity ρ ha hh] at he
  rw [variation,packet,meter_action,← map_smul,← map_sub,LinearIsometry.norm_map]
  refine he.trans_eq ?_
  rw [price, mul_pow,show (Real.sqrt h)^3 = h * Real.sqrt h by
    rw [pow_succ,Real.sq_sqrt hh.le]]
  field_simp

#print axioms packet_deriv
#print axioms meter_action
#print axioms generator_error
end ADM.Slice.Kick
