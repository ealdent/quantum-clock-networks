import GowdyVolumeUVShearSpin

/-! # The exact spinor system after removing the dilation term -/
noncomputable section
namespace ADM.Gowdy.VolumeUV
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Product (Op Vacuum Space cutoff)
open VolumeUVProduct (Admissible implement implement_tendsto)
open Weyl (phase phase_add phase_norm phase_zero phase_cont)
open scoped InnerProductSpace ComplexConjugate

variable {w : ℝ} {u v : ℝ → ℂ}

/-- The two components after the normal-ordered time-dependent shear. -/
structure SmoothSystem (w : ℝ) (u v : ℝ → ℂ) : Prop where
  du : ∀ b, HasDerivAt u (Complex.I*(shearRate w b:ℂ)/4 * v b) b
  dv : ∀ b, HasDerivAt v (-Complex.I*(shearRate w b:ℂ)/4 * u b -
    Complex.I * ((w:ℂ)*(Real.exp b:ℂ)+(shearRate w b:ℂ)/2) * v b) b

theorem kick_deriv (hw : w ≠ 0) (he : Evolves w u v) (b : ℝ) :
    let x := fun t => (kick (shearRate w t) (u t,v t)).1
    let y := fun t => (kick (shearRate w t) (u t,v t)).2
    HasDerivAt x (Complex.I*(shearRate w b:ℂ)/4 * (x b + y b)) b ∧
    HasDerivAt y (-Complex.I*((w:ℂ)*(Real.exp b:ℂ)) * y b -
      Complex.I*(shearRate w b:ℂ)/4 * (x b + y b)) b := by
  have hd := ((((shearRate_deriv w b).ofReal_comp.const_mul Complex.I).div_const 2).mul
    ((he.du b).add (he.dv b)))
  constructor
  · refine ((he.du b).sub hd).congr_deriv ?_
    simp only [kick,Pi.add_apply,Complex.ofReal_neg]
    linear_combination first_eq (shear_mul_c hw b) (u b) (v b)
  · refine ((he.dv b).add hd).congr_deriv ?_
    simp only [kick,Pi.add_apply,Complex.ofReal_neg]
    linear_combination second_eq (shear_mul_c hw b) (u b) (v b)

theorem spin_evolves (hw : w ≠ 0) (a : ℝ) (z : ℂ × ℂ) :
    SmoothSystem w (fun b => (spin w a b z).1) (fun b => (spin w a b z).2) := by
  have he := transport_evolves w a (kick (-shearRate w a) z)
  constructor
  · intro b
    refine ((spin_phase_deriv w a b).mul (kick_deriv hw he b).1).congr_deriv ?_
    simp only [spin,Prod.smul_snd,smul_eq_mul]
    ring
  · intro b
    refine ((spin_phase_deriv w a b).mul (kick_deriv hw he b).2).congr_deriv ?_
    simp only [spin,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring

#print axioms SmoothSystem
#print axioms kick_deriv
#print axioms spin_evolves

end ADM.Gowdy.VolumeUV
