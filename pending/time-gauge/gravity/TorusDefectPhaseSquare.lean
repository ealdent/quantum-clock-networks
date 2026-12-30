import TorusDefectConcentration

/-! # A real formula for the squared phase error -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.Defect
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusSpace
open AntiWick (turn character Invariant)
open AntiWick.Infinite (AllMode AllOcc neutral component physical)
open AntiWick.Infinite.Packet (Localized drift)
open AntiWick.Infinite.Packet.Charge (occupationLaw omitted outside)
open TorusUnitary (Path)
variable {s c a : ℝ} {u : Atlas s c} {b : ScaleTT.Frame} {ρ : TorusQuantum.Width}

theorem phase_square (θ x y : ℝ) :
    ‖exponential θ x - exponential θ y‖^2 = 2 - 2 * Real.cos (θ*(x-y)) := by
  rw [exponential,exponential,← map_sub,RCLike.norm_conj,← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,Complex.exp_ofReal_mul_I_im,
    mul_sub θ x y,Real.cos_sub]
  linear_combination Real.sin_sq_add_cos_sq (θ*x) + Real.sin_sq_add_cos_sq (θ*y)

theorem phase_lip (θ x y : ℝ) :
    ‖exponential θ x - exponential θ y‖ ≤ |θ| * |x-y| := by
  let f (u : ℝ) := Complex.exp (↑(θ*u) * Complex.I)
  have h (u : ℝ) : HasDerivAt f
      (f u * ((↑(θ*1):ℂ) * Complex.I)) u :=
    (((hasDerivAt_id' u).const_mul θ).ofReal_comp.mul_const Complex.I).cexp
  have he := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (f:=f) (C:=|θ|) (fun u _ => (h u).differentiableAt)
    (fun u _ => by
      rw [(h u).deriv,norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,
        Real.norm_eq_abs,mul_one]
      simp only [f,Complex.norm_exp_ofReal_mul_I,one_mul,le_refl]) (mem_univ y) (mem_univ x)
  rw [exponential,exponential,← map_sub,RCLike.norm_conj]
  exact he

#print axioms phase_square
#print axioms phase_lip

end ADM.Quantum.TorusAtlas.Clip.Defect
