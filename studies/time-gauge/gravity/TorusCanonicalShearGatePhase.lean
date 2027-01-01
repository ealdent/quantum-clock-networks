import TorusCanonicalShearGatePulse

/-! # Uniform calibration in norm for the two scalar responses -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Real
open LatticeCharge (Site)
open AntiWick.Infinite (AllMode AllOcc Space neutral momentum End)
open Pair (left right distinct)
open ADM.Quantum.Motion
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
set_option synthInstance.maxHeartbeats 290000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 1400000
set_option maxRecDepth 3500

open ADM.Slice (kick kick_unitary kick_intertwine)
open ADM.Slice.GroupLaw (kick_zero kick_add)
open ADM.Gowdy.Weyl (phase phase_zero phase_norm phase_add phase_star)
open Causal (gate arm apply_norm order_povm controlled controlled_apply)
open Successive (Complete fork fork_complete)
variable {i : Site} {U V G : End}


theorem scalar_error (g : IsSelfAdjoint G) (x : ↥neutral) (d l : ℝ) :
    ‖kick l G x - phase (d*l) • x‖ ≤ ‖G x - (d:ℂ) • x‖ * |l| := by
  let f (r : ℝ) := phase (-d*r) • kick r G x
  have df (r : ℝ) : HasDerivAt f ((phase (-d*r) * Complex.I) •
      kick r G (G x - (d:ℂ) • x)) r := by
    have hd : HasDerivAt (fun t : ℝ => phase (-d*t))
        (phase (-d*r) * ((↑(-d):ℂ)*Complex.I)) r := by
      simpa only [mul_one] using
        (((hasDerivAt_id' r).const_mul (-d)).ofReal_comp.mul_const Complex.I).cexp
    have ht := hd.smul (Kick.tangent G x r)
    rw [← ContinuousLinearMap.mul_apply G (kick r G),
      kick_intertwine r (show G * G = G * G from rfl),ContinuousLinearMap.mul_apply,
      Complex.ofReal_neg] at ht
    rw [map_sub,map_smul]
    convert ht using 1
    module
  have hh (r : ℝ) (_hr : r ∈ Icc (-|l|) |l|) :
      ‖deriv f r‖ ≤ ‖G x - (d:ℂ) • x‖ := by
    rw [(df r).deriv,norm_smul,norm_mul,phase_norm,Complex.norm_I,one_mul,one_mul,
      ADM.Slice.kick_norm _ g]
  have h := (convex_Icc (-|l|) |l|).norm_image_sub_le_of_norm_deriv_le
    (fun r _ => (df r).differentiableAt) hh
    (show (0:ℝ) ∈ Icc (-|l|) |l| from abs_le.mp (by simp)) (abs_le.mp (le_refl |l|))
  dsimp only [f] at h
  rw [mul_zero,phase_zero,one_smul,kick_zero,ContinuousLinearMap.one_apply,
    sub_zero,Real.norm_eq_abs] at h
  rw [← one_mul ‖_‖,← phase_norm (-d*l),← norm_smul,smul_sub,smul_smul,← phase_add,
    neg_mul,neg_add_cancel,phase_zero,one_smul]
  rwa [neg_mul] at h

def gain (b : Fin 2) (d : ℝ) : ℂ :=
  if b = 0 then (Real.cos d:ℂ) else (Real.sin d:ℂ) * Complex.I

theorem gain_zero (d : ℝ) : gain 0 d = (Real.cos d:ℂ) := if_pos rfl
theorem gain_one (d : ℝ) : gain 1 d = (Real.sin d:ℂ) * Complex.I := if_neg (by decide)

theorem gain_bound (b : Fin 2) (d : ℝ) : ‖gain b d‖ ≤ 1 := by
  rcases (show b = 0 ∨ b = 1 by omega) with rfl|rfl
  · rw [gain_zero,Complex.norm_real,Real.norm_eq_abs];exact Real.abs_cos_le_one _
  · rw [gain_one,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
    exact Real.abs_sin_le_one _

theorem gain_sum (d : ℝ) : gain 0 d = (1/2:ℂ) * (phase d + phase (-d)) := by
  rw [gain_zero,phase,phase,Complex.ofReal_neg,← Complex.cos_add_sin_I,← Complex.cos_sub_sin_I,
    Complex.ofReal_cos]
  ring

theorem gain_diff (d : ℝ) : gain 1 d = (1/2:ℂ) * (phase d - phase (-d)) := by
  rw [gain_one,phase,phase,Complex.ofReal_neg,← Complex.cos_add_sin_I,← Complex.cos_sub_sin_I,
    Complex.ofReal_sin]
  ring

#print axioms scalar_error
#print axioms gain_diff
end ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
