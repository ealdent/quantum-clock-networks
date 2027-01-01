import TorusCanonicalShearGateOutput
import TorusCanonicalShearGatePhase

/-! # Finite-h state error for each physical reading -/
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


theorem corrected_error (g : IsSelfAdjoint G) (z : Commute (Z i) G)
    (s : Commute (S i) G) (b : Fin 2) (x : ↥neutral) (d : ℝ) :
    ‖corrected i G b x - gain b d • x‖ ≤ ‖G x - (d:ℂ) • x‖ := by
  have h₀ := scalar_error g x d 1
  have h₁ := scalar_error g x d (-1)
  rw [mul_one,abs_one,mul_one] at h₀
  rw [mul_neg_one,abs_neg,abs_one,mul_one] at h₁
  rcases (show b = 0 ∨ b = 1 by omega) with rfl|rfl
  · rw [corrected_zero z s,ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply,
      gain_sum,← smul_smul,← smul_sub,add_smul,add_sub_add_comm,norm_smul,
      norm_div,norm_one,Complex.norm_ofNat]
    refine le_trans (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add h₀ h₁))
      (by norm_num : (0:ℝ) ≤ 1/2)) ?_
    linarith
  · rw [corrected_one z s,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,
      gain_diff,← smul_smul,← smul_sub,sub_smul,sub_sub_sub_comm,norm_smul,
      norm_div,norm_one,Complex.norm_ofNat]
    refine le_trans (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add h₀ h₁))
      (by norm_num : (0:ℝ) ≤ 1/2)) ?_
    linarith

variable (a : ℝ) (ρ : TorusQuantum.Width) (j : Fin 5) (h ν : ℝ)

/-- The bias produces a nonzero signed slope at the unperturbed metric.
The real sensitivity ν is fixed when the apparatus is chosen. -/
def angle (ν r : ℝ) := Real.pi/4 + ν*r

def coupler : End :=
  ((↑(Real.pi / 4 : ℝ)):ℂ) • (1:End) + (ν:ℂ) • Readout.meter a ρ j h

theorem coupler_sa : IsSelfAdjoint (coupler a ρ j h ν) := by
  change star (coupler a ρ j h ν) = _
  rw [coupler,star_add (((↑(Real.pi / 4 : ℝ)):ℂ) • (1:End))
    ((ν:ℂ) • Readout.meter a ρ j h),star_smul,star_smul,
    (Readout.hermitian a ρ j h).star_eq]
  have he : star (1:End) = (1:End) := by
    rw [ContinuousLinearMap.star_eq_adjoint]
    exact ContinuousLinearMap.adjoint_id
  rw [he]
  simp

theorem coupler_comm {A : End} (hc : Commute A (Readout.meter a ρ j h)) :
    Commute A (coupler a ρ j h ν) := by
  change A * coupler a ρ j h ν = coupler a ρ j h ν * A
  rw [coupler,mul_add,add_mul,sc_left,sc_left,sc_right,sc_right,mul_one,one_mul,hc.eq]

theorem ready (i : Site) : Complete (corrected i (coupler a ρ j h ν)) :=
  complete (coupler_sa _ _ _ _ _) (coupler_comm _ _ _ _ _ (commutes i a ρ j h).2)

theorem reading_error (i : Site) (b : Fin 2) (x : ↥neutral) (d : ℝ) :
    ‖corrected i (coupler a ρ j h ν) b x - gain b (angle ν d) • x‖ ≤
      |ν| * ‖Readout.meter a ρ j h x - (d:ℂ) • x‖ := by
  refine le_trans (corrected_error (coupler_sa _ _ _ _ _)
    (coupler_comm _ _ _ _ _ (commutes i a ρ j h).2)
    (coupler_comm _ _ _ _ _ (commutes i a ρ j h).1) b x _) ?_
  rw [coupler,angle,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply,Complex.ofReal_add,
    Complex.ofReal_mul,add_smul,add_sub_add_left_eq_sub,← smul_smul,← smul_sub,
    norm_smul,Complex.norm_real,Real.norm_eq_abs]

#print axioms ready
#print axioms reading_error
end ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
