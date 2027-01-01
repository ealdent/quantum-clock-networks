import TensorCubicPulse
import DeSitterPhysical

/-! # Recovering coherence from four bounded events in a fixed physical sector -/
noncomputable section
namespace ADM.Quantum.HJ.TensorCubic
open Filter Set Flow RadialTT
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

open Flow.DeSitter Flow.DeSitter.Torus ADM.Gowdy ADM.Gowdy.Operator.Spectrum
open scoped InnerProductSpace
variable {c k : ℝ}

open TorusSpace LatticeTT EinsteinVertex
open TensorForm (Ray Forward forward_ne)
open LocalHessian (sine phase sine_eval)

namespace Window
open scoped ContDiff
variable {s t : ℝ} {f : ℝ → ℂ}

namespace Readout
open Binary
open scoped ComplexConjugate

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (p q : E)

def click (z : ℂ) := Binary.project (p+z • q)

def difference (z : ℂ) (ψ : E) : ℝ :=
  (prob (click p q z) ψ - prob (click p q (-z)) ψ)/2

def coherence (ψ : E) : ℂ :=
  (difference p q 1 ψ:ℂ) + (difference p q Complex.I ψ:ℂ)*Complex.I

theorem click_effect (z : ℂ) : Effect (click p q z) := projection _

theorem click_prob (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (ho : ⟪p,q⟫_ℂ = 0)
    {z : ℂ} (hz : ‖z‖ = 1) (ψ : E) :
    prob (click p q z) ψ = ‖⟪p,ψ⟫_ℂ + conj z * ⟪q,ψ⟫_ℂ‖^2/2 := by
  have hd : ‖p+z • q‖^2 = 2 := by
    rw [norm_add_sq (𝕜:=ℂ),inner_smul_right,ho,mul_zero,norm_smul,hp,hq,hz]
    norm_num
  rw [click,project_prob,inner_add_left,inner_smul_left,hd]

theorem coherence_eq (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (ho : ⟪p,q⟫_ℂ = 0) (ψ : E) :
    coherence p q ψ = conj ⟪p,ψ⟫_ℂ * ⟪q,ψ⟫_ℂ := by
  rw [coherence,difference,difference,click_prob p q hp hq ho norm_one,
    click_prob p q hp hq ho (by simp : ‖(-1:ℂ)‖ = 1),click_prob p q hp hq ho Complex.norm_I,
    click_prob p q hp hq ho (by simp : ‖-Complex.I‖ = 1)]
  generalize ⟪p,ψ⟫_ℂ = a
  generalize ⟪q,ψ⟫_ℂ = b
  apply Complex.ext <;>
    simp [Complex.sq_norm,Complex.normSq_apply,Complex.mul_re,Complex.mul_im] <;> ring

end

#print axioms click_effect
#print axioms coherence_eq

end Readout

end Window

end ADM.Quantum.HJ.TensorCubic
