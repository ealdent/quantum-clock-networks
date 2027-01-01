import TensorCubicMatrix

/-! # Rapid decrease at bounded incoming energy for the integrated ADM matrix -/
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

open Wick
open scoped ComplexConjugate

theorem Bump.channel_bound (h : Bump s t f) (hc : c ≠ 0) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : Triad) (j : Signs) (M : ℝ), 0 ≤ M → Wick.loss g j ≤ M →
      ‖moment s t c f g j‖ * (Burst.sumK g)^m ≤ C * (2+4*M)^(m+2+3) := by
  obtain ⟨C,hC,p⟩ := h.marked hc (m+2)
  obtain ⟨D,hD,d⟩ := V_bound
  let R := Real.sqrt (2*hubble c^6)
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  refine ⟨D*R*C,by positivity,fun g j M hM hL => ?_⟩
  have hg := Burst.sumK_pos g
  have hp : |V g| * ‖signedM c g j‖ ≤ D * (Burst.sumK g)^2 * R := by
    rw [signedM_norm]
    exact mul_le_mul (d _) (multiplier_le c g) (norm_nonneg _) (by positivity)
  have hb := p g j M hM hL
  dsimp only at hb
  rw [h.moment_eq hc,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hp (norm_nonneg _)) (pow_nonneg hg.le _))
  apply le_trans _ (le_of_eq (mul_assoc (D*R) C ((2+4*M)^(m+2+3))).symm)
  apply le_trans _ (mul_le_mul_of_nonneg_left hb (mul_nonneg hD.le hR))
  exact le_of_eq (by rw [pow_add (Burst.sumK g) m 2]; ring)

theorem Bump.decay_matrix (h : Bump s t f) (hc : c ≠ 0) (e : Catalog) :
    Decay e (matrix e s t c f) := by
  obtain ⟨C,_,hb⟩ := h.channel_bound hc 4
  intro M hM
  exact ⟨C*(2+4*M)^(4+2+3:ℕ),fun g j hL =>
    (le_div_iff₀ (pow_pos (Burst.sumK_pos g.val) _)).mpr (hb g.val j M hM hL)⟩

#print axioms Bump.channel_bound
#print axioms Bump.decay_matrix

end Window

end ADM.Quantum.HJ.TensorCubic
