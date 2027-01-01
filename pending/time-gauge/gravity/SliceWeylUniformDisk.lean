import SliceWeylUniform

/-! # Uniform lower bounds on overlaps imply a common scalar approximation. -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Tidal.Fock.Thermal
open WaveSharp (phase phase_norm phase_add phase_neg)
open Quantum.AntiWick.Infinite (neutral)
open scoped InnerProduct Real
set_option maxHeartbeats 1500000
set_option maxRecDepth 3200
open WaveSharp (Momentum)

/-- The closest point of a convex set of overlaps supplies one common scalar. -/
theorem support_disk {S : Set ℂ} (hs : S.Nonempty) (hc : Convex ℝ S)
    {e : ℝ} (hl : ∀ z ∈ S, e ≤ ‖z‖) :
    ∃ p : ℂ, e ≤ ‖p‖ ∧ ∀ z ∈ S, ‖p‖^2 ≤ (conj p * z).re := by
  obtain ⟨p,hp,hh⟩ := exists_norm_eq_iInf_of_complete_convex hs.closure
    isClosed_closure.isComplete hc.closure 0
  have hk := (norm_eq_iInf_iff_real_inner_le_zero hc.closure hp).mp hh
  refine ⟨p,closure_minimal (t:={z : ℂ | e ≤ ‖z‖}) (fun _ => hl _)
    (isClosed_le continuous_const continuous_norm) hp,?_⟩
  intro z hz
  have hi := hk z (subset_closure hz)
  rw [zero_sub,inner_neg_left,inner_sub_right,real_inner_self_eq_norm_sq,Complex.inner,
    mul_comm z] at hi
  linarith

theorem common_scalar {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    {x y : W} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) {p : ℂ} {e : ℝ} (he : 0 < e) (hp : e ≤ ‖p‖)
    (h : ‖p‖^2 ≤ (conj p * ⟪x,y⟫_ℂ).re) :
    ‖y - p • x‖ ≤ Real.sqrt (1-e^2) := by
  rw [norm_sub_rev]
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [norm_sub_sq (𝕜:=ℂ),inner_smul_left,norm_smul,hx,hy,mul_one]
  change ‖p‖^2 - 2 * (conj p * ⟪x,y⟫_ℂ).re + 1^2 ≤ _
  exact le_trans (by nlinarith [pow_le_pow_left₀ he.le hp 2] :
    ‖p‖^2 - 2 * (conj p * ⟪x,y⟫_ℂ).re + 1^2 ≤ 1-e^2)
    (by rw [Real.sq_sqrt']; exact le_max_left _ _)

#print axioms support_disk
#print axioms common_scalar

end Tidal.Fock.Thermal

end ADM.Slice
