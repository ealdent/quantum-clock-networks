import TorusDefectVacuum

/-! # Off-diagonal matrix elements between approximate eigenspaces -/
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

open AntiWick.Infinite (End)

theorem identity {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (P : E →ₗᵢ[ℂ] E) (B : E →L[ℂ] E) (x y : E) {z : ℂ} (hz : ‖z‖ = 1) (w : ℂ) :
    (w-z) * ⟪x,B y⟫_ℂ =
    ⟪x,B (w • y - P y)⟫_ℂ + ⟪x,B (P y) - P (B y)⟫_ℂ +
    ⟪z • x - P x,z • P (B y)⟫_ℂ := by
  have he : z * conj z = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hz,one_pow,Complex.ofReal_one]
  rw [map_sub,map_smul,inner_sub_right,inner_smul_right,inner_sub_right,
    inner_sub_left,inner_smul_right,inner_smul_right,inner_smul_left,← mul_assoc,he,
    P.inner_map_map]
  ring

theorem inequality {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (P : E →ₗᵢ[ℂ] E) (B : E →L[ℂ] E) {x y : E}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) {z : ℂ} (hz : ‖z‖ = 1) (w : ℂ) :
    ‖w-z‖ * ‖⟪x,B y⟫_ℂ‖ ≤
      ‖B‖ * ‖P y - w • y‖ + ‖P.toContinuousLinearMap * B - B * P.toContinuousLinearMap‖ +
        ‖P x - z • x‖ * ‖B‖ := by
  rw [← norm_mul,identity P B x y hz w]
  refine (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · refine (norm_inner_le_norm _ _).trans ?_
    rw [hx,one_mul,norm_sub_rev (P y)]
    exact B.le_opNorm _
  · refine (norm_inner_le_norm _ _).trans ?_
    rw [hx,one_mul,norm_sub_rev]
    have he := (P.toContinuousLinearMap * B - B * P.toContinuousLinearMap).le_opNorm y
    rw [hy,mul_one] at he
    exact he
  refine (norm_inner_le_norm _ _).trans ?_
  rw [norm_smul,hz,one_mul,P.norm_map,norm_sub_rev (P x)]
  exact mul_le_mul_of_nonneg_left ((B.le_opNorm y).trans_eq (by rw [hy,mul_one])) (norm_nonneg _)

#print axioms identity
#print axioms inequality

end ADM.Quantum.TorusAtlas.Clip.Defect
