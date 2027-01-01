import TorusGravitonFidelityOverlap

/-! # The fidelity loss includes the boundary tail of the geometric column -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Classical
open LatticeCharge (Site)
open AntiWick.Infinite (End neutral)
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 650000
variable {i : Site} {L n : ℕ} {x : ↥neutral} {z : ℂ}

theorem waveEffect_inner (i : Site) (L : ℕ) (z : ℂ) (x y : ↥neutral) :
    ⟪waveEffect i L z x, y⟫_ℂ = ⟪x, waveEffect i L z y⟫_ℂ := by
  rw [waveEffect,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
    ← ContinuousLinearMap.adjoint_inner_right,ContinuousLinearMap.adjoint_inner_left]

theorem overlap_norm_sq (i : Site) (L : ℕ) (x : ↥neutral) (hz : ‖z‖ ≤ 1) :
    (overlap L z (unitEntry i x.val)).re = ‖(waveFactor i L z).adjoint x‖^2 := by
  rw [← waveEffect_expect i L x hz,waveEffect,ContinuousLinearMap.mul_apply,
    ← ContinuousLinearMap.adjoint_inner_left]
  exact inner_self_eq_norm_sq (𝕜:=ℂ) _

theorem waveEffect_norm_sq (i : Site) (L : ℕ) (x : ↥neutral) (hz : ‖z‖ ≤ 1) :
    ‖waveEffect i L z x‖^2 = (1-‖z‖^(2*L)) * (overlap L z (unitEntry i x.val)).re := by
  rw [← show (⟪waveEffect i L z x,waveEffect i L z x⟫_ℂ).re = ‖waveEffect i L z x‖^2 from
    inner_self_eq_norm_sq (𝕜:=ℂ) _,waveEffect_inner,← ContinuousLinearMap.mul_apply,
    waveEffect_square i L hz,ContinuousLinearMap.smul_apply,inner_smul_right,
    waveEffect_expect i L x hz,Complex.re_ofReal_mul]

/-- Squared distance to the effect and the squared boundary mass add up to the full loss. -/
theorem fidelity_loss (i : Site) (L : ℕ) (hx : ‖x‖ = 1) (hz : ‖z‖ ≤ 1) :
    ‖x - waveEffect i L z x‖^2 + (‖z‖^L * ‖(waveFactor i L z).adjoint x‖)^2 =
      1 - (overlap L z (unitEntry i x.val)).re := by
  rw [norm_sub_sq (𝕜:=ℂ),hx,one_pow,RCLike.re_to_complex,waveEffect_expect i L x hz,
    waveEffect_norm_sq i L x hz,mul_pow,← overlap_norm_sq i L x hz,← pow_mul,Nat.mul_comm L]
  ring

theorem fidelity_gap (i : Site) (L : ℕ) (hx : ‖x‖ = 1) (hz : ‖z‖ ≤ 1) :
    ‖x - waveEffect i L z x‖^2 ≤ 1 - (overlap L z (unitEntry i x.val)).re := by
  rw [← fidelity_loss i L hx hz]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem fidelity_boundary (i : Site) (n : ℕ) (x : ↥neutral) (z : ℂ) :
    ‖down i n (waveEffect i (n+1) z x) - z • waveEffect i (n+1) z x‖ ≤
      Real.sqrt (1-‖z‖^2) * (‖z‖^(n+1) * ‖(waveFactor i (n+1) z).adjoint x‖) := by
  let B := waveFactor i (n+1) z
  change ‖(down i n * B - z • B) (B.adjoint x)‖ ≤ _
  rw [← mul_assoc]
  exact (down i n * B - z • B).le_of_opNorm_le (waveFactor_defect_norm i n z) _

#print axioms waveEffect_inner
#print axioms overlap_norm_sq
#print axioms waveEffect_norm_sq
#print axioms fidelity_loss
#print axioms fidelity_gap
#print axioms fidelity_boundary

end ADM.Quantum.Osgood.Pair
