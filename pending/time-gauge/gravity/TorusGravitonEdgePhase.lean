import TorusGravitonEdgeOperator

/-! # First phase defect controls the second centered moment of any contraction -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair.Edge
open scoped InnerProductSpace ComplexConjugate
open LatticeCharge (Site)
open AntiWick.Infinite (End neutral Space)
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 850000
variable {i j : Site} {L M n m : ℕ} {x : ↥neutral} {z : ℂ}

variable {A : End}

theorem contraction_residual (hA : ‖A‖ ≤ 1) (hx : ‖x‖ = 1) (hz : ‖z‖ = 1) :
    ‖A x - z • x‖ ^ 2 ≤ 2 * (1 - (conj z * ⟪x,A x⟫_ℂ).re) := by
  have ha := A.le_of_opNorm_le hA x
  rw [hx,one_mul] at ha
  rw [norm_sub_rev,norm_sub_sq (𝕜:=ℂ),norm_smul,hz,hx,inner_smul_left,RCLike.re_to_complex]
  linarith only [pow_le_one₀ (norm_nonneg _) ha (n:=2)]

theorem contraction_adjoint (hA : ‖A‖ ≤ 1) (hx : ‖x‖ = 1) (hz : ‖z‖ = 1) :
    ‖A.adjoint x - conj z • x‖ ^ 2 ≤ 2 * (1 - (conj z * ⟪x,A x⟫_ℂ).re) := by
  have ht := contraction_residual (A:=A.adjoint)
    (by rw [ContinuousLinearMap.adjoint.norm_map]; exact hA) hx
    ((RCLike.norm_conj z).trans hz)
  rw [ContinuousLinearMap.adjoint_inner_right,← inner_conj_symm,← map_mul,Complex.conj_re] at ht
  exact ht

theorem contraction_center (A : End) (z : ℂ) (hx : ‖x‖ = 1) :
    ⟪A.adjoint x - conj z • x,A x - z • x⟫_ℂ =
      ⟪x,(A^2) x⟫_ℂ - 2*z*⟪x,A x⟫_ℂ + z^2 := by
  rw [inner_sub_left,inner_smul_left,starRingEnd_self_apply,
    ContinuousLinearMap.adjoint_inner_left,map_sub,map_smul,inner_sub_right,inner_sub_right,
    inner_smul_right,inner_smul_right,inner_self_eq_norm_sq_to_K,hx,
    sq A,ContinuousLinearMap.mul_apply]
  simp only [RCLike.ofReal_one]
  ring

theorem contraction_square (hA : ‖A‖ ≤ 1) (hx : ‖x‖ = 1) (hz : ‖z‖ = 1) :
    ‖⟪x,(A^2) x⟫_ℂ - 2*z*⟪x,A x⟫_ℂ + z^2‖ ≤ 2 * (1 - (conj z * ⟪x,A x⟫_ℂ).re) := by
  rw [← contraction_center A z hx]
  refine (norm_inner_le_norm _ _).trans ?_
  linarith only [contraction_residual hA hx hz,contraction_adjoint hA hx hz,
    sq_nonneg (‖A.adjoint x - conj z • x‖ - ‖A x - z • x‖)]

theorem phase_residual (i : Site) (L : ℕ) (hx : ‖x‖ = 1) (hz : ‖z‖ = 1) :
    ‖shift i L x - z • x‖ ^ 2 ≤ 2 * (1 - (conj z * ⟪x,shift i L x⟫_ℂ).re) :=
  contraction_residual (shift_norm i L) hx hz

theorem phase_loss (i : Site) (L : ℕ) (hx : ‖x‖ = 1) (hz : ‖z‖ = 1) :
    0 ≤ 1 - (conj z * ⟪x,shift i L x⟫_ℂ).re := by
  linarith only [phase_residual i L hx hz,sq_nonneg ‖shift i L x - z • x‖]

theorem phase_square (i : Site) (L : ℕ) (hx : ‖x‖ = 1) (hz : ‖z‖ = 1) :
    ‖⟪x,(shift i L ^ 2) x⟫_ℂ - 2*z*⟪x,shift i L x⟫_ℂ + z^2‖ ≤
      2 * (1 - (conj z * ⟪x,shift i L x⟫_ℂ).re) :=
  contraction_square (shift_norm i L) hx hz

#print axioms contraction_residual
#print axioms contraction_adjoint
#print axioms contraction_center
#print axioms contraction_square
#print axioms phase_residual
#print axioms phase_loss
#print axioms phase_square

end ADM.Quantum.Osgood.Pair.Edge
