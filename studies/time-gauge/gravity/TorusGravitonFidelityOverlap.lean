import TorusGravitonFidelityFactor
import TorusGravitonOverlapBase

/-! # Pair fidelity as a neutral Hilbert-space expectation -/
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

theorem waveColumn_outer (i : Site) (L : ℕ) (z : ℂ) :
    waveColumn i L z * (waveColumn i L z).adjoint =
    ∑ n ∈ Finset.range L, ∑ m ∈ Finset.range L,
      (z^n * conj z^m) • restricted i n m := by
  rw [waveColumn_adjoint,waveColumn,Finset.sum_mul]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [wave_smul_mul,wave_mul_smul,restricted_mul,if_pos rfl,smul_smul]

/-- Frame effect for one site, tensored with the identity on the spectators. -/
def waveEffect (i : Site) (L : ℕ) (z : ℂ) : End :=
  waveFactor i L z * (waveFactor i L z).adjoint

theorem waveEffect_eq (i : Site) (L : ℕ) (hz : ‖z‖ ≤ 1) :
    waveEffect i L z =
    ∑ n ∈ Finset.range L, ∑ m ∈ Finset.range L,
      (((1-‖z‖^2 : ℝ):ℂ) * z^n * conj z^m) • restricted i n m := by
  rw [waveEffect,waveFactor,map_smulₛₗ,Complex.conj_ofReal,wave_smul_mul,wave_mul_smul,
    smul_smul,wave_sqrt_mul hz,waveColumn_outer]
  simp only [Finset.smul_sum,smul_smul,mul_assoc]

theorem waveEffect_expect (i : Site) (L : ℕ) (x : ↥neutral) (hz : ‖z‖ ≤ 1) :
    ⟪x,waveEffect i L z x⟫_ℂ = overlap L z (unitEntry i x.val) := by
  simp only [waveEffect_eq i L hz,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
    inner_sum,inner_smul_right,restricted_entry,overlap]

theorem waveEffect_square (i : Site) (L : ℕ) (hz : ‖z‖ ≤ 1) :
    waveEffect i L z * waveEffect i L z =
      ((1-‖z‖^(2*L) : ℝ):ℂ) • waveEffect i L z := by
  have h : waveFactor i L z * restricted i 0 0 = waveFactor i L z := by
    rw [waveFactor,wave_smul_mul,waveColumn,Finset.sum_mul]
    refine congrArg ((Real.sqrt (1-‖z‖^2):ℂ) • ·) (Finset.sum_congr rfl fun n _ => ?_)
    rw [wave_smul_mul,restricted_mul,if_pos rfl]
  rw [waveEffect,← mul_assoc,mul_assoc (waveFactor i L z),waveFactor_inner i L hz,
    wave_mul_smul,h,wave_smul_mul]

#print axioms waveColumn_outer
#print axioms waveEffect_eq
#print axioms waveEffect_expect
#print axioms waveEffect_square

end ADM.Quantum.Osgood.Pair
