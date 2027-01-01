import ConformalIntegrated
import NormalWaveShift
import ADMLinearLapse

/-! # Trace commutator of the ADM kinetic operator

The mixed commutator criterion lifts the dilation law for one
contraction to the full polynomial domain. The sign includes the
factor i used in the Heisenberg operation.
-/
noncomputable section
namespace ADM.Quantum.Conformal
open TorusSpace Wheeler
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1100000
open HJ NormalField


theorem complex_scale (r : ℝ) (A : Op Wave) : r • A = (r:ℂ) • A := by
  rw [show (r:ℂ) = r • (1:ℂ) by rw [Complex.real_smul,mul_one],smul_one_smul]

theorem gravK_smul (N : R) (r : ℝ) : gravK (r • N) = (r:ℂ) • gravK N := by
  have e := H_smul (.const 0) 0 N r
  have hp : (normal (.const 0) 0 (r • N)).U = r • (normal (.const 0) 0 N).U := by
    simp only [normal,Region.normal_U,potentialDensity,map_smul]
    rw [Algebra.smul_def,Algebra.smul_def,mul_assoc]
  rw [H_base,H_base,hp,mult_smul,smul_add] at e
  rw [← complex_scale]
  apply LinearMap.ext
  intro ψ
  have h := LinearMap.congr_fun e ψ
  rw [LinearMap.add_apply,LinearMap.add_apply] at h
  exact add_right_cancel h

private theorem kinetic_lie (N : R) (z : Q) :
    Poly.LieAt (region.calculus.value z) metricDilation.S
      (region.normal (kernel N) 0).N (region.normal (kernel ((3/2:ℝ) • N)) 0).N := by
  let n := normal (.const 0) 0 N
  let p := normal (.const 0) 0 ((3/2:ℝ) • N)
  change Poly.LieAt (region.calculus.value z) metricDilation.S n.N p.N
  intro a b
  have hr : region.calculus.value z (p.N a b) = (3/2:ℝ) * region.calculus.value z (n.N a b) := by
    rw [(p.sym z).on_atom,(n.sym z).on_atom]
    simp only [p,n,normal_A,kernel_scale,map_smul,smul_eq_mul]
  rw [hr,dilation_gamma]
  ring

theorem dilation_kinetic (N : R) : move E (gravK N) = (-3/2:ℂ) • gravK N := by
  have he : E * gravK N - gravK N * E = Complex.I • gravK ((3/2:ℝ) • N) := by
    rw [E,gravK,gravK,Calculus.DH_iff]
    intro z
    refine ⟨?_, (metricDilation.lie_iff _ _ z).mp (kinetic_lie N z)⟩
    have h0 : region.calculus.momentum z 0 = 0 := by
      rw [← momentumAt_label,map_zero,map_zero]
    rw [Region.normal_U,Region.normal_U,h0,map_zero,LinearMap.zero_apply,value_zero,neg_zero]
  rw [move,he,gravK_smul,smul_smul,Complex.I_mul_I,smul_smul,Complex.ofReal_div,
    Complex.ofReal_ofNat,Complex.ofReal_ofNat]
  congr 1
  ring

theorem volume_move (u : Interaction) (Λ : ℝ) :
    move (H u Λ 1) (mult metric.v) = (-1/2:ℂ) • E := by
  change Complex.I • (H u Λ 1 * volumeMultiplier - volumeMultiplier * H u Λ 1) = _
  rw [HV,smul_smul,← mul_div_assoc,Complex.I_mul_I]

theorem kinetic_volume : move (gravK 1) (mult metric.v) = (-1/2:ℂ) • E := by
  have h := volume_move (.const 0) 0
  rwa [H_base,add_move,wave_move,add_zero] at h

#print axioms gravK_smul
#print axioms kinetic_lie
#print axioms dilation_kinetic
#print axioms volume_move
#print axioms kinetic_volume
end ADM.Quantum.Conformal
