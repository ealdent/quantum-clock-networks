import DeSitterTriadBase

/-! # One cosine oscillator in the circular charge basis -/
noncomputable section
namespace ADM.Quantum.HJ.Flow.DeSitter.Torus
open ADM.Gowdy
open ADM.Gowdy.UV (Step)
open Real Filter TorusSpace
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
open Operator.Spectrum
open Operator.Spectrum.Occupation (Pattern vector word)

namespace Triad
open Operator

def cosine := Ladder.axis (0,1)
def sine := Ladder.axis (1,0)

theorem cosine_unit : ‖cosine‖ = 1 := Ladder.axis_orthonormal.1 _

theorem vacuum_axis : Weyl.vacuum₂ = Ladder.axis (0,0) := by
  simp [Ladder.axis,Ladder.basis_zero,Weyl.vacuum₂]

theorem perpendicular : ⟪cosine,Weyl.vacuum₂⟫_ℂ = 0 := by
  rw [cosine,vacuum_axis]
  exact Ladder.axis_orthonormal.2 (by decide : (0,1) ≠ ((0,0) : ℕ × ℕ))

theorem sine_cosine : ⟪sine,cosine⟫_ℂ = 0 :=
  Ladder.axis_orthonormal.2 (by decide : (1,0) ≠ ((0,1) : ℕ × ℕ))

theorem cosine_inner : ⟪cosine,cosine⟫_ℂ = 1 := by
  rw [inner_self_eq_norm_sq_to_K,cosine_unit]
  simp

theorem cosine_coherent (z : Weyl.Label) :
    ⟪cosine,Weyl.coherent z⟫_ℂ =
      ((Ladder.factor 1:ℂ) * sndZ z) * ⟪Weyl.vacuum₂,Weyl.coherent z⟫_ℂ := by
  simp only [cosine,Ladder.axis,Weyl.vacuum₂,Weyl.coherent,Weyl.inner_ket₂,
    Ladder.basis_overlap,sndZ,Ladder.factor_zero,Complex.ofReal_one,pow_zero,pow_one]
  ring

theorem sine_coherent (z : Weyl.Label) :
    ⟪sine,Weyl.coherent z⟫_ℂ =
      ((Ladder.factor 1:ℂ) * fstZ z) * ⟪Weyl.vacuum₂,Weyl.coherent z⟫_ℂ := by
  simp only [sine,Ladder.axis,Weyl.vacuum₂,Weyl.coherent,Weyl.inner_ket₂,
    Ladder.basis_overlap,fstZ,Ladder.factor_zero,Complex.ofReal_one,pow_zero,pow_one]
  ring

theorem plus_eq : Circular.state (1,0) =
    (Circular.a:ℂ) • (sine - Complex.I • cosine) := by
  apply Circular.coherent_ext
  intro z
  rw [Circular.coefficient,inner_smul_left,inner_sub_left,inner_smul_left,
    cosine_coherent,sine_coherent,Circular.first,Ladder.factor_zero,
    Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_one,pow_zero,pow_one]
  ring

theorem minus_eq : Circular.state (0,1) =
    (Circular.a:ℂ) • (sine + Complex.I • cosine) := by
  apply Circular.coherent_ext
  intro z
  rw [Circular.coefficient,inner_smul_left,inner_add_left,inner_smul_left,
    cosine_coherent,sine_coherent,Circular.second,Ladder.factor_zero,
    Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_one,pow_zero,pow_one]
  ring

theorem plus_overlap : ⟪Circular.state (1,0),cosine⟫_ℂ = (Circular.a:ℂ) * Complex.I := by
  rw [plus_eq,inner_smul_left,inner_sub_left,inner_smul_left,Complex.conj_ofReal,
    Complex.conj_I,sine_cosine,cosine_inner]
  ring

theorem minus_overlap : ⟪Circular.state (0,1),cosine⟫_ℂ = -(Circular.a:ℂ) * Complex.I := by
  rw [minus_eq,inner_smul_left,inner_add_left,inner_smul_left,Complex.conj_ofReal,
    Complex.conj_I,sine_cosine,cosine_inner]
  ring

theorem circular_norm :
    ‖((Circular.a:ℂ) * Complex.I) * ((Circular.a:ℂ) * Complex.I) *
      (-(Circular.a:ℂ) * Complex.I)‖ = 1 / √8 := by
  have h : 0 < Circular.a := Real.sqrt_pos.mpr (by norm_num)
  simp only [norm_mul,norm_neg,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h,mul_one]
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [div_pow,Real.sq_sqrt (by norm_num),mul_pow,mul_pow]
  have he : Circular.a ^ 2 = 1/2 := by linarith [Circular.a_sq]
  rw [he]
  norm_num

#print axioms plus_eq
#print axioms minus_eq
#print axioms plus_overlap
#print axioms minus_overlap
#print axioms circular_norm
end Triad

end ADM.Quantum.HJ.Flow.DeSitter.Torus
