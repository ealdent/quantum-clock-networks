import Formal.ClockQuadratureTransition

/-!
A balanced superposition of two distinct basis states,
with an adjustable relative phase, defines a sharp binary
detector. Its matrix is a single normalized outer product.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Quadrature
open Readout Resonance Register Offset Apparatus Grouped

open EnergyShell BinaryStates Selection Witness ClockTrials
open scoped ComplexConjugate
variable {X Y Z I : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype I]
variable {A : X → ℝ} {B : Y → ℝ} {ρ : Mat (X × Y)}
variable {i j : X × Y} {s t g a b ε : ℝ} {z : ℂ} {f : Bool}

def superpose (x y : Z) (c : ℂ) := Meter.ket x + c • Meter.ket y
def probe (x y : Z) (c : ℂ) := (↑(Real.sqrt 2):ℂ)⁻¹ • superpose x y c
def yes (x y : Z) (c : ℂ) := Selection.outer (probe x y c)

theorem outer_matrix [DecidableEq Z] (v : Z → ℂ) : LinearMap.toMatrix' (Selection.outer v) = ray v := by
  ext i j
  simp [LinearMap.toMatrix'_apply,outer_apply,dot,ray,Matrix.vecMulVec_apply,mul_comm]

theorem bra (x y : Z) (c : ℂ) (v : Z → ℂ) :
    dot (superpose x y c) v = v x + conj c * v y := by
  rw [dot,superpose]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,map_add,map_mul,add_mul,
    mul_assoc,sum_add_distrib,← mul_sum]
  simp [Meter.ket]

theorem coefficient :
    conj (↑(Real.sqrt 2):ℂ)⁻¹ * (↑(Real.sqrt 2):ℂ)⁻¹ = 1/2 := by
  rw [← Complex.normSq_eq_conj_mul_self,map_inv₀,Complex.normSq_ofReal,← sq,
    Real.sq_sqrt (by norm_num)]
  simp

theorem balanced {x y : Z} {c : ℂ} (d : x ≠ y) (e : ‖c‖ = 1) :
    dot (probe x y c) (probe x y c) = 1 := by
  rw [probe,dot_scale_l,dot_scale_r,← mul_assoc,coefficient,bra]
  have b : conj c * c = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,e,one_pow,Complex.ofReal_one]
  simp [superpose,Meter.ket,d,Ne.symm d,b]
  norm_num

theorem sharp {x y : Z} {c : ℂ} (d : x ≠ y) (e : ‖c‖ = 1) : Storage.Sharp (yes x y c) := by
  refine ⟨outer_sym _,fun v => ?_⟩
  rw [yes,outer_apply,outer_apply,dot_scale_r,balanced d e,mul_one]

end ClockNetwork.Quadrature
