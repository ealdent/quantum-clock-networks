import GowdyVolumeUVGeoLaw

/-! # A single smooth yes or no test for log volume in natural units -/
noncomputable section
namespace ADM.Gowdy.VolumeUV.GeometryTest
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open History (Kin shift shift_ae)
open ArealFourier (fourier tensor tensor_norm tensor_ae)
open ArealWindow (law)
open MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
open Weyl (vacuum prefactor)
open Product (Op)

def weight (t : ℝ) : ℝ := prefactor 1 ^ 2 / 2 * Real.exp (-t^2/4)

def shape (k : ℝ) : ℝ := prefactor 1 * Real.exp (-k^2/2)

def accept {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (x : Kin E) : ℝ := ∫ q : ℝ, Real.exp (-q^2) ∂(law (fourier x))

def loss (x : Weyl.H) (k l : ℝ) : ℝ := shape k * shape l - (conj (x k) * x l).re

theorem shape_ae : ∀ᵐ k : ℝ, vacuum k = (shape k:ℂ) := by
  filter_upwards [Weyl.gaussian_ae 1 0 zero_lt_one] with k hk
  simpa [Weyl.vacuum,Weyl.shape,shape] using hk

theorem shape_pos (k : ℝ) : 0 < shape k :=
  mul_pos (Weyl.prefactor_pos zero_lt_one) (Real.exp_pos _)

#print axioms shape_ae
#print axioms shape_pos

end ADM.Gowdy.VolumeUV.GeometryTest
