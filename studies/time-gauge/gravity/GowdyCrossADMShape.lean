import GowdyCrossADMBase

/-! # Trace and metric contractions in the cross-polarization coordinates

The logarithmic rates of the three diagonal coefficients and the rate
of the shear parameter specify the full symmetric metric variation.
-/
noncomputable section
namespace ADM.Gowdy.Cross.Canonical
open Real
open ArealForm (q)
set_option maxHeartbeats 1350000
set_option maxRecDepth 3000

def shape (A B C u : ℝ) : Tensor ℝ :=
  ![![A,0,0],![0,B + u^2*C,u*C],![0,u*C,C]]

def coShape (A B C u : ℝ) : Tensor ℝ :=
  ![![A⁻¹,0,0],![0,B⁻¹,-u/B],![0,-u/B,C⁻¹ + u^2/B]]

def tangent (A B C u α β ζ σ : ℝ) : Tensor ℝ :=
  ![![A*α,0,0],
    ![0,B*β + (2*u*σ*C + u^2*(C*ζ)),σ*C + u*(C*ζ)],
    ![0,σ*C + u*(C*ζ),C*ζ]]

theorem spatial_shape (L : ℝ) (φ ψ γ : Field) (p : ℝ × ℝ) :
    spatial L φ ψ γ p =
      shape (q L φ γ p 0) (q L φ γ p 1) (q L φ γ p 2) (ψ p) := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [spatial,Scale.metric,Cross.metric,yy,yz,shape,q,ArealForm.spatial,
      AxialScale.metric,Gowdy.metric,diagonal,diagonalData] <;> ring

theorem reciprocal_shape (L : ℝ) (φ ψ γ : Field) (p : ℝ × ℝ) :
    reciprocal L φ ψ γ p =
      coShape (q L φ γ p 0) (q L φ γ p 1) (q L φ γ p 2) (ψ p) := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [reciprocal,Scale.inverse,Cross.inverse,coShape,q,ArealForm.spatial,
      AxialScale.metric,Gowdy.metric,diagonal,diagonalData,div_eq_mul_inv] <;> ring

theorem shape_deriv {A B C u : ℝ → ℝ} {a α β ζ σ : ℝ}
    (hA : HasDerivAt A (A a * α) a) (hB : HasDerivAt B (B a * β) a)
    (hC : HasDerivAt C (C a * ζ) a) (hu : HasDerivAt u σ a) (i j : I) :
    HasDerivAt (fun b => shape (A b) (B b) (C b) (u b) i j)
      (tangent (A a) (B a) (C a) (u a) α β ζ σ i j) a := by
  have hb : HasDerivAt (fun b => B b + u b^2 * C b)
      (B a * β + (2*u a*σ*C a + u a^2 * (C a*ζ))) a := by
    simpa only [Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one]
      using hB.add ((hu.pow 2).mul hC)
  fin_cases i <;> fin_cases j
  · exact hA
  · exact hasDerivAt_const a (0:ℝ)
  · exact hasDerivAt_const a (0:ℝ)
  · exact hasDerivAt_const a (0:ℝ)
  · exact hb
  · exact hu.mul hC
  · exact hasDerivAt_const a (0:ℝ)
  · exact hu.mul hC
  · exact hC

theorem trace_tangent {A B C : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (u α β ζ σ : ℝ) :
    pair (coShape A B C u) (tangent A B C u α β ζ σ) = α + β + ζ := by
  simp [pair,Fin.sum_univ_three,coShape,tangent]
  field_simp
  ring

theorem pair_tangent {A B C : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (u α β ζ σ α' β' ζ' σ' : ℝ) :
    pair (both (coShape A B C u) (tangent A B C u α β ζ σ)) (tangent A B C u α' β' ζ' σ') =
      α*α' + β*β' + ζ*ζ' + 2*(C/B)*σ*σ' := by
  simp [pair,both,Fin.sum_univ_three,coShape,tangent]
  field_simp
  ring

#print axioms shape
#print axioms coShape
#print axioms tangent
#print axioms spatial_shape
#print axioms reciprocal_shape
#print axioms shape_deriv
#print axioms trace_tangent
#print axioms pair_tangent

end ADM.Gowdy.Cross.Canonical
