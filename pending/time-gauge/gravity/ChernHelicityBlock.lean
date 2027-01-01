import ChernHelicityVariation
import ChernFamilyAlgebra

/-! Arbitrary smooth transverse profiles along the first torus coordinate.
The flat response is the signed Wronskian of their first derivatives. -/
noncomputable section
namespace ADM.Quantum.Chern.Helicity
open TorusSpace Wheeler HJ ADM.Chern
open Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1800000

local notation "v₀" => region.calculus.value

variable {S : Type} [CommRing S]

def shear (x y : S) : Tensor S := ![![0,0,0], ![0,x,y], ![0,y,-x]]

theorem shear_sym (x y : S) : Sym (shear x y) := by
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

theorem shear_trace (x y : S) : pair delta (shear x y) = 0 := by
  simp [pair_delta,diag,shear,Fin.sum_univ_three]

variable [Algebra ℝ S] (C : Chart S)

def Axial (x : S) : Prop := ∀ i : I, i ≠ 0 → C.d i x = 0

variable {C} {x y : S}

theorem shear_div (hx : Axial C x) (hy : Axial C y) :
    divT C (shear x y) = 0 := by
  funext i
  fin_cases i <;> simp [shear,divT,Fin.sum_univ_three,
    hx 1 (by decide),hx 2 (by decide),hy 1 (by decide),hy 2 (by decide)]

theorem shear_rate (hx : Axial C x) (hy : Axial C y) :
    firstKind C (shear x y) =
      Family.coeff (-(half S)*C.d 0 x) (half S*C.d 0 y)
        (-(half S)*C.d 0 x) (half S*C.d 0 y) 0 := by
  funext l i j
  fin_cases l <;> fin_cases i <;> fin_cases j <;>
    simp [firstKind,shear,Family.coeff,hx 1 (by decide),hx 2 (by decide),
      hy 1 (by decide),hy 2 (by decide)]

private theorem quad_coeff (s t : S) :
    quad C (Family.coeff s t s t 0) = 4 * (t * C.d 0 s - s * C.d 0 t) := by
  simp [quad,mixed,cyc,tr,diag,Family.coeff,slice,dT,act,Fin.sum_univ_three]
  ring

theorem shear_quad (hx : Axial C x) (hy : Axial C y) :
    quad C (firstKind C (shear x y)) = C.d 0 x * C.d 0 (C.d 0 y) -
        C.d 0 y * C.d 0 (C.d 0 x) := by
  rw [shear_rate hx hy,quad_coeff]
  simp only [Derivation.leibniz,smul_eq_mul,d_half,map_neg,neg_zero,mul_zero,add_zero]
  calc
    _ = (2 * half S)^2 *
        (C.d 0 x * C.d 0 (C.d 0 y) - C.d 0 y * C.d 0 (C.d 0 x)) := by ring
    _ = _ := by rw [two_half,one_pow,one_mul]

theorem hessian_shear {x y : R} (hx : Axial chart x) (hy : Axial chart y) :
    pairing (region.hess (flat 0) label (pack (shear x y,0))) (pack (shear x y,0)) =
      2 * avg (chart.d 0 x * chart.d 0 (chart.d 0 y) -
        chart.d 0 y * chart.d 0 (chart.d 0 x)) := by
  rw [hessian_eq (shear_sym _ _),shear_quad hx hy]

#print axioms hessian_shear
end ADM.Quantum.Chern.Helicity
