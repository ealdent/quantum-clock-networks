import GowdyCrossRicciRiemann
import GowdyAxialScaleBase

/-! # Vacuum with a constant positive metric scale

The physical area is computed directly from the scaled orbit determinant.
Time remains T in the chart, with area density L T.
-/
noncomputable section
namespace ADM.Gowdy.Cross.Scale
open Finset
set_option maxHeartbeats 900000
set_option maxRecDepth 2500

def metric (L : ℝ) (φ ψ γ : Field) : Tensor4 := L • Cross.metric φ ψ γ
def inverse (L : ℝ) (φ ψ γ : Field) : Tensor4 := L⁻¹ • Cross.inverse φ ψ γ
def area (L : ℝ) (φ ψ γ : Field) : Field := orbitArea (metric L φ ψ γ)

variable {L : ℝ} (hL : 0 < L) (φ ψ γ : Field) (p : ℝ × ℝ) (hp : 0 < p.1)

theorem periodic_metric (hφ : Periodic φ) (hψ : Periodic ψ) (hγ : Periodic γ)
    (i j : Four) : Periodic (metric L φ ψ γ i j) := by
  intro t ht x
  exact congrArg (L * ·) (Cross.periodic_metric φ ψ γ hφ hψ hγ i j t ht x)

include hL

theorem connection_eq :
    levi (metric L φ ψ γ) (inverse L φ ψ γ) = connection φ ψ γ :=
  AxialScale.levi_smul hL.ne' _ _

theorem ricci_eq :
    ricci (levi (metric L φ ψ γ) (inverse L φ ψ γ)) = Ric φ ψ γ :=
  congrArg ricci (connection_eq hL φ ψ γ)

theorem riemann_eq :
    riemann (levi (metric L φ ψ γ) (inverse L φ ψ γ)) = Riem φ ψ γ :=
  congrArg riemann (connection_eq hL φ ψ γ)

theorem vacuum_iff {φ ψ γ : Field} (hφ : Regular φ) (hψ : Regular ψ) (hγ : Regular γ) :
    (∀ q : ℝ × ℝ, 0 < q.1 → ∀ i j,
      ricci (levi (metric L φ ψ γ) (inverse L φ ψ γ)) i j q = 0) ↔ Equations φ ψ γ := by
  rw [ricci_eq hL]
  exact Cross.vacuum_iff hφ hψ hγ

theorem area_scale : area L φ ψ γ = L • Cross.area φ ψ γ := by
  funext q
  simp only [area,orbitArea,metric,Pi.smul_apply,smul_eq_mul,Cross.area]
  rw [mul_mul_mul_comm L _ L _,mul_mul_mul_comm L _ L _,← mul_sub,← sq,
    Real.sqrt_mul (sq_nonneg L),Real.sqrt_sq hL.le]

include hp

theorem inverse_identity (i j : Four) :
    (∑ l, inverse L φ ψ γ i l p * metric L φ ψ γ l j p) =
      if i = j then (1:ℝ) else 0 := by
  rw [← Cross.inverse_identity φ ψ γ p hp i j]
  refine sum_congr rfl fun l _ => ?_
  simp only [inverse,metric,Pi.smul_apply,smul_eq_mul]
  rw [mul_mul_mul_comm,inv_mul_cancel₀ hL.ne',one_mul]

theorem signature :
    metric L φ ψ γ 0 0 p < 0 ∧ 0 < metric L φ ψ γ 1 1 p ∧
      ∀ y z : ℝ, (y ≠ 0 ∨ z ≠ 0) →
        0 < metric L φ ψ γ 2 2 p*y^2 + 2*metric L φ ψ γ 2 3 p*y*z +
          metric L φ ψ γ 3 3 p*z^2 := by
  obtain ⟨h₀,h₁,hq⟩ := Cross.signature φ ψ γ p hp
  refine ⟨mul_neg_of_pos_of_neg hL h₀,mul_pos hL h₁,fun y z hn => ?_⟩
  simp only [metric,Pi.smul_apply,smul_eq_mul]
  exact (mul_pos hL (hq y z hn)).trans_eq (by ring)

theorem area_eq : area L φ ψ γ p = L * p.1 := by
  rw [area_scale hL,Pi.smul_apply,smul_eq_mul,Cross.area_eq φ ψ γ p hp]

theorem area_gradient :
    gradientNorm (inverse L φ ψ γ) (area L φ ψ γ) p = -L / base φ γ p := by
  rw [inverse,area_scale hL,AxialScale.gradient_smul hL.ne',Cross.area_gradient φ ψ γ p hp]
  ring

theorem area_timelike : gradientNorm (inverse L φ ψ γ) (area L φ ψ γ) p < 0 := by
  rw [area_gradient hL φ ψ γ p hp]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos hL) (base_pos φ γ p)

#print axioms metric
#print axioms inverse
#print axioms area
#print axioms periodic_metric
#print axioms connection_eq
#print axioms ricci_eq
#print axioms riemann_eq
#print axioms vacuum_iff
#print axioms area_scale
#print axioms inverse_identity
#print axioms signature
#print axioms area_eq
#print axioms area_gradient
#print axioms area_timelike

end ADM.Gowdy.Cross.Scale
