import GowdyCrossBase

/-! # Unpolarized Gowdy metric on the positive areal half-plane

Coordinate order is (T,x,y,z). The two Killing directions have metric
T² exp(−φ) dy² + exp(φ) (dz + ψ dy)². Periodicity is a separate hypothesis.
-/
noncomputable section
namespace ADM.Gowdy.Cross
open Finset
set_option maxHeartbeats 950000
set_option maxRecDepth 2500

def yy (φ ψ : Field) : Field := fun p => fiberY φ p + ψ p^2 * fiberZ φ p
def yz (φ ψ : Field) : Field := fun p => ψ p * fiberZ φ p

def metric (φ ψ γ : Field) : Tensor4 :=
  ![![-base φ γ,0,0,0],
    ![0,base φ γ,0,0],
    ![0,0,yy φ ψ,yz φ ψ],
    ![0,0,yz φ ψ,fiberZ φ]]

def inverse (φ ψ γ : Field) : Tensor4 :=
  ![![fun p => -(base φ γ p)⁻¹,0,0,0],
    ![0,fun p => (base φ γ p)⁻¹,0,0],
    ![0,0,fun p => (fiberY φ p)⁻¹,fun p => -ψ p / fiberY φ p],
    ![0,0,fun p => -ψ p / fiberY φ p,fun p => (fiberZ φ p)⁻¹ + ψ p^2 / fiberY φ p]]

def connection (φ ψ γ : Field) : Connection4 := levi (metric φ ψ γ) (inverse φ ψ γ)
def Ric (φ ψ γ : Field) : Tensor4 := ricci (connection φ ψ γ)
def Vacuum (φ ψ γ : Field) : Prop :=
  ∀ p : ℝ × ℝ, 0 < p.1 → ∀ i j, Ric φ ψ γ i j p = 0

def orbitArea (g : Tensor4) : Field := fun p =>
  Real.sqrt (g 2 2 p * g 3 3 p - g 2 3 p * g 3 2 p)

def area (φ ψ γ : Field) : Field := orbitArea (metric φ ψ γ)

variable (φ ψ γ : Field) (p : ℝ × ℝ) (hp : 0 < p.1)

theorem symmetric (i j : Four) : metric φ ψ γ i j = metric φ ψ γ j i := by
  fin_cases i <;> fin_cases j <;> rfl

theorem metric_zero : metric φ 0 γ = Gowdy.metric φ γ := by
  funext i j p
  fin_cases i <;> fin_cases j <;>
    simp [metric,Gowdy.metric,diagonal,diagonalData,yy,yz]

theorem orbit_det :
    metric φ ψ γ 2 2 p * metric φ ψ γ 3 3 p -
    metric φ ψ γ 2 3 p * metric φ ψ γ 3 2 p = p.1^2 := by
  change (fiberY φ p + ψ p^2 * fiberZ φ p)*fiberZ φ p -
    ψ p * fiberZ φ p * (ψ p * fiberZ φ p) = _
  calc
    _ = fiberY φ p * fiberZ φ p := by ring
    _ = _ := by
      rw [fiberY,fiberZ,mul_assoc,← Real.exp_add,neg_add_cancel,Real.exp_zero,mul_one]

theorem orbit_form (y z : ℝ) :
    metric φ ψ γ 2 2 p*y^2 + 2*metric φ ψ γ 2 3 p*y*z + metric φ ψ γ 3 3 p*z^2 =
      fiberY φ p*y^2 + fiberZ φ p*(z + ψ p*y)^2 := by
  change (fiberY φ p + ψ p^2 * fiberZ φ p)*y^2 + 2*(ψ p * fiberZ φ p)*y*z +
    fiberZ φ p*z^2 = _
  ring

include hp

theorem orbit_positive (y z : ℝ) (hn : y ≠ 0 ∨ z ≠ 0) :
    0 < metric φ ψ γ 2 2 p*y^2 + 2*metric φ ψ γ 2 3 p*y*z + metric φ ψ γ 3 3 p*z^2 := by
  rw [orbit_form]
  have hY := fiberY_pos φ p hp
  have hZ := fiberZ_pos φ p
  by_cases h : y = 0
  · rw [h,mul_zero,add_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_add]
    exact mul_pos hZ (sq_pos_of_ne_zero (hn.resolve_left (not_not.mpr h)))
  · exact add_pos_of_pos_of_nonneg (mul_pos hY (sq_pos_of_ne_zero h))
      (mul_nonneg hZ.le (sq_nonneg _))

theorem signature :
    metric φ ψ γ 0 0 p < 0 ∧ 0 < metric φ ψ γ 1 1 p ∧
      ∀ y z : ℝ, (y ≠ 0 ∨ z ≠ 0) →
        0 < metric φ ψ γ 2 2 p*y^2 + 2*metric φ ψ γ 2 3 p*y*z + metric φ ψ γ 3 3 p*z^2 :=
  ⟨neg_neg_of_pos (base_pos φ γ p),base_pos φ γ p,orbit_positive φ ψ γ p hp⟩

theorem inverse_identity (i j : Four) :
    (∑ l, inverse φ ψ γ i l p * metric φ ψ γ l j p) = if i = j then (1:ℝ) else 0 := by
  have ha := (base_pos φ γ p).ne'
  have hy := (fiberY_pos φ p hp).ne'
  have hz := (fiberZ_pos φ p).ne'
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_four,inverse,metric,yy,yz,ha] <;>
    field_simp <;> ring

theorem area_eq : area φ ψ γ p = p.1 := by
  rw [area,orbitArea,orbit_det,Real.sqrt_sq hp.le]

theorem area_gradient :
    gradientNorm (inverse φ ψ γ) (area φ ψ γ) p = -(base φ γ p)⁻¹ := by
  have ht : dt (area φ ψ γ) p = 1 := (dt_congr (g := Prod.fst) (area_eq φ ψ γ) p hp).trans
    (hasDerivAt_id' p.1).deriv
  have hx : dx (area φ ψ γ) p = 0 := (dx_congr (g := Prod.fst) (area_eq φ ψ γ) p hp).trans
    (hasDerivAt_const p.2 p.1).deriv
  simp [gradientNorm,Fin.sum_univ_four,partialD,ht,hx,inverse]

theorem area_timelike : gradientNorm (inverse φ ψ γ) (area φ ψ γ) p < 0 := by
  rw [area_gradient φ ψ γ p hp]
  exact neg_neg_of_pos (inv_pos.mpr (base_pos φ γ p))

omit hp in
theorem periodic_metric (hφ : Periodic φ) (hψ : Periodic ψ) (hγ : Periodic γ)
    (i j : Four) : Periodic (metric φ ψ γ i j) := by
  intro t ht x
  fin_cases i <;> fin_cases j <;>
    simp [metric,base,fiberY,fiberZ,yy,yz,hφ t ht x,hψ t ht x,hγ t ht x]

#print axioms yy
#print axioms yz
#print axioms metric
#print axioms inverse
#print axioms connection
#print axioms Ric
#print axioms Vacuum
#print axioms orbitArea
#print axioms area
#print axioms symmetric
#print axioms metric_zero
#print axioms orbit_det
#print axioms orbit_form
#print axioms orbit_positive
#print axioms signature
#print axioms inverse_identity
#print axioms area_eq
#print axioms area_gradient
#print axioms area_timelike
#print axioms periodic_metric

end ADM.Gowdy.Cross
