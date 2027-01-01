import GowdyCrossRicciVacuum

/-! # Riemann trace and curvature tests for the two orbit fields

The mixed component uses the Jacobian of (φ − log T, ψ), since the
area factor contributes a time derivative even for constant φ.
-/
noncomputable section
namespace ADM.Gowdy.Cross
open Finset
set_option maxHeartbeats 1150000
set_option maxRecDepth 3000

def Riem (φ ψ γ : Field) := riemann (connection φ ψ γ)

theorem torsion_free (φ ψ γ : Field) (p : ℝ × ℝ) (i j k : Four) :
    connection φ ψ γ i j k p = connection φ ψ γ i k j p := by
  unfold connection levi
  refine sum_congr rfl fun l _ => ?_
  rw [symmetric φ ψ γ l k,symmetric φ ψ γ j l,symmetric φ ψ γ j k,add_comm]

theorem ricci_trace (φ ψ γ : Field) (p : ℝ × ℝ) (i j : Four) :
    Ric φ ψ γ i j p = ∑ k, Riem φ ψ γ k i k j p := by
  unfold Ric ricci Riem riemann
  simp only [sum_add_distrib,sum_sub_distrib]
  have h : (∑ k, ∑ l, connection φ ψ γ k i j p * connection φ ψ γ l k l p) =
      ∑ k, ∑ l, connection φ ψ γ l i j p * connection φ ψ γ k k l p := by
    rw [sum_comm]
    refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
    rw [torsion_free φ ψ γ p k l k]
  rw [h]

variable {φ ψ γ : Field} (hφ : Regular φ) (hψ : Regular ψ) (hγ : Regular γ)
  (p : ℝ × ℝ) (hp : 0 < p.1)
include hφ hψ hγ hp

theorem orbit_curvature :
    Riem φ ψ γ 2 3 2 3 p = ratioZ φ γ p *
      (2 * dt φ p / p.1 - dt φ p^2 + dx φ p^2 -
        weight φ p * (dt ψ p^2 - dx ψ p^2)) / 4 := by
  simp [Riem,riemann,partialD,Fin.sum_univ_four,connection_eq hφ hψ hγ p hp,
    slots,tilt,upper,outYZ,Bt,Bx,Ct,Cx]
  ring

theorem mixed_curvature :
    Riem φ ψ γ 0 1 2 3 p = ratioZ φ γ p * (dx ψ p / p.1 - jac φ ψ p) / 2 := by
  simp [Riem,riemann,partialD,Fin.sum_univ_four,connection_eq hφ hψ hγ p hp,
    slots,tilt,upper,lower,outYY,outYZ,Bt,Bx,Ct,Cx,jac,ratioZ_eq p hp]
  ring

theorem mixed_curvature_ne_iff :
    Riem φ ψ γ 0 1 2 3 p ≠ 0 ↔ jac φ ψ p ≠ dx ψ p / p.1 := by
  rw [mixed_curvature hφ hψ hγ p hp]
  have hz : ratioZ φ γ p ≠ 0 := (div_pos (fiberZ_pos φ p) (base_pos φ γ p)).ne'
  simp [div_eq_zero_iff,hz,sub_eq_zero]
  exact ne_comm

#print axioms Riem
#print axioms torsion_free
#print axioms ricci_trace
#print axioms orbit_curvature
#print axioms mixed_curvature
#print axioms mixed_curvature_ne_iff

end ADM.Gowdy.Cross
