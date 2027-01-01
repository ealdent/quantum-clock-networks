import GowdyCrossRicciRiemann

/-! # A constant frame in the two Killing directions

The columns of the change of frame are (a,b) and (c,d).
The mixed entry and its two derivatives are tested in this same frame. -/

noncomputable section
namespace ADM.Gowdy.Cross
open Filter
open scoped Topology
set_option maxHeartbeats 850000
set_option maxRecDepth 2800

variable {φ ψ γ : Field} {p : ℝ × ℝ} {a b c d : ℝ}

/-- The mixed entry in the transformed orbit metric. -/
def orbitCross (φ ψ : Field) (a b c d : ℝ) : Field := fun p =>
  a*c*fiberY φ p + fiberZ φ p * (b + a*ψ p) * (d + c*ψ p)

theorem orbitCross_eq (φ ψ : Field) (a b c d : ℝ) (p : ℝ × ℝ) :
    orbitCross φ ψ a b c d p =
      a*c*p.1^2*Real.exp (-φ p) + Real.exp (φ p)*(b+a*ψ p)*(d+c*ψ p) := by
  rw [orbitCross,fiberY,fiberZ,← mul_assoc]

theorem orbitCross_metric (φ ψ γ : Field) (a b c d : ℝ) (p : ℝ × ℝ) :
    orbitCross φ ψ a b c d p =
      a*c*metric φ ψ γ 2 2 p + a*d*metric φ ψ γ 2 3 p +
        b*c*metric φ ψ γ 3 2 p + b*d*metric φ ψ γ 3 3 p := by
  change _ = a*c*(fiberY φ p + ψ p^2*fiberZ φ p) + a*d*(ψ p*fiberZ φ p) +
    b*c*(ψ p*fiberZ φ p) + b*d*fiberZ φ p
  unfold orbitCross
  ring

/-- One constant real basis diagonalizes the metric and both of its
coordinate derivatives at the indicated point. -/
def DiagonalJet (φ ψ : Field) (p : ℝ × ℝ) : Prop :=
  ∃ a b c d : ℝ, a*d-b*c ≠ 0 ∧ orbitCross φ ψ a b c d p = 0 ∧
    dt (orbitCross φ ψ a b c d) p = 0 ∧ dx (orbitCross φ ψ a b c d) p = 0

variable (hφ : Regular φ) (hψ : Regular ψ) (p : ℝ × ℝ) (hp : 0 < p.1)
include hφ hψ hp

theorem orbitCross_t (a b c d : ℝ) :
    dt (orbitCross φ ψ a b c d) p =
      2 * Bt φ p * orbitCross φ ψ a b c d p + fiberZ φ p *
        (2*(b+a*ψ p)*(d+c*ψ p)*(dt φ p - 1/p.1) +
          (a*(d+c*ψ p)+c*(b+a*ψ p))*dt ψ p) := by
  have ht := (((fiberY_t hφ p hp).const_mul (a*c)).add
    (((fiberZ_t hφ p hp).mul (((hψ.t p hp).const_mul a).const_add b)).mul
      (((hψ.t p hp).const_mul c).const_add d))).deriv
  refine ht.trans ?_
  simp only [orbitCross,Bt,Ct,Pi.mul_apply]
  ring

theorem orbitCross_x (a b c d : ℝ) :
    dx (orbitCross φ ψ a b c d) p =
      2 * Bx φ p * orbitCross φ ψ a b c d p + fiberZ φ p *
        (2*(b+a*ψ p)*(d+c*ψ p)*dx φ p +
          (a*(d+c*ψ p)+c*(b+a*ψ p))*dx ψ p) := by
  have hx := (((fiberY_x hφ p hp).const_mul (a*c)).add
    (((fiberZ_x hφ p hp).mul (((hψ.x p hp).const_mul a).const_add b)).mul
      (((hψ.x p hp).const_mul c).const_add d))).deriv
  refine hx.trans ?_
  simp only [orbitCross,Bx,Cx,Pi.mul_apply]
  ring

#print axioms orbitCross
#print axioms orbitCross_eq
#print axioms orbitCross_metric
#print axioms DiagonalJet
#print axioms orbitCross_t
#print axioms orbitCross_x

end ADM.Gowdy.Cross
