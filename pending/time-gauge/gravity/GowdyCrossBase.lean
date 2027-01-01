import GowdyGeometry

/-! # Vacuum areal equations allowing both gravitational polarizations -/
noncomputable section
namespace ADM.Gowdy.Cross
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Real
variable {φ ψ γ : Field} {p : ℝ × ℝ}

/-- Orbit metric: T² exp(-φ) dy² + exp(φ) (dz+ψ dy)². -/
def weight (φ : Field) (p : ℝ × ℝ) := exp (2*φ p) / p.1^2

def first (φ ψ : Field) (p : ℝ × ℝ) :=
  wave φ p - weight φ p * (dt ψ p ^ 2 - dx ψ p ^ 2)

def second (φ ψ : Field) (p : ℝ × ℝ) :=
  wave ψ p + 2*((dt φ p - 1/p.1)*dt ψ p - dx φ p*dx ψ p)

def density (φ ψ : Field) (p : ℝ × ℝ) :=
  energy φ p + weight φ p * energy ψ p

def current (φ ψ : Field) (p : ℝ × ℝ) :=
  flux φ p + weight φ p * flux ψ p

def Equations (φ ψ γ : Field) : Prop :=
  ∀ p : ℝ × ℝ, 0 < p.1 → first φ ψ p = 0 ∧ second φ ψ p = 0 ∧
    dt γ p = density φ ψ p ∧ dx γ p = current φ ψ p

def jac (φ ψ : Field) (p : ℝ × ℝ) := dt φ p * dx ψ p - dx φ p * dt ψ p

theorem weight_pos (φ : Field) (hp : 0 < p.1) : 0 < weight φ p :=
  div_pos (exp_pos _) (sq_pos_of_pos hp)

theorem polarized (φ γ : Field) (c : ℝ) :
    Equations φ (fun _ => c) γ ↔ Reduced φ γ := by
  simp [Equations,Reduced,first,second,density,current,wave,energy,flux,dt,dx]

#print axioms weight_pos
#print axioms polarized

end ADM.Gowdy.Cross
