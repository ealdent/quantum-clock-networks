import GowdyCrossADMBridge

/-! # The area Hamiltonian and spatial translation density

Q and P retain the oscillator normalization of the first polarization.
The second canonical pair is (ψ,M), with no scaling of the coordinate.
-/
noncomputable section
namespace ADM.Gowdy.Cross.Canonical
open Real
open ArealCanonical (Q P)
open ArealForm (u)
set_option maxHeartbeats 1060000
set_option maxRecDepth 3000

def M (ε L : ℝ) (φ ψ : Field) (p : ℝ × ℝ) := ε * L * v φ ψ p

def logMomentum (ε L γ φ u : ℝ) := ε * L * (γ + u - 2 + φ^2 / 4)

def motion (L R q m : ℝ) := R * exp (-(2 * (q / √R))) * m^2 / (2 * L^3)
def gradient (L R q w : ℝ) := L * exp (2 * (q / √R)) * w^2 / (2 * R)

def energy (L R q p a m w : ℝ) :=
  ArealCanonical.energy L R q p a + motion L R q m + gradient L R q w

def flux (p a m w : ℝ) := p * a + m * w

variable {L R ε : ℝ} {z : ℝ × ℝ}

theorem q_cancel (hR : 0 < R) (q : ℝ) : Q R q / √R = q :=
  mul_div_cancel_left₀ _ (sqrt_pos.mpr hR).ne'

theorem motion_eq (hε : ε^2 = 1) (hL : 0 < L) (hz : 0 < z.1) (φ ψ : Field) :
    motion L (L*z.1) (Q (L*z.1) (φ z)) (M ε L φ ψ z) =
      weight φ z * (z.1 / 2 * dt ψ z ^ 2) := by
  rw [motion,q_cancel (mul_pos hL hz),exp_neg,M,v,weight]
  simp only [mul_pow,hε,one_mul]
  have he := exp_pos (2 * φ z)
  field_simp

theorem gradient_eq (hL : 0 < L) (hz : 0 < z.1) (φ ψ : Field) :
    gradient L (L*z.1) (Q (L*z.1) (φ z)) (dx ψ z) =
      weight φ z * (z.1 / 2 * dx ψ z ^ 2) := by
  rw [gradient,q_cancel (mul_pos hL hz),weight]
  field_simp

theorem waves_eq (hε : ε^2 = 1) (hL : 0 < L) (hz : 0 < z.1) (φ ψ : Field) :
    motion L (L*z.1) (Q (L*z.1) (φ z)) (M ε L φ ψ z) +
      gradient L (L*z.1) (Q (L*z.1) (φ z)) (dx ψ z) =
        weight φ z * Gowdy.energy ψ z := by
  rw [motion_eq hε hL hz,gradient_eq hL hz,Gowdy.energy]
  ring

theorem energy_eq (hε : ε^2 = 1) (hL : 0 < L) (hz : 0 < z.1) (φ ψ : Field) :
    energy L (L*z.1) (Q (L*z.1) (φ z)) (P ε L (L*z.1) (φ z) (u φ z))
      (Q (L*z.1) (dx φ z)) (M ε L φ ψ z) (dx ψ z) =
        density φ ψ z + L * φ z * (u φ z + φ z/2) / (2*(L*z.1)) := by
  rw [energy,add_assoc,waves_eq hε hL hz,ArealCanonical.energy_eq hε hL (mul_pos hL hz),
    density,ArealCanonical.E,mul_div_cancel_left₀ _ hL.ne',u,Gowdy.energy,Gowdy.energy]
  field_simp
  ring

theorem flux_eq (ε : ℝ) (hL : 0 < L) (hz : 0 < z.1) (φ ψ : Field) :
    flux (P ε L (L*z.1) (φ z) (u φ z)) (Q (L*z.1) (dx φ z)) (M ε L φ ψ z) (dx ψ z) =
      ε * L * (current φ ψ z + φ z * dx φ z / 2) := by
  rw [flux,P,Q,M,v,u,current,Gowdy.flux,Gowdy.flux,weight]
  have hs := sqrt_pos.mpr (mul_pos hL hz)
  field_simp
  ring

#print axioms M
#print axioms logMomentum
#print axioms motion
#print axioms gradient
#print axioms energy
#print axioms flux
#print axioms q_cancel
#print axioms motion_eq
#print axioms gradient_eq
#print axioms waves_eq
#print axioms energy_eq
#print axioms flux_eq

end ADM.Gowdy.Cross.Canonical
