import GowdyGeometryFields

/-!
# Compatibility of the two first-order constraints

The two identities hold off shell. They exhibit which consequences
require the wave equation and which only require commuting partials.
-/

noncomputable section
namespace ADM.Gowdy
open Filter
open scoped Topology
set_option maxHeartbeats 600000

variable {φ γ : Field} (hφ : Regular φ) (p : ℝ × ℝ) (hp : 0 < p.1)
include hφ hp

theorem energy_flux :
    dt (energy φ) p - dx (flux φ) p =
      (dx φ p ^ 2 - dt φ p ^ 2)/2 + p.1 * dt φ p * wave φ p := by
  have ht := (((hasDerivAt_id' p.1).div_const 2).mul
    (((hφ.tt p hp).pow 2).add ((hφ.tx p hp).pow 2))).deriv
  have hx := (((hφ.xt p hp).const_mul p.1).mul (hφ.xx p hp)).deriv
  change deriv (fun s => s/2 * (dt φ (s,p.2)^2 + dx φ (s,p.2)^2)) p.1 -
    deriv (fun y => p.1 * dt φ (p.1,y) * dx φ (p.1,y)) p.2 =
    (dx φ p ^ 2 - dt φ p ^ 2)/2 + p.1 * dt φ p * wave φ p
  erw [ht, hx]
  rw [hφ.mixed p hp, wave]
  simp only [Pi.add_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp
  ring

theorem flux_energy :
    dt (flux φ) p - dx (energy φ) p = p.1 * dx φ p * wave φ p := by
  have ht := (((hasDerivAt_id' p.1).mul (hφ.tt p hp)).mul (hφ.tx p hp)).deriv
  have hx := ((((hφ.xt p hp).pow 2).add ((hφ.xx p hp).pow 2)).const_mul (p.1/2)).deriv
  change deriv (fun s => s * dt φ (s,p.2) * dx φ (s,p.2)) p.1 -
    deriv (fun y => p.1/2 * (dt φ (p.1,y)^2 + dx φ (p.1,y)^2)) p.2 =
    p.1 * dx φ p * wave φ p
  erw [ht, hx]
  rw [hφ.mixed p hp, wave]
  simp only [Pi.mul_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp
  ring

theorem Reduced.secondary_eq (h : Reduced φ γ) : secondary φ γ p = 0 := by
  have ht := dt_congr (f := dt γ) (g := energy φ) (fun q hq => (h q hq).2.1) p hp
  have hx := dx_congr (f := dx γ) (g := flux φ) (fun q hq => (h q hq).2.2) p hp
  rw [secondary, ht, hx, energy_flux hφ p hp, (h p hp).1, mul_zero, add_zero, sub_self]

#print axioms energy_flux
#print axioms flux_energy
#print axioms Reduced.secondary_eq

end ADM.Gowdy
