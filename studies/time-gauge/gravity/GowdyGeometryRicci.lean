import GowdyGeometryConnection
import GowdyGeometryRates

/-!
# Ricci tensor of the polarized Gowdy ansatz

This identity is off shell. No wave equation, constraint or identity
between the two fields is assumed. Each entry is obtained by expanding
the coordinate Ricci contraction of the actual Levi-Civita connection.
-/

noncomputable section
namespace ADM.Gowdy
set_option maxHeartbeats 2800000
set_option maxRecDepth 2500

def components (φ γ : Field) (p : ℝ × ℝ) : Four → Four → ℝ :=
  let H := (dt γ p - energy φ p) / (2*p.1)
  let M := (dx γ p - flux φ p) / (2*p.1)
  let D := (wave φ p - secondary φ γ p) / 2
  ![![H + D, M, 0, 0],
    ![M, H - D, 0, 0],
    ![0, 0, -ratioY φ γ p * wave φ p / 2, 0],
    ![0, 0, 0, ratioZ φ γ p * wave φ p / 2]]

variable {φ γ : Field} (hφ : Regular φ) (hγ : Regular γ) (p : ℝ × ℝ) (hp : 0 < p.1)
include hφ hγ hp

theorem Ric_eq (i j : Four) :
    Ric φ γ i j p = components φ γ p i j := by
  rw [Ric_slots hφ hγ p hp]
  fin_cases i <;> fin_cases j <;>
    simp [ricci, Fin.sum_univ_four, slots, partialD, components,
      prodY_t hφ p hp hγ, prodY_x hφ p hp hγ, prodZ_t hφ p hp hγ, prodZ_x hφ p hp hγ,
      dt_At hφ p hp hγ, dt_Ax hφ p hp hγ, dx_At hφ p hp hγ, dx_Ax hφ p hp hγ,
      dt_Bt hφ p hp, dt_Bx hφ p hp, dx_Bt hφ p hp, dx_Bx hφ p hp,
      dt_Ct hφ p hp, dt_Cx hφ p hp, dx_Ct hφ p hp, dx_Cx hφ p hp,
      hφ.mixed p hp, hγ.mixed p hp] <;>
    simp only [At, Ax, Bt, Bx, Ct, Cx, energy, flux, wave, secondary] <;>
    field_simp <;> ring

#print axioms Ric_eq

end ADM.Gowdy
