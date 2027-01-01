import GowdyCrossRicciRates

/-! # Ricci contraction in the two coordinate blocks

The correction to the base tensor is a negative rank-one form. In the
orbit directions use the coframe (dy,dz + ψ dy) to separate the two
wave residuals. All identities here hold for arbitrary regular fields.
-/
noncomputable section
namespace ADM.Gowdy.Cross
set_option maxHeartbeats 2100000
set_option maxRecDepth 3000

variable {φ ψ γ : Field} (hφ : Regular φ) (hψ : Regular ψ) (hγ : Regular γ)
  (p : ℝ × ℝ) (hp : 0 < p.1)
include hφ hψ hγ hp

theorem Ric_00 :
    Ric φ ψ γ 0 0 p = Gowdy.Ric φ γ 0 0 p - weight φ p * dt ψ p^2 / 2 := by
  rw [Ric_slots hφ hψ hγ p hp,Gowdy.Ric_slots hφ hγ p hp]
  simp [ricci,Fin.sum_univ_four,slots,Gowdy.slots,partialD,diag_tt hφ hψ p hp]
  simp only [tilt,upper,lower]
  ring

theorem Ric_01 :
    Ric φ ψ γ 0 1 p = Gowdy.Ric φ γ 0 1 p - weight φ p * dt ψ p * dx ψ p / 2 := by
  rw [Ric_slots hφ hψ hγ p hp,Gowdy.Ric_slots hφ hγ p hp]
  simp [ricci,Fin.sum_univ_four,slots,Gowdy.slots,partialD,diag_xt hφ hψ p hp]
  simp only [tilt,upper,lower]
  ring

theorem Ric_10 :
    Ric φ ψ γ 1 0 p = Gowdy.Ric φ γ 1 0 p - weight φ p * dt ψ p * dx ψ p / 2 := by
  rw [Ric_slots hφ hψ hγ p hp,Gowdy.Ric_slots hφ hγ p hp]
  simp [ricci,Fin.sum_univ_four,slots,Gowdy.slots,partialD,diag_tx hφ hψ p hp]
  simp only [tilt,upper,lower]
  ring

theorem Ric_11 :
    Ric φ ψ γ 1 1 p = Gowdy.Ric φ γ 1 1 p - weight φ p * dx ψ p^2 / 2 := by
  rw [Ric_slots hφ hψ hγ p hp,Gowdy.Ric_slots hφ hγ p hp]
  simp [ricci,Fin.sum_univ_four,slots,Gowdy.slots,partialD,diag_xx hφ hψ p hp]
  simp only [tilt,upper,lower]
  ring

theorem Ric_33 :
    Ric φ ψ γ 3 3 p = ratioZ φ γ p * first φ ψ p / 2 := by
  rw [Ric_slots hφ hψ hγ p hp]
  simp [ricci,Fin.sum_univ_four,slots,partialD,prodZ_t hφ p hp hγ,prodZ_x hφ p hp hγ,
    dt_Ct hφ p hp,dx_Cx hφ p hp]
  simp only [tilt,upper,outYZ,Bt,Bx,Ct,Cx,first,wave]
  field_simp
  ring

theorem Ric_23 :
    Ric φ ψ γ 2 3 p = ratioZ φ γ p * (ψ p * first φ ψ p + second φ ψ p) / 2 := by
  rw [Ric_slots hφ hψ hγ p hp]
  simp [ricci,Fin.sum_univ_four,slots,partialD,outYZ_t hφ hψ hγ p hp,outYZ_x hφ hψ hγ p hp]
  simp only [tilt,upper,lower,outYY,outYZ,ratioZ_eq p hp,Bt,Bx,Ct,Cx,first,second,wave]
  field_simp
  ring

theorem Ric_32 :
    Ric φ ψ γ 3 2 p = Ric φ ψ γ 2 3 p := by
  rw [Ric_slots hφ hψ hγ p hp,Ric_slots hφ hψ hγ p hp]
  simp [ricci,Fin.sum_univ_four,slots,partialD]
  ring

theorem Ric_22 :
    Ric φ ψ γ 2 2 p =
      -ratioY φ γ p * first φ ψ p / 2 +
        ratioZ φ γ p * (ψ p^2 * first φ ψ p / 2 + ψ p * second φ ψ p) := by
  rw [Ric_slots hφ hψ hγ p hp]
  simp [ricci,Fin.sum_univ_four,slots,partialD,outYY_t hφ hψ hγ p hp,outYY_x hφ hψ hγ p hp,
    prodY_t hφ p hp hγ,prodY_x hφ p hp hγ,dt_Bt hφ p hp,dx_Bx hφ p hp]
  simp only [tilt,lower,outYY,outYZ,ratioZ_eq p hp,Bt,Bx,Ct,Cx,first,second,wave]
  field_simp
  ring

#print axioms Ric_00
#print axioms Ric_01
#print axioms Ric_10
#print axioms Ric_11
#print axioms Ric_33
#print axioms Ric_23
#print axioms Ric_32
#print axioms Ric_22

end ADM.Gowdy.Cross
