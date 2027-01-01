import GowdyCrossRicciBalance

/-! # All 64 Christoffel symbols of the cross-polarized metric

B and C are the two polarized half-logarithmic rates. D is the matching
derivative of ψ. The two diagonal orbit rates gain opposite corrections.
-/
noncomputable section
namespace ADM.Gowdy.Cross
set_option maxHeartbeats 3400000
set_option maxRecDepth 3000

def tilt (φ ψ D : Field) : Field :=
  fun p => weight φ p * ψ p * D p / 2

def upper (φ D : Field) : Field :=
  fun p => weight φ p * D p / 2

def lower (φ ψ B C D : Field) : Field :=
  fun p => ψ p * (C p - B p) + (1 - weight φ p * ψ p^2) * D p / 2

def outYY (φ ψ γ B C D : Field) : Field :=
  fun p => ratioY φ γ p * B p + ratioZ φ γ p * (C p * ψ p^2 + ψ p * D p)

def outYZ (φ ψ γ C D : Field) : Field :=
  fun p => ratioZ φ γ p * (C p * ψ p + D p/2)

def slots (φ ψ γ : Field) : Connection4 :=
  ![![![At φ γ,Ax φ γ,0,0],
      ![Ax φ γ,At φ γ,0,0],
      ![0,0,outYY φ ψ γ (Bt φ) (Ct φ) (dt ψ),outYZ φ ψ γ (Ct φ) (dt ψ)],
      ![0,0,outYZ φ ψ γ (Ct φ) (dt ψ),ratioZ φ γ * Ct φ]],
    ![![Ax φ γ,At φ γ,0,0],
      ![At φ γ,Ax φ γ,0,0],
      ![0,0,-outYY φ ψ γ (Bx φ) (Cx φ) (dx ψ),-outYZ φ ψ γ (Cx φ) (dx ψ)],
      ![0,0,-outYZ φ ψ γ (Cx φ) (dx ψ),-(ratioZ φ γ * Cx φ)]],
    ![![0,0,Bt φ + tilt φ ψ (dt ψ),upper φ (dt ψ)],
      ![0,0,Bx φ + tilt φ ψ (dx ψ),upper φ (dx ψ)],
      ![Bt φ + tilt φ ψ (dt ψ),Bx φ + tilt φ ψ (dx ψ),0,0],
      ![upper φ (dt ψ),upper φ (dx ψ),0,0]],
    ![![0,0,lower φ ψ (Bt φ) (Ct φ) (dt ψ),Ct φ - tilt φ ψ (dt ψ)],
      ![0,0,lower φ ψ (Bx φ) (Cx φ) (dx ψ),Cx φ - tilt φ ψ (dx ψ)],
      ![lower φ ψ (Bt φ) (Ct φ) (dt ψ),lower φ ψ (Bx φ) (Cx φ) (dx ψ),0,0],
      ![Ct φ - tilt φ ψ (dt ψ),Cx φ - tilt φ ψ (dx ψ),0,0]]]

variable {φ ψ γ : Field} (hφ : Regular φ) (hψ : Regular ψ) (hγ : Regular γ)
  (p : ℝ × ℝ) (hp : 0 < p.1)
include hφ hψ hp

theorem yy_t :
    dt (yy φ ψ) p = 2 * Bt φ p * fiberY φ p +
      (2 * ψ p * dt ψ p * fiberZ φ p + ψ p^2 * (2 * Ct φ p * fiberZ φ p)) := by
  have h := ((fiberY_t hφ p hp).add (((hψ.t p hp).pow 2).mul (fiberZ_t hφ p hp))).deriv
  simpa only [Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one] using h

theorem yy_x :
    dx (yy φ ψ) p = 2 * Bx φ p * fiberY φ p +
      (2 * ψ p * dx ψ p * fiberZ φ p + ψ p^2 * (2 * Cx φ p * fiberZ φ p)) := by
  have h := ((fiberY_x hφ p hp).add (((hψ.x p hp).pow 2).mul (fiberZ_x hφ p hp))).deriv
  simpa only [Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one] using h

theorem yz_t :
    dt (yz φ ψ) p = dt ψ p * fiberZ φ p + ψ p * (2 * Ct φ p * fiberZ φ p) :=
  ((hψ.t p hp).mul (fiberZ_t hφ p hp)).deriv

theorem yz_x :
    dx (yz φ ψ) p = dx ψ p * fiberZ φ p + ψ p * (2 * Cx φ p * fiberZ φ p) :=
  ((hψ.x p hp).mul (fiberZ_x hφ p hp)).deriv

include hγ

theorem connection_eq (i j k : Four) :
    connection φ ψ γ i j k p = slots φ ψ γ i j k p := by
  have a : dt (base φ γ) p = 2 * At φ γ p * base φ γ p := (base_t hφ p hp hγ).deriv
  have b : dx (base φ γ) p = 2 * Ax φ γ p * base φ γ p := (base_x hφ p hp hγ).deriv
  have c : dt (fiberZ φ) p = 2 * Ct φ p * fiberZ φ p := (fiberZ_t hφ p hp).deriv
  have d : dx (fiberZ φ) p = 2 * Cx φ p * fiberZ φ p := (fiberZ_x hφ p hp).deriv
  have ha := (base_pos φ γ p).ne'
  have hy := (fiberY_pos φ p hp).ne'
  have hz := (fiberZ_pos φ p).ne'
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [connection,levi,Fin.sum_univ_four,inverse,metric,partialD,slots,a,b,c,d,
      yy_t hφ hψ p hp,yy_x hφ hψ p hp,yz_t hφ hψ p hp,yz_x hφ hψ p hp,
      tilt,upper,lower,outYY,outYZ,weight_eq,ratioY,ratioZ] <;>
    field_simp <;> ring

theorem Ric_slots (i j : Four) :
    Ric φ ψ γ i j p = ricci (slots φ ψ γ) i j p := by
  have h (a b c l : Four) : partialD l (connection φ ψ γ a b c) p =
      partialD l (slots φ ψ γ a b c) p :=
    partialD_congr (fun q hq => connection_eq hφ hψ hγ q hq a b c) p hp l
  simp only [Ric,ricci,h,connection_eq hφ hψ hγ p hp]

#print axioms tilt
#print axioms upper
#print axioms lower
#print axioms outYY
#print axioms outYZ
#print axioms slots
#print axioms yy_t
#print axioms yy_x
#print axioms yz_t
#print axioms yz_x
#print axioms connection_eq
#print axioms Ric_slots

end ADM.Gowdy.Cross
