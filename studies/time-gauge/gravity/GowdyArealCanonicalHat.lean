import GowdyArealCanonicalWave

/-!
# Length-dependent rescaling to a unit kinetic coefficient

The canonical pair is rescaled by opposite powers of √L. When L varies,
the coefficient of its variation also changes.
-/
noncomputable section
namespace ADM.Gowdy.ArealCanonical
open Real
set_option maxHeartbeats 880000
set_option maxRecDepth 2600

variable {ε L r : ℝ}

def Qhat (L r φ : ℝ) := √L * Q r φ

def Phat (ε L r φ u : ℝ) := P ε L r φ u / √L

def energyHat (L r q p qx : ℝ) := (p^2 + qx^2/L^2 + q^2/(4*r^2))/2

def positionHat (L : ℝ) (φ : Field) : Field := fun z => √L * position L φ z

def momentumHat (ε L : ℝ) (φ : Field) : Field := fun z => momentum ε L φ z / √L

theorem Qhat_eq (hL : 0 < L) (r φ : ℝ) :
    Qhat L r φ = √(L*r) * φ := by
  rw [Qhat,Q,Real.sqrt_mul hL.le,mul_assoc]

theorem Phat_eq (hL : 0 < L) (hr : 0 < r) (ε φ u : ℝ) :
    Phat ε L r φ u = ε * √(L/r) * (u + φ/2) := by
  have hs := Real.sqrt_pos.mpr hL
  have ht := Real.sqrt_pos.mpr hr
  rw [Phat,P,Real.sqrt_div hL.le]
  field_simp
  rw [Real.sq_sqrt hL.le]
  ring

theorem energyHat_eq (hL : 0 < L) (hr : 0 < r) (q p qx : ℝ) :
    energyHat L r (√L*q) (p/√L) (√L*qx) = energy L r q p qx := by
  simp only [energyHat,energy,mul_pow,div_pow,Real.sq_sqrt hL.le]
  field_simp

private theorem Phat_dQhat (hL : 0 < L) (hr : 0 < r) (ε φ u dL dQ : ℝ) :
    Phat ε L r φ u * (dL/(2*√L)*Q r φ + √L*dQ) =
      P ε L r φ u * dQ + ε*φ*(u+φ/2)/2*dL := by
  have hs := Real.sqrt_pos.mpr hL
  have ht := Real.sqrt_pos.mpr hr
  unfold Phat P Q
  field_simp
  rw [Real.sq_sqrt hL.le]
  ring

section Paths
variable {L r φ : ℝ → ℝ} {τ dL dr dφ : ℝ}

theorem Qhat_hasDerivAt (hL : 0 < L τ) (hr : 0 < r τ) (hl : HasDerivAt L dL τ)
    (ha : HasDerivAt r dr τ) (hf : HasDerivAt φ dφ τ) :
    HasDerivAt (fun t => Qhat (L t) (r t) (φ t))
      (dL/(2*√(L τ))*Q (r τ) (φ τ) + √(L τ)*deriv (fun t => Q (r t) (φ t)) τ) τ :=
  (hl.sqrt hL.ne').mul (Q_hasDerivAt hr ha hf).differentiableAt.hasDerivAt

theorem one_form_hat (hε : ε^2 = 1) (hL : 0 < L τ) (hr : 0 < r τ)
    (hl : HasDerivAt L dL τ) (ha : HasDerivAt r dr τ) (hf : HasDerivAt φ dφ τ)
    (γ u w : ℝ) :
    ε*L τ*u*dφ + ε*(γ+u-2)*dL - ε*E (L τ) (r τ) u w*dr +
      ε*deriv (fun t => boundary (L t) (φ t)) τ =
    Phat ε (L τ) (r τ) (φ τ) u * deriv (fun t => Qhat (L t) (r t) (φ t)) τ +
      ε*(γ+u-2-u*φ τ/2)*dL -
      ε*energyHat (L τ) (r τ) (Qhat (L τ) (r τ) (φ τ))
        (Phat ε (L τ) (r τ) (φ τ) u) (Qhat (L τ) (r τ) w)*dr := by
  rw [one_form hε hL hr hl ha hf,(Qhat_hasDerivAt hL hr hl ha hf).deriv,Phat_dQhat hL hr]
  simp only [Qhat,Phat,energyHat_eq hL hr]
  ring

end Paths

variable {φ : Field}

theorem positionHat_dxx (hL : 0 < L) (hr : 0 < r) (hf : Regular φ) (x : ℝ) :
    dx (dx (positionHat L φ)) (r,x) = √L * dx (dx (position L φ)) (r,x) := by
  have hd (y : ℝ) : dx (positionHat L φ) (r,y) = √L * Q r (dx φ (r/L,y)) :=
    (((hf.x (r/L,y) (div_pos hr hL)).const_mul (√r)).const_mul (√L)).deriv
  change deriv (fun y => dx (positionHat L φ) (r,y)) x = _
  rw [funext hd,position_dxx hL hr hf]
  exact (((hf.xx (r/L,x) (div_pos hr hL)).const_mul (√r)).const_mul (√L)).deriv

theorem positionHat_r (hε : ε^2 = 1) (hL : 0 < L) (hr : 0 < r) (hf : Regular φ) (x : ℝ) :
    HasDerivAt (fun a => positionHat L φ (a,x)) (ε * momentumHat ε L φ (r,x)) r := by
  refine ((position_r hε hL hr hf x).const_mul (√L)).congr_deriv ?_
  have hs := Real.sqrt_pos.mpr hL
  unfold momentumHat
  field_simp
  rw [Real.sq_sqrt hL.le]
  ring

theorem momentumHat_r (ε : ℝ) (hL : 0 < L) (hr : 0 < r) (hf : Regular φ) (hw : Solves φ)
    (x : ℝ) :
    HasDerivAt (fun a => momentumHat ε L φ (a,x))
      (ε * (dx (dx (positionHat L φ)) (r,x) / L^2 - positionHat L φ (r,x)/(4*r^2))) r := by
  refine ((momentum_r ε hL hr hf hw x).div_const (√L)).congr_deriv ?_
  have hs := Real.sqrt_pos.mpr hL
  rw [positionHat_dxx hL hr hf,positionHat]
  field_simp
  rw [Real.sq_sqrt hL.le]
  ring

theorem equations_hat (hε : ε^2 = 1) (hL : 0 < L) (hr : 0 < r) (hf : Regular φ)
    (hw : Solves φ) (x : ℝ) :
    dt (positionHat L φ) (r,x) = ε * momentumHat ε L φ (r,x) ∧
    dt (momentumHat ε L φ) (r,x) =
      ε * (dx (dx (positionHat L φ)) (r,x) / L^2 - positionHat L φ (r,x)/(4*r^2)) :=
  ⟨(positionHat_r hε hL hr hf x).deriv,(momentumHat_r ε hL hr hf hw x).deriv⟩

#print axioms Qhat
#print axioms Phat
#print axioms energyHat
#print axioms positionHat
#print axioms momentumHat
#print axioms Qhat_eq
#print axioms Phat_eq
#print axioms energyHat_eq
#print axioms Qhat_hasDerivAt
#print axioms one_form_hat
#print axioms positionHat_dxx
#print axioms positionHat_r
#print axioms momentumHat_r
#print axioms equations_hat

end ADM.Gowdy.ArealCanonical
