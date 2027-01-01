import GowdyCauchyModes

/-!
# Canonical variables on an areal slice

Here `r = L*T`, the real constant ε records the orientation, and the
unscaled field momentum is `u = T * dt φ`. The first convention absorbs
√r into the field. The remaining L factor belongs to its conjugate momentum.
-/
noncomputable section
namespace ADM.Gowdy.ArealCanonical
open Real
set_option maxHeartbeats 880000
set_option maxRecDepth 2600

variable {ε L r : ℝ}

def Q (r φ : ℝ) := √r * φ

def P (ε L r φ u : ℝ) := ε * L / √r * (u + φ/2)

def E (L r u w : ℝ) := (u^2/(r/L) + (r/L)*w^2)/2

def energy (L r q p qx : ℝ) := (p^2 + qx^2 + L^2*q^2/(4*r^2))/(2*L)

def boundary (L φ : ℝ) := L*φ^2/4

def position (L : ℝ) (φ : Field) : Field :=
  fun z => Q z.1 (φ (z.1/L,z.2))

def momentum (ε L : ℝ) (φ : Field) : Field :=
  fun z => P ε L z.1 (φ (z.1/L,z.2)) ((z.1/L)*dt φ (z.1/L,z.2))

theorem E_field (hL : 0 < L) (hr : 0 < r) (φ : Field) (x : ℝ) :
    E L r ((r/L)*dt φ (r/L,x)) (dx φ (r/L,x)) = Gowdy.energy φ (r/L,x) := by
  unfold E Gowdy.energy
  dsimp only
  field_simp

theorem energy_eq (hε : ε^2 = 1) (hL : 0 < L) (hr : 0 < r) (φ u w : ℝ) :
    energy L r (Q r φ) (P ε L r φ u) (Q r w) =
      E L r u w + L * φ * (u + φ/2)/(2*r) := by
  simp only [energy,E,Q,P,mul_pow,div_pow,hε,Real.sq_sqrt hr.le]
  field_simp
  ring

private theorem P_dQ (hr : 0 < r) (ε L φ u dr dφ : ℝ) :
    P ε L r φ u * (dr/(2*√r)*φ + √r*dφ) =
      ε * L * (u + φ/2) * dφ + ε * (L * φ * (u + φ/2)/(2*r)) * dr := by
  unfold P
  have hs := Real.sqrt_pos.mpr hr
  field_simp
  rw [Real.sq_sqrt hr.le]
  ring

/-- Pointwise identity of the two forms on an arbitrary tangent vector.
The length, area and field variations are independent. -/
theorem one_form_point (hε : ε^2 = 1) (hL : 0 < L) (hr : 0 < r)
    (γ φ u w dL dr dφ : ℝ) :
    ε*L*u*dφ + ε*(γ+u-2)*dL - ε*E L r u w*dr + ε*((dL*φ^2 + L*(2*φ*dφ))/4) =
    P ε L r φ u * (dr/(2*√r)*φ + √r*dφ) + ε*(γ+u-2+φ^2/4)*dL -
      ε*energy L r (Q r φ) (P ε L r φ u) (Q r w)*dr := by
  rw [energy_eq hε hL hr,P_dQ hr]
  ring

section Paths
variable {L r φ : ℝ → ℝ} {τ dL dr dφ : ℝ}

theorem Q_hasDerivAt (hr : 0 < r τ) (ha : HasDerivAt r dr τ) (hf : HasDerivAt φ dφ τ) :
    HasDerivAt (fun t => Q (r t) (φ t)) (dr/(2*√(r τ))*φ τ + √(r τ)*dφ) τ :=
  (ha.sqrt hr.ne').mul hf

theorem boundary_hasDerivAt (hl : HasDerivAt L dL τ) (hf : HasDerivAt φ dφ τ) :
    HasDerivAt (fun t => boundary (L t) (φ t)) ((dL*(φ τ)^2 + L τ*(2*φ τ*dφ))/4) τ := by
  refine ((hl.mul (hf.pow 2)).div_const 4).congr_deriv ?_
  simp

/-- The correction is the derivative of an actual function of the length
and field along the path. No wave equation is assumed for these variations. -/
theorem one_form (hε : ε^2 = 1) (hL : 0 < L τ) (hr : 0 < r τ)
    (hl : HasDerivAt L dL τ) (ha : HasDerivAt r dr τ) (hf : HasDerivAt φ dφ τ)
    (γ u w : ℝ) :
    ε*L τ*u*dφ + ε*(γ+u-2)*dL - ε*E (L τ) (r τ) u w*dr +
      ε*deriv (fun t => boundary (L t) (φ t)) τ =
    P ε (L τ) (r τ) (φ τ) u * deriv (fun t => Q (r t) (φ t)) τ +
      ε*(γ+u-2+(φ τ)^2/4)*dL -
      ε*energy (L τ) (r τ) (Q (r τ) (φ τ)) (P ε (L τ) (r τ) (φ τ) u) (Q (r τ) w)*dr := by
  rw [(boundary_hasDerivAt hl hf).deriv,(Q_hasDerivAt hr ha hf).deriv]
  exact one_form_point hε hL hr γ (φ τ) u w dL dr dφ

end Paths

#print axioms Q
#print axioms P
#print axioms E
#print axioms energy
#print axioms boundary
#print axioms position
#print axioms momentum
#print axioms E_field
#print axioms energy_eq
#print axioms one_form_point
#print axioms Q_hasDerivAt
#print axioms boundary_hasDerivAt
#print axioms one_form

end ADM.Gowdy.ArealCanonical
