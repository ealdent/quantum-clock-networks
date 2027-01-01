import GowdyGeometryGradient

/-!
# Derivatives for the Ricci contraction

All rates come from derivatives of fields. In particular the two ratios
of metric components in the connection also depend on both coordinates.
-/

noncomputable section
namespace ADM.Gowdy
set_option maxHeartbeats 650000

variable {φ γ : Field} (hφ : Regular φ) (p : ℝ × ℝ) (hp : 0 < p.1)
include hφ hp

theorem dt_At (hγ : Regular γ) :
    dt (At φ γ) p = (dt (dt γ) p - dt (dt φ) p)/2 :=
  (((hγ.tt p hp).sub (hφ.tt p hp)).div_const 2).deriv

theorem dx_At (hγ : Regular γ) :
    dx (At φ γ) p = (dx (dt γ) p - dx (dt φ) p)/2 :=
  (((hγ.xt p hp).sub (hφ.xt p hp)).div_const 2).deriv

theorem dt_Ax (hγ : Regular γ) :
    dt (Ax φ γ) p = (dt (dx γ) p - dt (dx φ) p)/2 :=
  (((hγ.tx p hp).sub (hφ.tx p hp)).div_const 2).deriv

theorem dx_Ax (hγ : Regular γ) :
    dx (Ax φ γ) p = (dx (dx γ) p - dx (dx φ) p)/2 :=
  (((hγ.xx p hp).sub (hφ.xx p hp)).div_const 2).deriv

theorem dt_Ct : dt (Ct φ) p = dt (dt φ) p/2 :=
  ((hφ.tt p hp).div_const 2).deriv

theorem dx_Ct : dx (Ct φ) p = dx (dt φ) p/2 :=
  ((hφ.xt p hp).div_const 2).deriv

theorem dt_Cx : dt (Cx φ) p = dt (dx φ) p/2 :=
  ((hφ.tx p hp).div_const 2).deriv

theorem dx_Cx : dx (Cx φ) p = dx (dx φ) p/2 :=
  ((hφ.xx p hp).div_const 2).deriv

theorem dt_Bt : dt (Bt φ) p = -1/p.1^2 - dt (dt φ) p/2 := by
  have h := (((hasDerivAt_const p.1 (1:ℝ)).div (hasDerivAt_id' p.1) hp.ne').sub
    ((hφ.tt p hp).div_const 2)).deriv
  simpa only [zero_mul, one_mul, zero_sub] using h

theorem dx_Bt : dx (Bt φ) p = -(dx (dt φ) p/2) := by
  simpa only [zero_sub] using
    ((hasDerivAt_const p.2 (1 / p.1)).sub ((hφ.xt p hp).div_const 2)).deriv

theorem dt_Bx : dt (Bx φ) p = -(dt (dx φ) p/2) :=
  ((hφ.tx p hp).div_const 2).neg.deriv

theorem dx_Bx : dx (Bx φ) p = -(dx (dx φ) p/2) :=
  ((hφ.xx p hp).div_const 2).neg.deriv

theorem ratioY_t (hγ : Regular γ) :
    HasDerivAt (fun s => ratioY φ γ (s,p.2))
      (2 * (Bt φ p - At φ γ p) * ratioY φ γ p) p.1 := by
  have he := (base_pos φ γ p).ne'
  convert (fiberY_t hφ p hp).div (base_t hφ p hp hγ) he using 1
  unfold ratioY
  field_simp

theorem ratioY_x (hγ : Regular γ) :
    HasDerivAt (fun y => ratioY φ γ (p.1,y))
      (2 * (Bx φ p - Ax φ γ p) * ratioY φ γ p) p.2 := by
  have he := (base_pos φ γ p).ne'
  convert (fiberY_x hφ p hp).div (base_x hφ p hp hγ) he using 1
  unfold ratioY
  field_simp

theorem ratioZ_t (hγ : Regular γ) :
    HasDerivAt (fun s => ratioZ φ γ (s,p.2))
      (2 * (Ct φ p - At φ γ p) * ratioZ φ γ p) p.1 := by
  have he := (base_pos φ γ p).ne'
  convert (fiberZ_t hφ p hp).div (base_t hφ p hp hγ) he using 1
  unfold ratioZ
  field_simp

theorem ratioZ_x (hγ : Regular γ) :
    HasDerivAt (fun y => ratioZ φ γ (p.1,y))
      (2 * (Cx φ p - Ax φ γ p) * ratioZ φ γ p) p.2 := by
  have he := (base_pos φ γ p).ne'
  convert (fiberZ_x hφ p hp).div (base_x hφ p hp hγ) he using 1
  unfold ratioZ
  field_simp

theorem prodY_t (hγ : Regular γ) :
    dt (ratioY φ γ * Bt φ) p =
      2 * (Bt φ p - At φ γ p) * ratioY φ γ p * Bt φ p +
      ratioY φ γ p * dt (Bt φ) p := by
  have hd : HasDerivAt (fun s => Bt φ (s,p.2)) (dt (Bt φ) p) p.1 :=
    (((hasDerivAt_const p.1 (1:ℝ)).div (hasDerivAt_id' p.1) hp.ne').sub
      ((hφ.tt p hp).div_const 2)).differentiableAt.hasDerivAt
  exact ((ratioY_t hφ p hp hγ).mul hd).deriv

theorem prodY_x (hγ : Regular γ) :
    dx (ratioY φ γ * Bx φ) p =
      2 * (Bx φ p - Ax φ γ p) * ratioY φ γ p * Bx φ p +
      ratioY φ γ p * dx (Bx φ) p := by
  have hd : HasDerivAt (fun y => Bx φ (p.1,y)) (dx (Bx φ) p) p.2 :=
    ((hφ.xx p hp).div_const 2).neg.differentiableAt.hasDerivAt
  exact ((ratioY_x hφ p hp hγ).mul hd).deriv

theorem prodZ_t (hγ : Regular γ) :
    dt (ratioZ φ γ * Ct φ) p =
      2 * (Ct φ p - At φ γ p) * ratioZ φ γ p * Ct φ p +
      ratioZ φ γ p * dt (Ct φ) p := by
  have hd : HasDerivAt (fun s => Ct φ (s,p.2)) (dt (Ct φ) p) p.1 :=
    ((hφ.tt p hp).div_const 2).differentiableAt.hasDerivAt
  exact ((ratioZ_t hφ p hp hγ).mul hd).deriv

theorem prodZ_x (hγ : Regular γ) :
    dx (ratioZ φ γ * Cx φ) p =
      2 * (Cx φ p - Ax φ γ p) * ratioZ φ γ p * Cx φ p +
      ratioZ φ γ p * dx (Cx φ) p := by
  have hd : HasDerivAt (fun y => Cx φ (p.1,y)) (dx (Cx φ) p) p.2 :=
    ((hφ.xx p hp).div_const 2).differentiableAt.hasDerivAt
  exact ((ratioZ_x hφ p hp hγ).mul hd).deriv

#print axioms dt_At
#print axioms dx_At
#print axioms dt_Ax
#print axioms dx_Ax
#print axioms dt_Ct
#print axioms dx_Ct
#print axioms dt_Cx
#print axioms dx_Cx
#print axioms dt_Bt
#print axioms dx_Bt
#print axioms dt_Bx
#print axioms dx_Bx
#print axioms ratioY_t
#print axioms ratioY_x
#print axioms ratioZ_t
#print axioms ratioZ_x
#print axioms prodY_t
#print axioms prodY_x
#print axioms prodZ_t
#print axioms prodZ_x

end ADM.Gowdy
