import GowdyArealCanonicalBase

/-! # Exact radial Hamilton equations from the polarized Gowdy wave equation -/
noncomputable section
namespace ADM.Gowdy.ArealCanonical
open Real
set_option maxHeartbeats 880000
set_option maxRecDepth 2600

variable {ε L r : ℝ}

variable {φ : Field}

theorem position_dx (hL : 0 < L) (hr : 0 < r) (hf : Regular φ) (x : ℝ) :
    dx (position L φ) (r,x) = Q r (dx φ (r/L,x)) :=
  ((hf.x (r/L,x) (div_pos hr hL)).const_mul (√r)).deriv

theorem position_dxx (hL : 0 < L) (hr : 0 < r) (hf : Regular φ) (x : ℝ) :
    dx (dx (position L φ)) (r,x) = Q r (dx (dx φ) (r/L,x)) := by
  change deriv (fun y => dx (position L φ) (r,y)) x = _
  simp_rw [position_dx hL hr hf]
  exact ((hf.xx (r/L,x) (div_pos hr hL)).const_mul (√r)).deriv

theorem profile_r (hL : 0 < L) (hr : 0 < r) (hf : Regular φ) (x : ℝ) :
    HasDerivAt (fun a => φ (a/L,x)) (dt φ (r/L,x)/L) r := by
  have h := hf.t (r/L,x) (div_pos hr hL)
  refine (h.comp r ((hasDerivAt_id' r).div_const L)).congr_deriv ?_
  ring

/-- Radial derivative of the original momentum T φ_T with T = r/L. -/
theorem original_r (hL : 0 < L) (hr : 0 < r) (hf : Regular φ) (hw : Solves φ) (x : ℝ) :
    HasDerivAt (fun a => (a/L)*dt φ (a/L,x)) ((r/L)/L * dx (dx φ) (r/L,x)) r := by
  have ht : 0 < r/L := div_pos hr hL
  have ha := (hasDerivAt_id' r).div_const L
  have hb := hf.tt (r/L,x) ht
  have he := hw (r/L,x) ht
  change dt (dt φ) (r/L,x) + dt φ (r/L,x)/(r/L) - dx (dx φ) (r/L,x) = 0 at he
  refine (ha.mul (hb.comp r ha)).congr_deriv ?_
  simp only [Function.comp_apply]
  rw [← sub_eq_zero.mp he]
  field_simp
  ring

theorem position_r (hε : ε^2 = 1) (hL : 0 < L) (hr : 0 < r) (hf : Regular φ) (x : ℝ) :
    HasDerivAt (fun a => position L φ (a,x)) (ε * momentum ε L φ (r,x) / L) r := by
  refine (Q_hasDerivAt hr (hasDerivAt_id' r) (profile_r hL hr hf x)).congr_deriv ?_
  have hs := Real.sqrt_pos.mpr hr
  simp only [momentum,P]
  field_simp
  rw [Real.sq_sqrt hr.le,hε]
  ring

theorem momentum_r (ε : ℝ) (hL : 0 < L) (hr : 0 < r) (hf : Regular φ) (hw : Solves φ)
    (x : ℝ) :
    HasDerivAt (fun a => momentum ε L φ (a,x))
      (ε * (dx (dx (position L φ)) (r,x) / L - L * position L φ (r,x)/(4*r^2))) r := by
  have hs := Real.sqrt_pos.mpr hr
  have hc := (hasDerivAt_const r (ε*L)).div (Real.hasDerivAt_sqrt hr.ne') hs.ne'
  have hd := (original_r hL hr hf hw x).add ((profile_r hL hr hf x).div_const 2)
  refine (hc.mul hd).congr_deriv ?_
  rw [position_dxx hL hr hf]
  simp only [Pi.add_apply,Pi.div_apply,position,Q,zero_mul,zero_sub,Real.sq_sqrt hr.le]
  field_simp
  rw [Real.sq_sqrt hr.le]
  ring

theorem equations (hε : ε^2 = 1) (hL : 0 < L) (hr : 0 < r) (hf : Regular φ) (hw : Solves φ)
    (x : ℝ) :
    dt (position L φ) (r,x) = ε * momentum ε L φ (r,x) / L ∧
    dt (momentum ε L φ) (r,x) =
      ε * (dx (dx (position L φ)) (r,x) / L - L * position L φ (r,x)/(4*r^2)) :=
  ⟨(position_r hε hL hr hf x).deriv,(momentum_r ε hL hr hf hw x).deriv⟩

#print axioms position_dx
#print axioms position_dxx
#print axioms profile_r
#print axioms original_r
#print axioms position_r
#print axioms momentum_r
#print axioms equations

end ADM.Gowdy.ArealCanonical
