import GowdyCrossRicciConnection

/-! # Derivatives needed in the Ricci contraction

The diagonal correction cancels in the orbit trace. For the orbit block
itself we differentiate the two nonpolarized connection entries.
-/
noncomputable section
namespace ADM.Gowdy.Cross
set_option maxHeartbeats 950000
set_option maxRecDepth 3000

variable {φ ψ γ : Field} (hφ : Regular φ) (hψ : Regular ψ) (hγ : Regular γ)
  (p : ℝ × ℝ) (hp : 0 < p.1)
include hφ hψ hp

private theorem tilt_t {D : Field} (h : DifferentiableAt ℝ (fun t => D (t,p.2)) p.1) :
    HasDerivAt (fun t => tilt φ ψ D (t,p.2)) (dt (tilt φ ψ D) p) p.1 :=
  ((((weight_t hφ p hp).mul (hψ.t p hp)).mul h.hasDerivAt).div_const 2).differentiableAt.hasDerivAt

private theorem tilt_x {D : Field} (h : DifferentiableAt ℝ (fun x => D (p.1,x)) p.2) :
    HasDerivAt (fun x => tilt φ ψ D (p.1,x)) (dx (tilt φ ψ D) p) p.2 :=
  ((((weight_x hφ p hp).mul (hψ.x p hp)).mul h.hasDerivAt).div_const 2).differentiableAt.hasDerivAt

theorem diag_tt :
    dt (Bt φ + tilt φ ψ (dt ψ)) p = dt (Bt φ) p + dt (tilt φ ψ (dt ψ)) p ∧
    dt (Ct φ - tilt φ ψ (dt ψ)) p = dt (Ct φ) p - dt (tilt φ ψ (dt ψ)) p := by
  have hb : HasDerivAt (fun t => Bt φ (t,p.2)) (dt (Bt φ) p) p.1 :=
    (((hasDerivAt_const p.1 (1:ℝ)).div (hasDerivAt_id' p.1) hp.ne').sub
      ((hφ.tt p hp).div_const 2)).differentiableAt.hasDerivAt
  have hc : HasDerivAt (fun t => Ct φ (t,p.2)) (dt (Ct φ) p) p.1 :=
    ((hφ.tt p hp).div_const 2).differentiableAt.hasDerivAt
  have h := tilt_t hφ hψ p hp (D := dt ψ) (hψ.tt p hp).differentiableAt
  exact ⟨(hb.add h).deriv,(hc.sub h).deriv⟩

theorem diag_xt :
    dx (Bt φ + tilt φ ψ (dt ψ)) p = dx (Bt φ) p + dx (tilt φ ψ (dt ψ)) p ∧
    dx (Ct φ - tilt φ ψ (dt ψ)) p = dx (Ct φ) p - dx (tilt φ ψ (dt ψ)) p := by
  have hb : HasDerivAt (fun x => Bt φ (p.1,x)) (dx (Bt φ) p) p.2 :=
    ((hasDerivAt_const p.2 (1/p.1)).sub ((hφ.xt p hp).div_const 2)).differentiableAt.hasDerivAt
  have hc : HasDerivAt (fun x => Ct φ (p.1,x)) (dx (Ct φ) p) p.2 :=
    ((hφ.xt p hp).div_const 2).differentiableAt.hasDerivAt
  have h := tilt_x hφ hψ p hp (D := dt ψ) (hψ.xt p hp).differentiableAt
  exact ⟨(hb.add h).deriv,(hc.sub h).deriv⟩

theorem diag_tx :
    dt (Bx φ + tilt φ ψ (dx ψ)) p = dt (Bx φ) p + dt (tilt φ ψ (dx ψ)) p ∧
    dt (Cx φ - tilt φ ψ (dx ψ)) p = dt (Cx φ) p - dt (tilt φ ψ (dx ψ)) p := by
  have hb : HasDerivAt (fun t => Bx φ (t,p.2)) (dt (Bx φ) p) p.1 :=
    ((hφ.tx p hp).div_const 2).neg.differentiableAt.hasDerivAt
  have hc : HasDerivAt (fun t => Cx φ (t,p.2)) (dt (Cx φ) p) p.1 :=
    ((hφ.tx p hp).div_const 2).differentiableAt.hasDerivAt
  have h := tilt_t hφ hψ p hp (D := dx ψ) (hψ.tx p hp).differentiableAt
  exact ⟨(hb.add h).deriv,(hc.sub h).deriv⟩

theorem diag_xx :
    dx (Bx φ + tilt φ ψ (dx ψ)) p = dx (Bx φ) p + dx (tilt φ ψ (dx ψ)) p ∧
    dx (Cx φ - tilt φ ψ (dx ψ)) p = dx (Cx φ) p - dx (tilt φ ψ (dx ψ)) p := by
  have hb : HasDerivAt (fun x => Bx φ (p.1,x)) (dx (Bx φ) p) p.2 :=
    ((hφ.xx p hp).div_const 2).neg.differentiableAt.hasDerivAt
  have hc : HasDerivAt (fun x => Cx φ (p.1,x)) (dx (Cx φ) p) p.2 :=
    ((hφ.xx p hp).div_const 2).differentiableAt.hasDerivAt
  have h := tilt_x hφ hψ p hp (D := dx ψ) (hψ.xx p hp).differentiableAt
  exact ⟨(hb.add h).deriv,(hc.sub h).deriv⟩

include hγ

theorem outYZ_t :
    dt (outYZ φ ψ γ (Ct φ) (dt ψ)) p =
      2 * (Ct φ p - At φ γ p) * ratioZ φ γ p * (Ct φ p * ψ p + dt ψ p/2) +
        ratioZ φ γ p * (dt (dt φ) p/2 * ψ p + Ct φ p * dt ψ p + dt (dt ψ) p/2) :=
  ((ratioZ_t hφ p hp hγ).mul ((((hφ.tt p hp).div_const 2).mul (hψ.t p hp)).add
    ((hψ.tt p hp).div_const 2))).deriv

theorem outYZ_x :
    dx (outYZ φ ψ γ (Cx φ) (dx ψ)) p =
      2 * (Cx φ p - Ax φ γ p) * ratioZ φ γ p * (Cx φ p * ψ p + dx ψ p/2) +
        ratioZ φ γ p * (dx (dx φ) p/2 * ψ p + Cx φ p * dx ψ p + dx (dx ψ) p/2) :=
  ((ratioZ_x hφ p hp hγ).mul ((((hφ.xx p hp).div_const 2).mul (hψ.x p hp)).add
    ((hψ.xx p hp).div_const 2))).deriv

theorem outYY_t :
    dt (outYY φ ψ γ (Bt φ) (Ct φ) (dt ψ)) p =
      dt (ratioY φ γ * Bt φ) p +
      (2 * (Ct φ p - At φ γ p) * ratioZ φ γ p * (Ct φ p * ψ p^2 + ψ p * dt ψ p) +
       ratioZ φ γ p * ((dt (dt φ) p/2 * ψ p^2 + Ct φ p * (2 * ψ p * dt ψ p)) +
         (dt ψ p * dt ψ p + ψ p * dt (dt ψ) p))) := by
  have hb := (((hasDerivAt_const p.1 (1:ℝ)).div (hasDerivAt_id' p.1) hp.ne').sub
    ((hφ.tt p hp).div_const 2))
  have hY : HasDerivAt (fun t => (ratioY φ γ * Bt φ) (t,p.2))
      (dt (ratioY φ γ * Bt φ) p) p.1 :=
    ((ratioY_t hφ p hp hγ).mul hb).differentiableAt.hasDerivAt
  have hZ := (ratioZ_t hφ p hp hγ).mul ((((hφ.tt p hp).div_const 2).mul
    ((hψ.t p hp).pow 2)).add ((hψ.t p hp).mul (hψ.tt p hp)))
  simpa only [Pi.add_apply,Pi.mul_apply,Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one]
    using (hY.add hZ).deriv

theorem outYY_x :
    dx (outYY φ ψ γ (Bx φ) (Cx φ) (dx ψ)) p =
      dx (ratioY φ γ * Bx φ) p +
      (2 * (Cx φ p - Ax φ γ p) * ratioZ φ γ p * (Cx φ p * ψ p^2 + ψ p * dx ψ p) +
       ratioZ φ γ p * ((dx (dx φ) p/2 * ψ p^2 + Cx φ p * (2 * ψ p * dx ψ p)) +
         (dx ψ p * dx ψ p + ψ p * dx (dx ψ) p))) := by
  have hb := ((hφ.xx p hp).div_const 2).neg
  have hY : HasDerivAt (fun x => (ratioY φ γ * Bx φ) (p.1,x))
      (dx (ratioY φ γ * Bx φ) p) p.2 :=
    ((ratioY_x hφ p hp hγ).mul hb).differentiableAt.hasDerivAt
  have hZ := (ratioZ_x hφ p hp hγ).mul ((((hφ.xx p hp).div_const 2).mul
    ((hψ.x p hp).pow 2)).add ((hψ.x p hp).mul (hψ.xx p hp)))
  simpa only [Pi.add_apply,Pi.mul_apply,Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one]
    using (hY.add hZ).deriv

#print axioms diag_tt
#print axioms diag_xt
#print axioms diag_tx
#print axioms diag_xx
#print axioms outYZ_t
#print axioms outYZ_x
#print axioms outYY_t
#print axioms outYY_x

end ADM.Gowdy.Cross
