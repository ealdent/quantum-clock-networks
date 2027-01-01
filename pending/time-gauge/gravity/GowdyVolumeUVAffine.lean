import GowdyVolumeUVAffineMode

/-! # The time-dependent canonical substitution and the scalar correction

The variable g measures the shear. At zero it recovers the original
two-mode Hamiltonian. When g times the instantaneous frequency is one,
the mixed terms cancel before the balanced restriction. The derivative
of the shear contributes g/2 times the centered square. The old scalar
phase rate contributes g/4 times the identity.
-/

noncomputable section
namespace ADM.Gowdy.VolumeUV.Mode
open scoped ComplexConjugate
set_option maxHeartbeats 920000
set_option maxRecDepth 3200
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3200

def affineP (g : ℝ) (a ad : Op) : Op := P a ad - (g:ℂ) • Q a ad

def substitutedMode (w b g : ℝ) (a ad : Op) : Op :=
  ((w:ℂ)*(Real.exp b:ℂ)/4) •
    (affineP g a ad * affineP g a ad + Q a ad * Q a ad - 1) +
  (1/4:ℂ) • (Q a ad * affineP g a ad + affineP g a ad * Q a ad)

def substitutedH (w b g : ℝ) : Op :=
  substitutedMode w b g aCos aCosStar + substitutedMode w b g aSin aSinStar

theorem substitutedH_zero (k : ℝ) (n : ℕ) (b : ℝ) :
    substitutedH (omega k n) b 0 = H k n b := by
  have he : (omega k n:ℂ)*(Real.exp b:ℂ)/4 =
      ((2*Real.pi*((n:ℝ)+1)*Real.exp b/k : ℝ):ℂ) := by
    unfold omega
    push_cast
    ring
  simp only [substitutedH,substitutedMode,affineP,Complex.ofReal_zero,zero_smul,sub_zero,
    he,H,harmonic,dilation,smul_add]
  abel

private theorem shear_cancel (X Y : Op) (s g : ℂ) (h : g*s = 1) :
    (s/4) • ((Y - g • X) * (Y - g • X) + X*X - 1) +
      (1/4:ℂ) • (X*(Y - g • X) + (Y - g • X)*X) =
    (s/4) • (Y*Y + X*X - 1) - (g/4) • (X^2) := by
  apply LinearMap.ext
  intro x
  funext p
  simp only [pow_two,Module.End.mul_apply,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,
    map_sub,map_smul,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  linear_combination ((g * X (X x) p - X (Y x) p - Y (X x) p)/4) * h

theorem substitutedMode_eq {w : ℝ} (hw : w ≠ 0) (b : ℝ) (a ad : Op) :
    substitutedMode w b (shearRate w b) a ad =
      ((w:ℂ)*(Real.exp b:ℂ)/4) • harmonic a ad -
      ((shearRate w b:ℂ)/4) • (Q a ad ^ 2) := by
  have h : (shearRate w b:ℂ)*((w:ℂ)*(Real.exp b:ℂ)) = 1 := by
    exact_mod_cast shearRate_mul hw b
  exact shear_cancel (Q a ad) (P a ad) _ _ h

theorem substitutedH_eq {w : ℝ} (hw : w ≠ 0) (b : ℝ) :
    substitutedH w b (shearRate w b) =
      ((w:ℂ)*(Real.exp b:ℂ)/2) • (Np+Nm) -
      ((shearRate w b:ℂ)/4) • (square + 1) := by
  rw [substitutedH,substitutedMode_eq hw,substitutedMode_eq hw,sub_add_sub_comm,
    ← smul_add,← smul_add,harmonic_sum,square,sub_add_cancel,smul_smul]
  congr 2
  ring

theorem smoothH_substitution {w : ℝ} (hw : w ≠ 0) (b : ℝ) :
    substitutedH w b (shearRate w b) + ((shearRate w b:ℂ)/2) • square +
      ((shearRate w b:ℂ)/4) • (1 : Op) = smoothH w b := by
  rw [substitutedH_eq hw,smoothH,smul_add _ square _,
    show (shearRate w b:ℂ)/2 = (shearRate w b:ℂ)/4 + (shearRate w b:ℂ)/4 by ring,add_smul]
  abel

theorem smoothH_dressed {k : ℝ} (hk : k ≠ 0) (n : ℕ) (b : ℝ) :
    substitutedH (omega k n) b (shearRate (omega k n) b) +
      ((shearRate (omega k n) b:ℂ)/2) • square +
      (correction k n b:ℂ) • (1 : Op) = smoothH (omega k n) b := by
  have he : (correction k n b:ℂ) = (shearRate (omega k n) b:ℂ)/4 := by
    unfold correction shearRate
    push_cast
    ring
  rw [he,smoothH_substitution (omega_ne hk n)]

/-- The two added terms are the negative rate of the shear times half
the centered square, and the rate of the scalar correction phase. -/
theorem smoothH_from_rates {k : ℝ} (hk : k ≠ 0) (n : ℕ) (a b : ℝ) :
    substitutedH (omega k n) b (shearRate (omega k n) b) +
      (-Complex.ofReal (deriv (shearRate (omega k n)) b)/2) • square +
      Complex.ofReal (deriv (theta (omega k n) a) b) • (1 : Op) = smoothH (omega k n) b := by
  rw [(shearRate_deriv (omega k n) b).deriv,(theta_rate k a b n).deriv,
    Complex.ofReal_neg,neg_neg,smoothH_dressed hk]

#print axioms affineP
#print axioms substitutedMode
#print axioms substitutedH
#print axioms substitutedH_zero
#print axioms substitutedMode_eq
#print axioms substitutedH_eq
#print axioms smoothH_substitution
#print axioms smoothH_dressed
#print axioms smoothH_from_rates

end ADM.Gowdy.VolumeUV.Mode
