import GowdyCrossADM

/-! # The two nonlinear currents and the exchange of scalar momentum

The fields obey the areal convention of the cross-polarized metric. The
divergence formulas are stated off shell so the dependence on each wave
equation is explicit.
-/
noncomputable section
namespace ADM.Gowdy.Cross.Noether
open Real Canonical
set_option maxHeartbeats 900000
set_option maxRecDepth 3000

def momentum (φ : Field) : Field := fun p => p.1 * dt φ p
def gradient (φ : Field) : Field := fun p => p.1 * dx φ p

def shift (φ ψ : Field) : Field := fun p => weight φ p * momentum ψ p
def shiftFlux (φ ψ : Field) : Field := fun p => weight φ p * gradient ψ p

def exchange (φ ψ : Field) : Field := fun p => shift φ ψ p * ψ p
def exchangeFlux (φ ψ : Field) : Field := fun p => shiftFlux φ ψ p * ψ p

def dilation (φ ψ : Field) : Field := fun p => momentum φ p - exchange φ ψ p
def dilationFlux (φ ψ : Field) : Field := fun p => gradient φ p - exchangeFlux φ ψ p

def source (φ ψ : Field) : Field :=
  fun p => weight φ p * (dt ψ p ^ 2 - dx ψ p ^ 2)

variable {φ ψ : Field} {p : ℝ × ℝ}

theorem scalar_smooth (hφ : Smooth2 φ) : Smooth1 φ :=
  fun p hp => (hφ.at_point p hp).of_le (by norm_num)

theorem momentum_smooth (hφ : Smooth2 φ) : Smooth1 (momentum φ) :=
  fun p hp => contDiffAt_fst.mul (hφ.first_t p hp)

theorem gradient_smooth (hφ : Smooth2 φ) : Smooth1 (gradient φ) :=
  fun p hp => contDiffAt_fst.mul (hφ.first_x p hp)

theorem shift_smooth (hφ : Smooth2 φ) (hψ : Smooth2 ψ) : Smooth1 (shift φ ψ) :=
  fun p hp => (weight_smooth hφ p hp).mul (momentum_smooth hψ p hp)

theorem shiftFlux_smooth (hφ : Smooth2 φ) (hψ : Smooth2 ψ) : Smooth1 (shiftFlux φ ψ) :=
  fun p hp => (weight_smooth hφ p hp).mul (gradient_smooth hψ p hp)

theorem exchange_smooth (hφ : Smooth2 φ) (hψ : Smooth2 ψ) : Smooth1 (exchange φ ψ) :=
  fun p hp => (shift_smooth hφ hψ p hp).mul (scalar_smooth hψ p hp)

theorem exchangeFlux_smooth (hφ : Smooth2 φ) (hψ : Smooth2 ψ) : Smooth1 (exchangeFlux φ ψ) :=
  fun p hp => (shiftFlux_smooth hφ hψ p hp).mul (scalar_smooth hψ p hp)

theorem dilation_smooth (hφ : Smooth2 φ) (hψ : Smooth2 ψ) : Smooth1 (dilation φ ψ) :=
  fun p hp => (momentum_smooth hφ p hp).sub (exchange_smooth hφ hψ p hp)

theorem dilationFlux_smooth (hφ : Smooth2 φ) (hψ : Smooth2 ψ) : Smooth1 (dilationFlux φ ψ) :=
  fun p hp => (gradient_smooth hφ p hp).sub (exchangeFlux_smooth hφ hψ p hp)

theorem source_smooth (hφ : Smooth2 φ) (hψ : Smooth2 ψ) : Smooth1 (source φ ψ) :=
  fun p hp => (weight_smooth hφ p hp).mul
    (((hψ.first_t p hp).pow 2).sub ((hψ.first_x p hp).pow 2))

theorem momentum_divergence (hφ : Regular φ) (hp : 0 < p.1) :
    dt (momentum φ) p - dx (gradient φ) p = p.1 * wave φ p := by
  have ht : dt (momentum φ) p = 1*dt φ p + p.1*dt (dt φ) p :=
    ((hasDerivAt_id' p.1).mul (hφ.tt p hp)).deriv
  have hx : dx (gradient φ) p = p.1 * dx (dx φ) p :=
    ((hφ.xx p hp).const_mul p.1).deriv
  rw [ht,hx,wave]
  field_simp
  ring

theorem shift_divergence (hφ : Smooth2 φ) (hψ : Smooth2 ψ) (hp : 0 < p.1) :
    dt (shift φ ψ) p - dx (shiftFlux φ ψ) p = p.1 * weight φ p * second φ ψ p := by
  have ht : dt (shift φ ψ) p = 2*(dt φ p - 1/p.1)*weight φ p * momentum ψ p +
      weight φ p * dt (momentum ψ) p :=
    ((weight_t hφ.regular p hp).mul ((momentum_smooth hψ).t p hp)).deriv
  have hx : dx (shiftFlux φ ψ) p = 2*dx φ p*weight φ p * gradient ψ p +
      weight φ p * dx (gradient ψ) p :=
    ((weight_x hφ.regular p hp).mul ((gradient_smooth hψ).x p hp)).deriv
  rw [ht,hx,sub_eq_iff_eq_add.mp (momentum_divergence hψ.regular hp),second]
  unfold momentum gradient
  ring

theorem exchange_divergence (hφ : Smooth2 φ) (hψ : Smooth2 ψ) (hp : 0 < p.1) :
    dt (exchange φ ψ) p - dx (exchangeFlux φ ψ) p =
      p.1 * source φ ψ p + p.1 * weight φ p * second φ ψ p * ψ p := by
  have ht : dt (exchange φ ψ) p = dt (shift φ ψ) p * ψ p + shift φ ψ p * dt ψ p :=
    (((shift_smooth hφ hψ).t p hp).mul (hψ.regular.t p hp)).deriv
  have hx : dx (exchangeFlux φ ψ) p = dx (shiftFlux φ ψ) p * ψ p + shiftFlux φ ψ p * dx ψ p :=
    (((shiftFlux_smooth hφ hψ).x p hp).mul (hψ.regular.x p hp)).deriv
  rw [ht,hx,sub_eq_iff_eq_add.mp (shift_divergence hφ hψ hp)]
  unfold shift shiftFlux momentum gradient source
  ring

theorem dilation_divergence (hφ : Smooth2 φ) (hψ : Smooth2 ψ) (hp : 0 < p.1) :
    dt (dilation φ ψ) p - dx (dilationFlux φ ψ) p =
      p.1 * (first φ ψ p - weight φ p * second φ ψ p * ψ p) := by
  have ht : dt (dilation φ ψ) p = dt (momentum φ) p - dt (exchange φ ψ) p :=
    (((momentum_smooth hφ).t p hp).sub ((exchange_smooth hφ hψ).t p hp)).deriv
  have hx : dx (dilationFlux φ ψ) p = dx (gradient φ) p - dx (exchangeFlux φ ψ) p :=
    (((gradient_smooth hφ).x p hp).sub ((exchangeFlux_smooth hφ hψ).x p hp)).deriv
  rw [ht,hx,sub_eq_iff_eq_add.mp (momentum_divergence hφ.regular hp),
    sub_eq_iff_eq_add.mp (exchange_divergence hφ hψ hp),source,first]
  ring

theorem local_shift (hφ : Smooth2 φ) (hψ : Smooth2 ψ) (hw : Waves φ ψ)
    (hp : 0 < p.1) : dt (shift φ ψ) p = dx (shiftFlux φ ψ) p := by
  apply sub_eq_zero.mp
  rw [shift_divergence hφ hψ hp,(hw p hp).2,mul_zero]

theorem local_dilation (hφ : Smooth2 φ) (hψ : Smooth2 ψ) (hw : Waves φ ψ)
    (hp : 0 < p.1) : dt (dilation φ ψ) p = dx (dilationFlux φ ψ) p := by
  apply sub_eq_zero.mp
  rw [dilation_divergence hφ hψ hp,(hw p hp).1,(hw p hp).2,mul_zero,zero_mul,sub_zero,mul_zero]

#print axioms momentum
#print axioms gradient
#print axioms shift
#print axioms shiftFlux
#print axioms exchange
#print axioms exchangeFlux
#print axioms dilation
#print axioms dilationFlux
#print axioms source
#print axioms scalar_smooth
#print axioms momentum_smooth
#print axioms gradient_smooth
#print axioms shift_smooth
#print axioms shiftFlux_smooth
#print axioms exchange_smooth
#print axioms exchangeFlux_smooth
#print axioms dilation_smooth
#print axioms dilationFlux_smooth
#print axioms source_smooth
#print axioms momentum_divergence
#print axioms shift_divergence
#print axioms exchange_divergence
#print axioms dilation_divergence
#print axioms local_shift
#print axioms local_dilation
end ADM.Gowdy.Cross.Noether
