import GowdyCrossVolumeFormShift

/-! # The geometric log volume as a canonical observable

The Poisson sign convention is {ℓ,m}=1, where ℓ is log length and m
its momentum. The scale pairs positively with the volume in this order.
-/
noncomputable section
namespace ADM.Gowdy.Cross.VolumeForm
open Real Cauchy Canonical
open ArealForm (u)
open ArealReduction (piAt)
open ArealCanonical (Q P)
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000

def position (R : ℝ) (d : Data) (x : ℝ) := d.g x / √R

def impulse (R : ℝ) (d : Data) (x : ℝ) := √R * d.p x

def bias (R : ℝ) (d : Data) :=
  (∫ x in 0..2*π, position R d x / 2 + position R d x ^ 2 / 4) / (4*π)

def waveOffset (R : ℝ) (d : Data) := ∫ x in 0..2*π, impulse R d x

def signed (ε ℓ : ℝ) := 4*π*ε*exp ℓ

def value (ε R : ℝ) (d : Data) (ℓ m : ℝ) :=
  log R + ℓ/2 + 1 - bias R d + (m - waveOffset R d)/signed ε ℓ

def bracket (f g : ℝ → ℝ → ℝ) (ℓ m : ℝ) :=
  deriv (fun a => f a m) ℓ * deriv (g ℓ) m -
    deriv (f ℓ) m * deriv (fun a => g a m) ℓ

variable {ε L R m n : ℝ} {φ ψ γ δ : Field} {d j : Data}

theorem position_cont (R : ℝ) (d : Data) : Continuous (position R d) :=
  d.g2.continuous.div_const _

theorem impulse_cont (R : ℝ) (d : Data) : Continuous (impulse R d) :=
  continuous_const.mul d.p1.continuous

theorem position_eq (h : Slice ε L R φ ψ d j) (hR : 0 < R) (x : ℝ) :
    position R d x = φ (R/L,x) := by
  rw [position,h.q,Q,mul_div_cancel_left₀ _ (sqrt_pos.mpr hR).ne']

theorem impulse_eq (h : Slice ε L R φ ψ d j) (hR : 0 < R) (x : ℝ) :
    impulse R d x = ε * L * (u φ (R/L,x) + φ (R/L,x) / 2) := by
  rw [impulse,h.p,P,← mul_assoc,mul_div_cancel₀ _ (sqrt_pos.mpr hR).ne']

theorem remainder_eq (h : Slice ε L R φ ψ d j) (hε : ε^2 = 1)
    (hL : 0 < L) (hR : 0 < R) :
    remainder L R φ = bias R d + waveOffset R d / (4*π*ε*L) := by
  have hn : ε ≠ 0 := fun e => by simp [e] at hε
  have hc := position_cont R d
  have he (x : ℝ) : u φ (R/L,x) + φ (R/L,x) + φ (R/L,x)^2/4 =
      position R d x / 2 + position R d x ^ 2 / 4 + impulse R d x / (ε*L) := by
    rw [position_eq h hR,impulse_eq h hR,mul_div_cancel_left₀ _ (mul_ne_zero hn hL.ne')]
    ring
  rw [remainder,bias,waveOffset]
  simp_rw [he]
  rw [intervalIntegral.integral_add
    (((hc.div_const _).add ((hc.pow 2).div_const _)).intervalIntegrable _ _)
    (((impulse_cont R d).div_const _).intervalIntegrable _ _),
    intervalIntegral.integral_div,add_div,div_div,mul_comm (ε*L),← mul_assoc]

theorem geometric_canonical (h : Slice ε L R φ ψ d j) (hε : ε^2 = 1)
    (hL : 0 < L) (hR : 0 < R) (hφ : Regular φ) (hγ : Regular γ) :
    geometric L R φ ψ γ = value ε R d (log L) (piAt ε L φ γ R) := by
  rw [geometric_eq hε hL hR hφ hγ,remainder_eq h hε hL hR,value,signed,exp_log hL]
  ring

theorem development_value (h : Canonical.Development ε L R m d j φ ψ γ)
    (hε : ε^2 = 1) (hL : 0 < L) (hR : 0 < R) :
    geometric L R φ ψ γ = value ε R d (log L) m := by
  rw [geometric_canonical h.slice hε hL hR h.phi.regular h.metric.smooth.regular,h.scale]

theorem signed_ne (hε : ε^2 = 1) (ℓ : ℝ) : signed ε ℓ ≠ 0 :=
  mul_ne_zero (mul_ne_zero (by positivity) (fun e => by simp [e] at hε)) (exp_pos _).ne'

theorem signed_rate (ε ℓ : ℝ) : HasDerivAt (signed ε) (signed ε ℓ) ℓ :=
  (Real.hasDerivAt_exp ℓ).const_mul _

theorem momentum_rate (ε R : ℝ) (d : Data) (ℓ m : ℝ) :
    HasDerivAt (value ε R d ℓ) (1 / signed ε ℓ) m :=
  (((hasDerivAt_id' m).sub_const (waveOffset R d)).div_const _).const_add _

theorem length_rate (hε : ε^2 = 1) (R : ℝ) (d : Data) (ℓ m : ℝ) :
    HasDerivAt (fun a => value ε R d a m)
      (1/2 - (m-waveOffset R d)/signed ε ℓ) ℓ := by
  have hn := signed_ne hε ℓ
  have h := ((((hasDerivAt_id' ℓ).div_const 2).const_add (log R)).add_const 1).sub_const
    (bias R d)
  refine (h.add ((hasDerivAt_const ℓ (m - waveOffset R d)).div (signed_rate ε ℓ) hn)).congr_deriv ?_
  field_simp
  ring

theorem signed_value (hε : ε^2 = 1) (R : ℝ) (d : Data) (ℓ m : ℝ) :
    bracket (fun a _ => signed ε a) (value ε R d) ℓ m = 1 := by
  rw [bracket,(signed_rate ε ℓ).deriv,(momentum_rate ε R d ℓ m).deriv,
    (hasDerivAt_const m (signed ε ℓ)).deriv,zero_mul,sub_zero,
    mul_one_div,div_self (signed_ne hε ℓ)]

theorem value_signed (hε : ε^2 = 1) (R : ℝ) (d : Data) (ℓ m : ℝ) :
    bracket (value ε R d) (fun a _ => signed ε a) ℓ m = -1 := by
  rw [← signed_value hε R d ℓ m,bracket,bracket]
  ring

#print axioms position
#print axioms impulse
#print axioms bias
#print axioms waveOffset
#print axioms signed
#print axioms value
#print axioms bracket
#print axioms position_cont
#print axioms impulse_cont
#print axioms position_eq
#print axioms impulse_eq
#print axioms remainder_eq
#print axioms geometric_canonical
#print axioms development_value
#print axioms signed_ne
#print axioms signed_rate
#print axioms momentum_rate
#print axioms length_rate
#print axioms signed_value
#print axioms value_signed

end ADM.Gowdy.Cross.VolumeForm
