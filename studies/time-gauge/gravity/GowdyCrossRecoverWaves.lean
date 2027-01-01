import GowdyCrossRecoverInitial
import GowdyCrossRecoverLaw

/-! # The two nonlinear wave equations are exactly the transport equations

At a C² pair the residual in either A component is the first equation,
and the residual in either B component is exp(φ − log T) times the second.
The mixed partials cancel separately in each null direction. -/

noncomputable section
namespace ADM.Gowdy.Cross.Char
open Filter MeasureTheory Real Set
open scoped Topology Interval
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxRecDepth 3000

variable {s t : ℝ} {d e : Cauchy.Data} {u : Bundle} {φ ψ : Field}

def residual (u : Bundle) (i : Face) (p : ℝ × ℝ) :=
  dt (u i) p + speed i.1 * dx (u i) p - force p.1 (value u p.1 p.2) i

theorem weight_shape (φ : Field) (p : ℝ × ℝ) (hp : 0 < p.1) :
    weight φ p = exp (φ p - log p.1)^2 := by
  rw [weight,two_mul,exp_add,exp_sub,exp_log hp,div_pow,sq (exp (φ p))]

theorem residual_one (hφ : Regular φ) (ψ : Field) (b : Bool)
    (p : ℝ × ℝ) (hp : 0 < p.1) :
    residual (fields φ ψ) (b,true) p = first φ ψ p := by
  have ht : dt (fields φ ψ (b,true)) p =
      dt (dt φ) p - (0*p.1 - 1*1) / p.1^2 - speed b * dt (dx φ) p :=
    (((hφ.tt p hp).sub ((hasDerivAt_const p.1 (1:ℝ)).div (hasDerivAt_id' p.1)
      hp.ne')).sub ((hφ.tx p hp).const_mul (speed b))).deriv
  have hx : dx (fields φ ψ (b,true)) p =
      dx (dt φ) p - speed b * dx (dx φ) p :=
    (((hφ.xt p hp).sub_const (1/p.1)).sub ((hφ.xx p hp).const_mul (speed b))).deriv
  rw [residual,ht,hx,first,weight_shape φ p hp,hφ.mixed p hp]
  cases b <;> simp [wave,force,value,fields,speed] <;> ring

theorem residual_two (hφ : Regular φ) (hψ : Regular ψ) (b : Bool)
    (p : ℝ × ℝ) (hp : 0 < p.1) :
    residual (fields φ ψ) (b,false) p = exp (φ p - log p.1) * second φ ψ p := by
  have ht : dt (fields φ ψ (b,false)) p =
      exp (φ p - log p.1) * (dt φ p - p.1⁻¹) * (dt ψ p - speed b * dx ψ p) +
      exp (φ p - log p.1) * (dt (dt ψ) p - speed b * dt (dx ψ) p) :=
    ((((hφ.t p hp).sub (Real.hasDerivAt_log hp.ne')).exp).mul
      ((hψ.tt p hp).sub ((hψ.tx p hp).const_mul (speed b)))).deriv
  have hx : dx (fields φ ψ (b,false)) p =
      exp (φ p - log p.1) * dx φ p * (dt ψ p - speed b * dx ψ p) +
      exp (φ p - log p.1) * (dx (dt ψ) p - speed b * dx (dx ψ) p) :=
    ((((hφ.x p hp).sub_const (log p.1)).exp).mul
      ((hψ.xt p hp).sub ((hψ.xx p hp).const_mul (speed b)))).deriv
  rw [residual,ht,hx,hψ.mixed p hp]
  cases b <;> simp [second,wave,force,value,fields,speed] <;> ring

theorem transport_iff (hφ : Regular φ) (hψ : Regular ψ) :
    Transport (fields φ ψ) ↔
      (∀ p : ℝ × ℝ, 0 < p.1 → first φ ψ p = 0) ∧
      (∀ p : ℝ × ℝ, 0 < p.1 → second φ ψ p = 0) := by
  constructor
  · intro h
    constructor
    · intro p hp
      rw [← residual_one hφ ψ true p hp,residual,h _ p hp,sub_self]
    · intro p hp
      apply (mul_eq_zero_iff_left (exp_pos (φ p - log p.1)).ne').mp
      rw [← residual_two hφ hψ true p hp,residual,h _ p hp,sub_self]
  · rintro ⟨h₁,h₂⟩ ⟨b,c⟩ p hp
    apply sub_eq_zero.mp
    change residual (fields φ ψ) (b,c) p = 0
    cases c
    · rw [residual_two hφ hψ b p hp,h₂ p hp,mul_zero]
    rw [residual_one hφ ψ b p hp,h₁ p hp]

theorem Waves.solves (h : Waves φ ψ) : Global (fields φ ψ) :=
  ((transport_iff h.phi.regular h.psi.regular).mpr ⟨h.one,h.two⟩).global_of_periodic
    h.smooth h.periodic

theorem waves_of_fields (hφ : Smooth2 φ) (hψ : Smooth2 ψ) (hp : Periodic φ) (hq : Periodic ψ)
    (hu : ∀ i, Smooth1 (u i)) (hv : Global u)
    (he : ∀ i (p : ℝ × ℝ), 0 < p.1 → fields φ ψ i p = u i p) : Waves φ ψ := by
  have h := (transport_iff hφ.regular hψ.regular).mp ((hv.transport hu).replace he)
  exact ⟨hφ,hψ,hp,hq,h.1,h.2⟩

#print axioms residual
#print axioms weight_shape
#print axioms residual_one
#print axioms residual_two
#print axioms transport_iff
#print axioms Waves.solves
#print axioms waves_of_fields

end ADM.Gowdy.Cross.Char
