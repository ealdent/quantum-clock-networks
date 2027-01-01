import SplitWeakWave

/-! # Oscillatory test of a weighted spatial pullback in the Gaussian theory -/
noncomputable section
namespace ADM.Split.Finite.GNS
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Moment (V variance avg_strict)
attribute [local irreducible] SplitADM.kinetic SplitADM.potential Moment.cell Moment.A

/-- Pullback on functions, volume factor, and the change of variables identity. -/
structure Coordinates where
  σ : R ≃+* R
  J : R
  b : R
  jb : J*b = 1
  change : ∀ f, avg (J * σ f) = avg f

namespace Coordinates
variable (φ : Coordinates)

def dual (g : R) := φ.σ.symm (φ.b * g)

theorem integrate (g f : R) : avg (g * φ.σ f) = avg (φ.dual g * f) := by
  rw [←φ.change (φ.dual g * f),map_mul φ.σ,dual,RingEquiv.apply_symm_apply,
    ←mul_assoc,←mul_assoc,φ.jb,one_mul]

theorem avg_dual (g : R) : avg (φ.dual g) = avg g := by
  simpa only [map_one,mul_one] using (φ.integrate g 1).symm

theorem shifted_wave (a : R) :
    WeakVariance atTop (fun n => a * φ.σ (w n)) (variance a / 2) := by
  rw [weakVariance_iff]
  constructor
  · have h := (avg_wave_sq (φ.dual (a*a))).const_mul V
    rw [←mul_div_assoc,φ.avg_dual] at h
    refine h.congr fun n => ?_
    rw [←φ.integrate,map_mul φ.σ,variance]
    apply congrArg (fun z : R => V * avg z)
    ring
  intro g
  refine (avg_wave (φ.dual (a*g))).congr fun n => ?_
  rw [←φ.integrate,mul_right_comm]

/-- The tests can have arbitrary phases, and a single fixed input suffices. -/
theorem weight_test (p q : R) (A : K →L[ℂ] K) {x : K} (hx : A x ≠ 0)
    (z : R → ℂ) (hz : ∀ f, ‖z f‖ = 1)
    (h : ∀ f : R, A (T (p*f) x) = z f • T (q * φ.σ f) (A x)) (a : R) :
    variance (p * a) = variance (q * φ.σ a) := by
  have u := wave_variance (p*a)
  have v := φ.shifted_wave (q * φ.σ a)
  have t := u.approximate_eq v A hx (fun n => z (a * w n))
    (by simp only [hz]; exact tendsto_const_nhds)
    (by simp only [mul_assoc,map_mul,h,sub_self,norm_zero]; exact tendsto_const_nhds)
  linarith

end Coordinates

#print axioms Coordinates.integrate
#print axioms Coordinates.avg_dual
#print axioms Coordinates.shifted_wave
#print axioms Coordinates.weight_test

end ADM.Split.Finite.GNS
