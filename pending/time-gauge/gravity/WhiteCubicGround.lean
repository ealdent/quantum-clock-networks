import WhiteCubicLimits
import GroundCubic

/-! # The actual third-grade ground correction fails the Gaussian test

This concerns the separate coefficient in the prescribed scalar Hilbert
space. It makes no assertion about a resummation of the whole series or a
different scalar covariance. The argument works at every metric. -/
noncomputable section
namespace ADM.Quantum.HalfFock.WhiteCubic
open TorusSpace Filter Axis
open Oscillator (Layer)
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2200
set_option maxHeartbeats 1100000

open Response.Order Response.Order.Family Retarded Oscillator.Approx
variable {B : Theory}

/-- Difference of two successive lifted ground partial sums, evaluated on
the usual real scalar coordinates at a fixed geometry. -/
def groundDelta (S : Lifted B) (z : Q) (h : R) : ℂ :=
  S.low 2 (Retarded.fixed z (Oscillator.amp B.m • (nu z*h))) -
  S.low 1 (Retarded.fixed z (Oscillator.amp B.m • (nu z*h)))

theorem weight_ne (z : Q) : nu z ≠ 0 := by
  intro he
  have e := nu_sigma z
  rw [he,zero_mul] at e
  exact zero_ne_one e

theorem ground_third (S : Lifted B) (z : Q) (f g h x : R) :
    third (groundDelta S z) f g h x =
      localForm (nu z) (6 * cubicFactor B) f g h := by
  have e : groundDelta S z = fun u => cubicFactor B * (avg (nu z*u^3) : ℂ) :=
    funext (S.low_cubic z)
  rw [e,third_cubic]

theorem ground_no_vector (S : Lifted B) (z : Q) (hm : 0 < B.m) (hb : B.b ≠ 0) (x : R) :
    ¬∃ ψ : Space, ∀ f g h, coefficient ψ f g h = third (groundDelta S z) f g h x :=
  no_third (weight_ne z) (cubicFactor_ne B hm hb) (S.low_cubic z) x

theorem ground_no_core (S : Lifted B) (z : Q) (hm : 0 < B.m) (hb : B.b ≠ 0) :
    groundDelta S z ∉ polys :=
  no_core (weight_ne z) (cubicFactor_ne B hm hb) (S.low_cubic z)

/-- Honest finite scalar cutoffs. Each evaluates the actual correction at
the projected field, and eventually agrees with it on any fixed smooth field. -/
def groundCut (B : Theory) (z : Q) (s : Finset R) : P :=
  projected (Projection.onto s) (nu z) (cubicFactor B)

theorem groundCut_apply (S : Lifted B) (z : Q) (s : Finset R) (x : R) :
    (groundCut B z s).val x = groundDelta S z ((Projection.onto s).map x) :=
  (S.low_cubic z _).symm

theorem groundCut_eventually (S : Lifted B) (z : Q) (x : R) :
    ∀ᶠ s : Finset R in atTop, (groundCut B z s).val x = groundDelta S z x := by
  filter_upwards [eventually_fixes x] with s hs
  rw [groundCut_apply S,hs]

theorem groundCut_diverge (B : Theory) (z : Q) (hm : 0 < B.m) (hb : B.b ≠ 0)
    (u : Finset R → Space) (hu : ∀ s, Invisible (u s)) :
    Tendsto (fun s => ‖embed (groundCut B z s) - u s‖^2) atTop atTop :=
  projected_diverge (weight_ne z) (cubicFactor_ne B hm hb) u hu

theorem groundCut_no_weak (B : Theory) (z : Q) (hm : 0 < B.m) (hb : B.b ≠ 0)
    (u : Finset R → Space) (hu : ∀ s, Invisible (u s)) :
    ¬∃ ψ : Space, ∀ p : P, Tendsto (fun s => ⟪embed p,embed (groundCut B z s) - u s⟫_ℂ)
      atTop (𝓝 ⟪embed p,ψ⟫_ℂ) :=
  projected_no_weak (weight_ne z) (cubicFactor_ne B hm hb) u hu

#print axioms ground_third
#print axioms ground_no_vector
#print axioms ground_no_core
#print axioms groundCut_apply
#print axioms groundCut_eventually
#print axioms groundCut_diverge
#print axioms groundCut_no_weak
end ADM.Quantum.HalfFock.WhiteCubic
