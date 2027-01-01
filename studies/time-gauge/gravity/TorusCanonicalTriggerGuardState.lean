import TorusCanonicalTriggerGuardLimit
/-! # Retain the output state when withholding probes on timeout -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Trigger
open Filter Set Successive
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick.Infinite (neutral End)
open ADM.Slice (X)
open ADM.Slice.Tidal
open Smear (Profile)
open Measurement (epoch)
open Pair.Sample (IsPOVM ev ev_eq)
open Spectrum (ArrayClock Protocol displacement_pos)
open Spectrum.Spectator (SilentShift pairKick)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window continuum)
open Fock.Lift (Reserve)
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1800000
variable {s c a δ σ ε C h : ℝ} {p : Profile δ} {q : Profile σ} {b d : Slot}
  {K Y : Set Fock.Space} {y : X}
  {E : Fock.Lift.Scheme} {u : Atlas s c}
  {ρ : TorusQuantum.Width} {w : Window u a} {J : Reserve E} {D : Layout J}
  {P : Apparatus ρ w D} {L : ArrayClock p b s c a}
  {R : Protocol P L Y} {N : ℝ → ℕ}
variable {n k : ℕ} {β : ScaleTT.Frame} {x : Fock.Space} {l v : ℝ}
  {r t : Reading a} {g : ℕ → Reading a} {f : ℕ → ℕ → Reading a}

private theorem diff_sq (x y : ↥neutral) :
    ‖x-y‖^2 ≤ 2*(‖x‖^2+‖y‖^2) := by
  have h := pow_le_pow_left₀ (norm_nonneg (x-y)) (norm_sub_le x y) 2
  nlinarith only [h,sq_nonneg (‖x‖-‖y‖)]

/-- Error on the whole vector-valued tree, including all failures to
trigger. No uniform estimate on the normalized state on a rare path. -/
theorem Accurate.guard_state (H : Accurate R n q d y h β r t l v k g f x ε) :
    ∑ o, ‖guarded R n q d y h β r t l v k g f o (R.live h β (g 0) x) -
      post R q d y h β r t l v k g f x o‖^2 < 8*ε + 2*ε^2 := by
  let v₀ := R.live h β (g 0) x
  let G (o : Reports R h k) := guarded R n q d y h β r t l v k g f o v₀
  let U (o : Reports R h k) := run R n q d y h β r t l v k g f o v₀
  let Y (o : Reports R h k) := post R q d y h β r t l v k g f x o
  let m (o : Reports R h k) := missed r t (spacing a k) k g f o.1.1 o.2.1
  have hx : ∑ o, ‖G o‖^2 * m o < ε := by
    have ht := H.timing
    rw [← guarded_alarms] at ht
    simp only [weight,born] at ht
    exact ht
  have hy : ∑ o, ‖U o‖^2 * m o < ε := by
    have ht := H.timing
    simp only [alarms,prob,born] at ht
    exact ht
  have hd : ∑ o, ‖G o-U o‖^2 < 2*(ε+ε) := by
    refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_left (add_lt_add hx hy) (by norm_num : (0:ℝ)<2))
    rw [← Finset.sum_add_distrib,Finset.mul_sum]
    refine Finset.sum_le_sum fun o _ => ?_
    unfold m missed
    split
    · next ht =>
        have hgo : G o = U o := by simp only [G,U,guarded,if_pos ht.1.1,if_pos (And.intro ht.1.1 ht.2.1)]
        simp [hgo]
    · rw [mul_one,mul_one]; exact diff_sq _ _
  have hδ : ∑ o, ‖U o - Y o‖^2 < ε^2 := H.state
  rw [show 8*ε+2*ε^2=2*(2*(ε+ε)+ε^2) by ring]
  refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_left (add_lt_add hd hδ) (by norm_num : (0:ℝ)<2))
  rw [← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum fun o _ => ?_
  have hr := diff_sq (G o-U o) (Y o-U o)
  rw [sub_sub_sub_cancel_right,norm_sub_rev (Y o)] at hr
  exact hr

#print axioms Accurate.guard_state

end ADM.Quantum.Osgood.Quadratic.Canonical.Trigger
