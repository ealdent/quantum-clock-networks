import SliceRestartVelocity

/-! # Restarted, signed contrast down to arbitrarily small time gaps -/
noncomputable section
namespace ADM.Slice.Restart
open Quantum Filter Set
open scoped Topology Real InnerProductSpace ComplexConjugate
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open AntiWick (turn Invariant)
open AntiWick.Infinite (neutral AllMode End embed vacuum vacuum_unit)
open AntiWick.Infinite.Packet (Labels Localized vacuum_localized)
open LatticeCharge (Site)
open TorusQuantum (Mode)
open Motion (Launch WaveBounds label)
open Motion.Readout (meter speed speed_pos)
open Osgood (Detector Probe BddTwo expect expect_centered expect_le atPlanck atPlanck_pos
  atPlanck_width atPlanck_limit unitFrame classicalRate fullBracket classicalRate_bound
  fullBracket_joint physical_bracket shearDetector_lifts shearProbe_smooth shearX)
open Sharp.Free (path)
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3900
set_option maxHeartbeats 1400000
variable {s c a T p ε η δ h r t L : ℝ} {u : Atlas s c}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {w : Window u a}
  {j : Fin 5} {γ : ℝ → TorusAtlas.State} {α : Labels} {ψ : ℝ → ↥neutral}

open Kick (future contrast pulse rate)

def response (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (j : Fin 5) (p h r t : ℝ) :=
  contrast a ρ j h p (atSlice (path β ρ w h) h r t (meter a ρ j h))

/-- In the original time-zero picture both preparations are pulled back from r. -/
theorem response_eq (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (j : Fin 5) (p h r t : ℝ) :
    response β ρ w j p h r t =
      expect (future β ρ w j h t) (back β ρ w (fun k => pulse a ρ j k p vacuum) h r) -
      expect (future β ρ w j h t) (back β ρ w (fun _ => vacuum) h r) := by
  rw [back,back,future,expect_initial,expect_initial]
  rfl

theorem response_zero (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (j : Fin 5) (p : ℝ) (hh : 0 < h) (r : ℝ) : response β ρ w j p h r r = 0 := by
  rw [response,atSlice,TorusUnitary.Path.U_self,one_mul,mul_one,Kick.contrast_zero w.pos ρ j hh]

def slope (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (j : Fin 5) (p h r t : ℝ) :=
  expect (rate β ρ w j h t) (back β ρ w (fun k => pulse a ρ j k p vacuum) h r) -
  expect (rate β ρ w j h t) (back β ρ w (fun _ => vacuum) h r)

theorem response_derivative (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (j : Fin 5) (p h r t : ℝ) :
    HasDerivAt (response β ρ w j p h r) (slope β ρ w j p h r t) t := by
  rw [show response β ρ w j p h r = _ from funext (response_eq β ρ w j p h r)]
  exact (view_expect_deriv (path β ρ w h) h (meter a ρ j h)
    (back β ρ w (fun k => pulse a ρ j k p vacuum) h r) t).sub
    (view_expect_deriv (path β ρ w h) h (meter a ρ j h)
      (back β ρ w (fun _ => vacuum) h r) t)

theorem slope_near (q : Launch u a j p T ε γ) (w : Window u a) (hb : WaveBounds u a)
    (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (hη : 0 < η) :
    Near (fun h r t => |slope β ρ w j p h r t - 2 * speed u a j p| < η) := by
  refine ((pulse_velocity q w hb β ρ (half_pos hη)).and
    ((vacuum_velocity β ρ w j (half_pos hη)).and (Near.planck
      (q:=fun h => 0 < h) self_mem_nhdsWithin))).mono ?_
  rintro h r t ⟨hm,hv,hh⟩
  have hp := expect_centered (rate β ρ w j h t)
    (back_norm (β:=β) (ρ:=ρ) (w:=w) (r:=r) (Kick.pulse_localized q w.pos β ρ) hh)
    (2 * speed u a j p)
  have h0 := expect_centered (rate β ρ w j h t)
    (back_norm (β:=β) (ρ:=ρ) (w:=w) (r:=r) vacuum_localized hh) 0
  rw [Complex.ofReal_zero,zero_smul,sub_zero,sub_zero] at h0
  rw [slope,sub_right_comm]
  exact (abs_sub _ _).trans_lt
    ((add_lt_add (hp.trans_lt hm) (h0.trans_lt hv)).trans_eq (add_halves η))

/-- A common error bound relative to the separation, even if both query times depend on h. -/
theorem secant (q : Launch u a j p T ε γ) (w : Window u a) (hb : WaveBounds u a)
    (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (hη : 0 < η) :
    Near (fun h r t =>
      |response β ρ w j p h r t - 2 * speed u a j p * (t-r)| ≤ η * |t-r|) := by
  obtain ⟨D,hD,hp⟩ := slope_near q w hb β ρ hη
  refine ⟨D,hD,?_⟩
  filter_upwards [self_mem_nhdsWithin,hp] with h hh he r t hr ht
  let k := 2 * speed u a j p
  let f (z : ℝ) := response β ρ w j p h r z - k * (z-r)
  have hf (z : ℝ) : HasDerivAt f (slope β ρ w j p h r z - k) z := by
    have hd : HasDerivAt (fun x : ℝ => k * (x-r)) k z := by
      simpa only [mul_one] using ((hasDerivAt_id' z).sub_const r).const_mul k
    exact (response_derivative β ρ w j p h r z).sub hd
  have hn := (convex_Icc (-D) D).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f:=f) (f':=fun z => slope β ρ w j p h r z - k) (C:=η)
    (fun z _ => (hf z).hasDerivWithinAt)
    (fun z hz => by rw [Real.norm_eq_abs]; exact (he r z hr (abs_le.mpr hz)).le)
    (abs_le.mp hr) (abs_le.mp ht)
  have hr' : f r = 0 := by
    unfold f
    rw [response_zero β ρ w j p hh,sub_self,mul_zero,sub_zero]
  rw [hr',sub_zero,Real.norm_eq_abs,Real.norm_eq_abs] at hn
  exact hn

theorem response_floor (q : Launch u a j p T ε γ) (w : Window u a) (hb : WaveBounds u a)
    (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (hL : L < 2 * speed u a j p) :
    Near (fun h r t => L * |t-r| ≤ |response β ρ w j p h r t|) := by
  refine (secant q w hb β ρ (sub_pos.mpr hL)).mono fun h r t he => ?_
  have hi := abs_sub_abs_le_abs_sub (2 * speed u a j p * (t-r)) (response β ρ w j p h r t)
  rw [abs_sub_comm (2 * speed u a j p * (t-r)),abs_mul,
    abs_of_pos (mul_pos (by norm_num) (speed_pos w.pos q.clock))] at hi
  linarith only [he,hi]

#print axioms response_derivative
#print axioms slope_near
#print axioms secant
#print axioms response_floor
end ADM.Slice.Restart
