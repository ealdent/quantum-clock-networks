import SliceSpeedPointer

/-! # Uniform instantaneous and pairwise rates on one prepared packet -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology
open Quantum
open Quantum.TorusAtlas (Atlas Gauge shearUnit)
open Quantum.TorusAtlas.Clip (Window)
open Quantum.TorusAtlas.Homogeneous (reading signal initialSpeed field field_smooth)
open Quantum.Motion (Launch WaveBounds label)
open Quantum.Motion.Readout (detector meter pointer speed speed_pos)
open Quantum.Sharp.Free (path U_eq_packet)
open Quantum.AntiWick.Infinite (neutral physical_norm embed)
open Quantum.AntiWick.Infinite.Packet (Labels Localized)
open Quantum.AntiWick.Infinite.Packet.Chart (quantum_hbar)
open Quantum.Osgood (Detector Barrier Track Probe BddTwo UniformZero classicalRate
  classicalRate_bound fullBracket fullBracket_joint physical_bracket unitFrame packetState
  packetState_norm atPlanck atPlanck_pos atPlanck_width atPlanck_limit clockK clockU bracket
  shearProbe_smooth shearDetector_lifts shearX)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 1300000

variable {s c a T ε δ p r t h : ℝ} {u : Atlas s c}
  {γ : ℝ → TorusAtlas.State} {j : Fin 5} {w : Window u a}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {ψ : ℝ → ↥neutral}

open Quantum.Osgood (expect expect_centered expect_le)
open Quantum.TorusUnitary (Path)
attribute [local instance] Quantum.TorusUnitary.Path.realE

section General
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {Y : E →L[ℂ] E} {x : E} {L M : ℝ}

theorem view_expect_deriv (A : Path E) (h : ℝ) (Y : E →L[ℂ] E) (x : E) (t : ℝ) :
    HasDerivAt (fun z => expect (view A h Y z) x) (expect (velocity A h Y t) x) t := by
  let J := ContinuousLinearMap.restrictScalarsL ℂ E E ℝ ℝ
  have hv := (J.hasFDerivAt.comp_hasDerivAt t (view_deriv A h Y t)).clm_apply
    (hasDerivAt_const t x)
  simp only [map_zero,add_zero] at hv
  have he := (hasDerivAt_const t x).inner ℂ hv
  rw [inner_zero_left,add_zero] at he
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t he

theorem view_expect_increase (A : Path E)
    (he : ∀ z : ℝ, |z| ≤ T → L ≤ expect (velocity A h Y z) x)
    (hr : |r| ≤ T) (ht : |t| ≤ T) (hrt : r ≤ t) :
    L * (t - r) ≤ expect (view A h Y t) x - expect (view A h Y r) x := by
  let f (z : ℝ) := expect (view A h Y z) x
  have hf (z : ℝ) : HasDerivAt f (expect (velocity A h Y z) x) z :=
    view_expect_deriv A h Y x z
  have hc : ContinuousOn f (Icc (-T) T) := fun z _ =>
    (hf z).continuousAt.continuousWithinAt
  have hd : DifferentiableOn ℝ f (interior (Icc (-T) T)) :=
    fun z _ => (hf z).differentiableAt.differentiableWithinAt
  refine (convex_Icc _ _).mul_sub_le_image_sub_of_le_deriv hc hd ?_
    r (abs_le.mp hr) t (abs_le.mp ht) hrt
  intro z hz
  rw [(hf z).deriv]
  exact he z (abs_le.mpr (show z ∈ Icc (-T) T from interior_subset hz))

theorem view_expect_floor (A : Path E)
    (hh : 0 < h) (hY : IsSelfAdjoint Y) (hx : ‖x‖ = 1)
    (hM : 0 < M) (hA : ‖A.H t‖ ≤ M) (hL : 0 ≤ L)
    (he : L ≤ expect (velocity A h Y t) x) :
    L ≤ ‖velocity A h Y t‖ ∧
      L^2 / (2*M) * h ≤
        ‖view A h Y t * velocity A h Y t - velocity A h Y t * view A h Y t‖ := by
  have hv := expect_le (B := velocity A h Y t) (R := 0) hx.le (le_refl _)
  rw [sub_zero,show expect (0 : E →L[ℂ] E) x = 0 by simp [expect],sub_zero] at hv
  have hn := he.trans ((le_abs_self _).trans hv)
  refine ⟨hn,?_⟩
  rw [div_mul_eq_mul_div,mul_comm (L^2),div_le_iff₀' (by positivity)]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL hn 2) hh.le).trans
    ((velocity_bound A hh hY t).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hA (by norm_num)) (norm_nonneg _)))

end General

/-- Any fixed slope strictly below the calibrated lower speed is attained
simultaneously on the whole segment, for each localized preparation. -/
theorem meter_expect_floor (q : Launch u a j p T ε γ) (w : Window u a) (hb : WaveBounds u a)
    (hp : Localized (label β ρ γ 0) ψ) {L : ℝ} (hL : L < speed u a j p) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ t : ℝ, |t| ≤ T →
      L ≤ expect (velocity (path β ρ w h) h (meter a ρ j h) t) (ψ h) := by
  have he := meter_velocity_limit q w hb hp _ (sub_pos.mpr hL)
  filter_upwards [self_mem_nhdsWithin,he] with h hh hv t ht
  have hn := (expect_centered (velocity (path β ρ w h) h (meter a ρ j h) t)
    (hp.unit h hh) (deriv (pointer u a γ j) t)).trans_lt (lt_of_abs_lt (hv t ht))
  linarith only [(abs_lt.mp hn).1,pointer_forward q w.pos ht]

/-- Uniform separation down to arbitrarily short time differences at fixed
small h. The same prepared packet and detector certify every pair. -/
theorem meter_increase (q : Launch u a j p T ε γ) (w : Window u a) (hb : WaveBounds u a)
    (hp : Localized (label β ρ γ 0) ψ) {L : ℝ} (hL : L < speed u a j p) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ r t : ℝ, |r| ≤ T → |t| ≤ T → r ≤ t →
      let A := path β ρ w h
      let Y := meter a ρ j h
      L * (t - r) ≤ expect (view A h Y t) (ψ h) - expect (view A h Y r) (ψ h) ∧
      L * (t - r) ≤ ‖view A h Y t - view A h Y r‖ := by
  filter_upwards [self_mem_nhdsWithin,meter_expect_floor q w hb hp hL]
    with h hh he r t hr ht hrt
  have hm := view_expect_increase (path β ρ w h) he hr ht hrt
  exact ⟨hm,hm.trans ((le_abs_self _).trans (expect_le (hp.unit h hh).le (le_refl _)))⟩

#print axioms view_expect_deriv
#print axioms view_expect_increase
#print axioms view_expect_floor
#print axioms meter_expect_floor
#print axioms meter_increase

end ADM.Slice
