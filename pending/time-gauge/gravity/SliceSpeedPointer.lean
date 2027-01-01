import SliceSpeedBase

/-! # The actual pointer and its instantaneous derivative, including both endpoints -/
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

/-- The calibration is by the exact normalized metric, in logarithmic scale time. -/
theorem pointer_derivative (q : Launch u a j p T ε γ) (ht : |t| ≤ T) :
    HasDerivAt (pointer u a γ j) (a⁻¹ * u.velocity (γ t) (shearUnit j)) t :=
  (q.clock.signal_deriv j (q.inside ht)).const_mul _

theorem pointer_forward (q : Launch u a j p T ε γ) (ha : 0 < a) (ht : |t| ≤ T) :
    speed u a j p ≤ deriv (pointer u a γ j) t := by
  rw [(pointer_derivative q ht).deriv]
  exact mul_le_mul_of_nonneg_left (q.clock.rates t (q.inside ht)).1 (inv_pos.mpr ha).le

theorem pointer_derivative_continuous (q : Launch u a j p T ε γ) :
    ContinuousOn (deriv (pointer u a γ j)) (Icc (-T) T) := by
  let slot : TorusAtlas.State →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj j).comp (TorusAtlas.hIn.comp TorusAtlas.xIn)
  refine ContinuousOn.congr (f := fun t => a⁻¹ * slot (field u (γ t))) ?_ ?_
  · intro t ht
    have hi := q.inside (abs_le.mpr ht)
    have he := (field_smooth (q.clock.inside t hi)).continuousAt.comp
      (q.clock.ode t hi).continuousAt
    exact (continuousAt_const.mul
      (slot.continuous.continuousAt.comp (f := fun r => field u (γ r)) he)).continuousWithinAt
  · intro t ht
    rw [(pointer_derivative q (abs_le.mpr ht)).deriv,
      ← ((q.clock.rate (q.inside (abs_le.mpr ht))).shear j).1]
    rfl

/-- The Hamiltonian identity on the interior and continuity on the closed
segment identify the classical bracket even at the two observation endpoints. -/
theorem pointer_bracket (q : Launch u a j p T ε γ)
    {D C : ℝ} {F : ℝ → Detector} (e : Barrier T D C β ρ w F)
    (tr : Track T F (label β ρ γ)) (hp : Localized (label β ρ γ 0) ψ)
    (ht : |t| ≤ T) :
    fullBracket (unitFrame β) ρ w t (shearProbe_smooth zero_lt_one j (a⁻¹ • shearX ρ))
      (label β ρ γ t) = deriv (pointer u a γ j) t := by
  let L := a⁻¹ • shearX ρ
  let H := shearProbe_smooth zero_lt_one j L
  let f (r : ℝ) := fullBracket (unitFrame β) ρ w r H (label β ρ γ r)
  have hF := (fullBracket_joint (unitFrame β) ρ w H).comp_continuousOn
    ((continuousOn_id (s := Icc (-T) T)).prodMk tr.continuous)
  have hf : ContinuousOn f (Icc (-T) T) := hF
  have h : EqOn f (deriv (pointer u a γ j)) (Ioo (-T) T) := by
    intro r hr
    have hd := e.hamilton tr hp H (shearDetector_lifts zero_lt_one j L) (abs_lt.mpr hr)
    have hv : HasDerivAt (pointer u a γ j) (f r) r := by
      refine hd.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds hr] with v hv
      exact (Motion.Readout.exact_reading q.segment w.pos β ρ j (abs_lt.mpr hv).le).symm
    exact hv.deriv.symm
  have hT : -T ≠ T := (neg_lt_zero.mpr q.duration).trans q.duration |>.ne
  exact h.of_subset_closure hf (pointer_derivative_continuous q) Ioo_subset_Icc_self
    (closure_Ioo hT).symm.subset (abs_le.mp ht)

/-- In the infinite, translation-neutral Hilbert space the velocity itself,
on the same initial input at every t, recovers the classical pointer rate. -/
theorem meter_velocity_limit (q : Launch u a j p T ε γ) (w : Window u a)
    (hb : WaveBounds u a) (hp : Localized (label β ρ γ 0) ψ) :
    UniformZero (𝓝[>] 0) T (fun h t =>
      ‖velocity (path β ρ w h) h (meter a ρ j h) t (ψ h) -
        Complex.ofReal (deriv (pointer u a γ j) t) • ψ h‖) := by
  obtain ⟨D,hD,C,hC,h9⟩ := q.segment.nine w hb
  obtain ⟨F,_,e,v⟩ := (q.segment.path w hb).barrier (q.segment.regular w) hD hC h9 β ρ
  have tr : Track T F (label β ρ γ) := v.barrier_track e
  let L := a⁻¹ • shearX ρ
  have hl := rate_strong e tr hp (shearProbe_smooth zero_lt_one j L)
    (shearDetector_lifts zero_lt_one j L)
  intro δ hδ
  filter_upwards [hl δ hδ] with h he t ht
  rw [← pointer_bracket q e tr hp ht]
  exact he t ht

/-- The small-h bracket estimate and the direct large-h norm estimate
give a single uniform speed ceiling independent of h, t, and input state. -/
theorem meter_velocity_bound (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (w : Window u a) (j : Fin 5) :
    ∃ M : ℝ, 0 < M ∧ ∀ h : ℝ, 0 < h → ∀ t : ℝ,
      ‖velocity (path β ρ w h) h (meter a ρ j h) t‖ ≤ M := by
  let L := a⁻¹ • shearX ρ
  obtain ⟨M,hM,hm⟩ := rate_upper β ρ w (shearProbe_smooth zero_lt_one j L)
    (shearDetector_lifts zero_lt_one j L)
  refine ⟨max M (2 * pathPrice w),hM.trans_le (le_max_left _ _),fun h hh t => ?_⟩
  rcases le_total h 1 with he|he
  · exact (hm h hh he t).trans (le_max_left _ _)
  apply le_trans _ (le_max_right _ _)
  rw [velocity,norm_smul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hh),view_norm]
  have hk := path_bound β ρ w h t
  have hy := Motion.Readout.contraction a ρ j h
  refine (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ he)).trans ?_
  rw [two_mul]
  exact (norm_sub_le _ _).trans (add_le_add
    ((norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hy).trans hk))
    ((norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hy).trans hk)))

#print axioms pointer_derivative
#print axioms pointer_forward
#print axioms pointer_derivative_continuous
#print axioms pointer_bracket
#print axioms meter_velocity_limit
#print axioms meter_velocity_bound

end ADM.Slice
