import SliceRestartReading

/-! # Velocities after a restart, in the physical Heisenberg picture -/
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
open Osgood (clockK bracket)
open AntiWick.Infinite.Packet.Chart (quantum_hbar)
open Kick (pulse rate)

variable {S : Finset Site} {B : Detector} {H : Probe (Mode S)}

/-- The launch vector on slice r, transported back to the initial Hilbert picture. -/
def back (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (ψ : ℝ → ↥neutral) (h r : ℝ) := (path β ρ w h).U h⁻¹ r 0 (ψ h)

theorem back_norm (hp : Localized α ψ) (hh : 0 < h) :
    ‖back β ρ w ψ h r‖ = 1 := by rw [back,TorusUnitary.Path.U_norm,hp.unit h hh]

theorem velocity_near (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (hp : Localized α ψ) (ha : Fixed α) (hg : BddTwo H) (hl : B.Lifts (embed S) H)
    (hη : 0 < η) :
    Near (fun h r t =>
      let x := back β ρ w ψ h r
      ‖velocity (path β ρ w h) h (B.dilate (Real.sqrt h)).act t x -
        (fullBracket (unitFrame β) ρ w 0 hg α : ℂ) • x‖ < η) := by
  obtain ⟨M,hM⟩ := classicalRate_bound β ρ w hg hl
  let F := classicalRate β ρ w hg hl
  have hr := reading β ρ w hp ha F (fullBracket_joint (unitFrame β) ρ w hg) hM (half_pos hη)
  obtain ⟨A,hA⟩ := physical_bracket β ρ w hg hl
  have hh := (atPlanck_limit β).const_mul A
  rw [mul_zero] at hh
  have hs : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h ∧ A*(atPlanck β h).hbar < η/2 :=
    by filter_upwards [self_mem_nhdsWithin,hh.eventually (gt_mem_nhds (half_pos hη))] with h h₁ h₂ using ⟨h₁,h₂⟩
  refine (hr.and (Near.planck hs)).mono ?_
  rintro h r t ⟨he,hh',hA'⟩
  let Z := (F t).dilate (atPlanck β h).unit
  have hb := (instant β ρ w B h t - Z.act).le_of_opNorm_le
    (hA _ (atPlanck_width β h) t) (state β ρ w ψ h r t)
  rw [ContinuousLinearMap.sub_apply,state_norm hp hh',mul_one] at hb
  dsimp only
  rw [velocity_instant _ _ _ _ hh',back,view_error,TorusUnitary.Path.U_cocycle]
  have hu : (atPlanck β h).unit = Real.sqrt h := by rw [atPlanck_pos β hh']; rfl
  dsimp only at he
  rw [← hu] at he
  exact (norm_sub_le_norm_sub_add_norm_sub _ (Z.act (state β ρ w ψ h r t)) _).trans_lt
    ((add_lt_add (hb.trans_lt hA') he).trans_eq (add_halves η))

theorem vacuum_velocity (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (j : Fin 5) (hη : 0 < η) :
    Near (fun h r t => ‖rate β ρ w j h t (back β ρ w (fun _ => vacuum) h r)‖ < η) := by
  have h0 : Fixed 0 := by intro i v; funext k; simp [turn]
  let b := a⁻¹ • shearX ρ
  have hr := velocity_near β ρ w vacuum_localized h0 (shearProbe_smooth zero_lt_one j b)
    (shearDetector_lifts zero_lt_one j b) hη
  obtain ⟨_,_,_,_,_,_,e,tr⟩ := Osgood.vacuum_barrier β ρ w w.pos.le le_rfl
  refine hr.mono fun h r t he => ?_
  dsimp only at he
  rw [Kick.vacuum_bracket e tr w.pos j (by simpa using w.pos.le),Complex.ofReal_zero,
    zero_smul,sub_zero] at he
  exact he

theorem pulse_velocity (q : Launch u a j p T ε γ) (w : Window u a) (hb : WaveBounds u a)
    (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (hη : 0 < η) :
    Near (fun h r t =>
      let x := back β ρ w (fun k => pulse a ρ j k p vacuum) h r
      ‖rate β ρ w j h t x - ((2 * speed u a j p : ℝ) : ℂ) • x‖ < η) := by
  have ht : |(0:ℝ)| ≤ T := by simpa using q.duration.le
  have hα : Fixed (label β ρ γ 0) := q.segment.fixed_label β ρ ht
  have hp := Kick.pulse_localized q w.pos β ρ
  let b := a⁻¹ • shearX ρ
  have hr := velocity_near β ρ w hp hα (shearProbe_smooth zero_lt_one j b)
    (shearDetector_lifts zero_lt_one j b) hη
  obtain ⟨D,hD,C,hC,h9⟩ := q.segment.nine w hb
  obtain ⟨F,_,e,v⟩ := (q.segment.path w hb).barrier (q.segment.regular w) hD hC h9 β ρ
  have tr : Osgood.Track T F (label β ρ γ) := v.barrier_track e
  have he : fullBracket (unitFrame β) ρ w 0 (shearProbe_smooth zero_lt_one j b)
      (label β ρ γ 0) = 2 * speed u a j p := by
    rw [pointer_bracket q e tr hp ht,(pointer_derivative q ht).deriv,q.clock.initial,
      speed,TorusAtlas.Homogeneous.initialSpeed]
    ring
  rw [he] at hr
  exact hr

#print axioms velocity_near
#print axioms vacuum_velocity
#print axioms pulse_velocity
end ADM.Slice.Restart
