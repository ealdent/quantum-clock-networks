import TorusOrbitFlowTube

/-! # Recovering initial energy from the charge-projected packet preparation -/
noncomputable section
namespace ADM.Quantum.Osgood
open Filter Set MeasureTheory
open scoped Topology Uniformity InnerProductSpace ComplexConjugate
open AntiWick (Fock Invariant turn)
open AntiWick.Infinite (AllMode neutral component End)
open AntiWick.Infinite.Packet (Labels Localized Initialized)
open TorusAtlas (Atlas Ball Coord)
open TorusAtlas.Clip (Window)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1100000
variable {F G U : ℝ → Detector} {T D C a s c : ℝ}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {u : Atlas s c}
  {w : Window u a} {α : ℝ → Labels} {ψ : ℝ → ↥neutral}

open AntiWick.Infinite

/-- Positive h uses the physical frame with unit sqrt(h). The extension
at nonpositive h is irrelevant to all limits. -/
def atPlanck (β : ScaleTT.Frame) (h : ℝ) : ScaleTT.Frame :=
  if hh : 0 < h then Packet.Chart.quantumFrame β hh else β

theorem atPlanck_pos (β : ScaleTT.Frame) {h : ℝ} (hh : 0 < h) :
    atPlanck β h = Packet.Chart.quantumFrame β hh := dif_pos hh

theorem atPlanck_width (β : ScaleTT.Frame) (h : ℝ) : (atPlanck β h).width = β.width := by
  unfold atPlanck
  split <;> rfl

theorem atPlanck_limit (β : ScaleTT.Frame) :
    Tendsto (fun h => (atPlanck β h).hbar) (𝓝[>] 0) (𝓝 0) := by
  have e : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  refine e.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  rw [atPlanck_pos β (show 0 < h from hh),Packet.Chart.quantum_hbar]
theorem Comparison.target_continuous (p : Comparison T D C β ρ w F G)
    {t : ℝ} (ht : |t| ≤ T) : Continuous (F t).value := by
  refine continuous_iff_continuousAt.mpr fun z => Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨B,V,R,M,h⟩ := p.cylinders (ε/3) (by positivity)
  obtain ⟨H,hH,hB,_⟩ := h.transport t ht
  have hbc : Continuous (B t).value := by
    have hp : Continuous (fun y : Labels => y ∘ embed R) := continuous_pi fun i =>
      continuous_apply (embed R i)
    rw [show (B t).value = H.value ∘ (fun y => y ∘ embed R) from funext hB]
    exact (Complex.continuous_re.comp hH.contDiff.continuous).comp hp
  filter_upwards [hbc.continuousAt.eventually (Metric.ball_mem_nhds ((B t).value z)
    (show 0 < ε/3 by positivity))] with y hy
  have hs := Metric.mem_ball.mp hy
  rw [Real.dist_eq] at hs
  refine (dist_triangle4 _ ((B t).value y) ((B t).value z) _).trans_lt ?_
  simp only [Real.dist_eq]
  rw [abs_sub_comm ((B t).value z)]
  linarith only [hs,h.value_error t ht y,h.value_error t ht z]

theorem husimi_expect (B : Detector) (h : ℝ) (v : ↥neutral) :
    expect (B.dilate (Real.sqrt h)).act v = Packet.husimi v h B.value := by
  have e : (Packet.husimi v h B.value : ℂ) = ⟪v,(B.dilate (Real.sqrt h)).act v⟫_ℂ :=
    Packet.husimi_eq B.value B.measurable B.bounded B.invariant v h
  exact congrArg Complex.re e.symm

theorem Comparison.packet_initial (p : Comparison T D C β ρ w F G)
    {z : Labels} (ht : 0 ≤ T) (hp : Localized z ψ) (hz : (F 0).value z = 0) :
    Tendsto (fun h => expect ((F 0).dilate (atPlanck β h).unit).act (ψ h))
      (𝓝[>] 0) (𝓝 0) := by
  have e := hp.husimi_limit _ (F 0).measurable (F 0).bounded (F 0).invariant
    (p.target_continuous (t:=0) (by rwa [abs_zero])).continuousAt
  rw [hz] at e
  refine e.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  rw [atPlanck_pos β (show 0 < h from hh)]
  exact (husimi_expect (F 0) h _).symm

#print axioms Comparison.target_continuous
#print axioms Comparison.packet_initial
end ADM.Quantum.Osgood
