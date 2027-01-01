import TorusStripeReadTicks
import TorusStripeReadOverlap

/-! # A neutral quantum clock launched on genuinely inhomogeneous stripe data -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Stripe
open TorusSpace Filter Set Finset
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1300000
set_option maxRecDepth 4800
open LatticeCharge (Site)
open AntiWick.Infinite (AllMode embed neutral)
open AntiWick.Infinite.Packet (Labels Localized Initialized)
open TorusQuantum (Mode)
open Clip (Window)
variable {s a H p : ℝ} {u : Atlas s (-4*H)} {d : State}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {w : Window u a} {S : Finset Site}
open Osgood
open AntiWick (Invariant turn)
open AntiWick.Infinite.Packet.Chart (canonical)
open AntiWick.Infinite
variable {α : Labels} {D : Detector} {P : Probe (Mode S)}
  {f : Labels → ℝ} {g : (Mode S → ℂ) → ℝ} {r : ℝ}

variable {ψ : Preparation}

open MeasureTheory
open scoped InnerProductSpace ComplexConjugate
variable {B : ℝ → Detector} {L : ℝ} {τ η : ℝ → ℝ} {v : ↥AntiWick.Infinite.neutral}

/-- Exact first-order calibration, one-shot time estimation, and separation of
physical rays. All observations use one instrument independent of x. -/
structure Decodes (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (p b : ℝ) (B : ℝ → Detector) : Prop where
  slope : Tendsto (fun h => deriv (mean β ρ w (input β ρ s H p) (B h) h) 0)
    (𝓝[>] 0) (𝓝 (calibration s H p))
  probability : ∀ h > 0, ∀ x : ℝ, IsProbabilityMeasure
    (outcome β ρ w (input β ρ s H p) B (calibration s H p) (fun l => l ^ b) h x)
  decode : ∀ ε > 0, ∀ R : ℝ,
    TendstoUniformlyOn (fun h x => (outcome β ρ w (input β ρ s H p) B
      (calibration s H p) (fun l => l ^ b) h x).real (miss x ε))
      (fun _ => 0) (𝓝[>] 0) (Set.Icc (-R) R)
  orthogonal : ∀ x y : ℝ, x ≠ y →
    Tendsto (fun h : ℝ => ⟪packetState β ρ w (input β ρ s H p) h (h ^ b*x),
      packetState β ρ w (input β ρ s H p) h (h ^ b*y)⟫_ℂ) (𝓝[>] 0) (𝓝 0)

theorem decodes_of_schedule {b : ℝ} (h : Fits a s H p) (hn : p ≠ 0)
    (q : Schedule β ρ w (input β ρ s H p) (calibration s H p) B (fun l => l ^ b) η) :
    Decodes β ρ w p b B := by
  have hl := input_localized β ρ (h.inside w)
  have hc := calibration_pos u hn
  exact ⟨q.initial_rate hl,fun _ hh => outcome_probability β ρ w hl _ _ _ hh,
    fun _ he => q.uniform_miss hc hl he,fun _ _ he => q.separated hc hl he⟩

/-- One fixed detector, with no cutoff on the state space or on the Hamiltonian.
Its resolution can be chosen as small as the two polarization sites. -/
theorem quantum_clock (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (h : Fits a s H p) (hp : SmallWave p) (hn : p ≠ 0) (hS : stripeSites ⊆ S) :
    0 < calibration s H p ∧
    (∀ l > 0, ‖input β ρ s H p l‖ = 1) ∧
    Tendsto (fun l => ‖quantized β (clock β ρ w) l (input β ρ s H p l)‖)
      (𝓝[>] 0) (𝓝 0) ∧
    (∃ δ : ℝ, 0 < δ ∧ δ < a ∧ ∀ᶠ l in 𝓝[>] (0:ℝ),
      Resolves (calibration s H p) δ
        (mean β ρ w (input β ρ s H p) (sensor β ρ w S) l)) ∧
    ∀ b : ℝ, 0 < b → b < 1/2 → Decodes β ρ w p b (fun _ => sensor β ρ w S) := by
  have hl := input_localized β ρ (h.inside w)
  refine ⟨calibration_pos u hn,hl.unit,full_concentration w h hl,
    resolving w h hp hn hS hl,fun b hb hb' => ?_⟩
  obtain ⟨η,hη⟩ := power_fixed β ρ w h hp hS hb hb'
  exact decodes_of_schedule h hn hη

/-- A refinement can instead approach the fully unprojected initial detector
in operator norm. The derivative is taken before the h limit, for each sensor. -/
theorem refining_clock (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (h : Fits a s H p) (hp : SmallWave p) (hn : p ≠ 0) {b : ℝ} (hb : 0 < b) (hb' : b < 1/2) :
    ∃ R : ℝ → Finset Site, (∀ l, stripeSites ⊆ R l) ∧ Tendsto R (𝓝[>] 0) atTop ∧
      Tendsto (fun l => ‖quantized β (sensor β ρ w (R l)) l - quantized β (clock β ρ w) l‖)
        (𝓝[>] 0) (𝓝 0) ∧
      Decodes β ρ w p b (fun l => sensor β ρ w (R l)) := by
  obtain ⟨R,η,hR,hl,he,hq⟩ := power_refining β ρ w h hp hb hb'
  exact ⟨R,hR,hl,he,decodes_of_schedule h hn hq⟩

/-- In every admissible launch window these clocks exist at arbitrarily small
nonzero amplitudes, without a solution assumption for the classical PDE. -/
theorem arbitrarily_small (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a) :
    ∀ᶠ p in 𝓝[≠] (0:ℝ), Fits a s H p ∧ SmallWave p ∧ p ≠ 0 ∧
      0 < calibration s H p ∧ ∀ b : ℝ, 0 < b → b < 1/2 →
        Decodes β ρ w p b (fun _ => sensor β ρ w stripeSites) := by
  filter_upwards [(fits_near w).filter_mono nhdsWithin_le_nhds,
    small_near.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with p h hp hn
  have hn' : p ≠ 0 := hn
  have e := quantum_clock β ρ w h hp hn' (Finset.Subset.refl stripeSites)
  exact ⟨h,hp,hn',e.1,e.2.2.2.2⟩

#print axioms quantum_clock
#print axioms refining_clock
#print axioms arbitrarily_small

end ADM.Quantum.TorusAtlas.Stripe
