import OscillatorADMDressed

/-! # Simultaneous finite probes of the dressed normal -/
noncomputable section
namespace ADM.Quantum.Response
open TorusSpace Filter
open scoped Topology InnerProductSpace
open HalfFock (P embed Space)
open HalfFock.Oscillator (generator)
open HalfFock.Oscillator.Profile (Positive Solution)
open HalfFock.Oscillator.Approx
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 2200

namespace WaveGraph
variable {m c : ℝ} {σ : R} {F : R → P} {Ψ : R → Space}

open HalfFock.Oscillator.Profile (state)
open HalfFock.Oscillator.Approx.Smoothing (CompactSet trial allowed compact_graph compact_image)
variable {S T : Set R}

variable {κ a b d Λ : ℝ} {u : Interaction}

/-- The test wave is chosen before the profile, lapse and continuation.
The large-scale threshold may depend on the latter three. -/
def DressedClosure (hm : 0 < m) (c a : ℝ) (u : Interaction) (Λ : ℝ)
    (Ψ : R → Space) : Prop :=
  ∀ S T : Set R, CompactSet S → CompactSet T → ∀ hp : ∀ σ ∈ S, Positive σ,
    ∀ ε : ℝ, 0 < ε → ∃ w : tests m, ∀ σ, ∀ h : σ ∈ S, ∀ r ∈ T, ∀ J,
      Extends hm (hp σ h) J → ‖J w.val - Ψ σ‖ < ε ∧
        ∀ᶠ t in atTop, ‖J (dressed t c a m u Λ r w.val)‖ < ε

theorem dressed_transfer (model : Model u κ b d) (branch : Branch Λ c) (phase : a*c = -4)
    (mass : κ = m^2 + rateH c^2) (hm : 0 < m) :
    DressedClosure hm c a u Λ Ψ ↔ CompactClosure hm c Ψ := by
  constructor
  · intro h S T f k hp ε he
    obtain ⟨w,e⟩ := h S T f k hp (ε/2) (by positivity)
    refine ⟨w,fun σ x r y => ?_⟩
    obtain ⟨J,hJ⟩ := extensions hm (hp σ x)
    obtain ⟨p,q⟩ := e σ x r y J hJ
    rw [hJ.input_eq hm _] at p
    have b := (dressed_action model branch phase mass hm _ hJ w r).norm
    exact ⟨p.trans (half_lt_self he),(le_of_tendsto b
      (q.mono fun _ z => z.le)).trans_lt (half_lt_self he)⟩
  intro h S T f k hp ε he
  obtain ⟨w,e⟩ := h S T f k hp ε he
  refine ⟨w,fun σ x r y J hJ => ?_⟩
  obtain ⟨p,q⟩ := e σ x r y
  rw [hJ.input_eq hm _]
  exact ⟨p,(dressed_action model branch phase mass hm _ hJ w r).norm.eventually
    (gt_mem_nhds q)⟩

theorem dressed_solution (model : Model u κ b d) (branch : Branch Λ c) (phase : a*c = -4)
    (mass : κ = m^2 + rateH c^2) (hm : 0 < m) (hc : rateH c ≠ 0) :
    DressedClosure hm c a u Λ Ψ ↔ Solution m (rateH c) Ψ :=
  (dressed_transfer model branch phase mass hm).trans (compact_solution hm hc)

/-- One ADM wave at each accuracy works for all finite families of
probes chosen subsequently. Every fixed family has a common scale
threshold. The threshold need not be uniform in the number of probes. -/
theorem simultaneous (model : Model u κ b d) (branch : Branch Λ c) (phase : a*c = -4)
    (mass : κ = m^2 + rateH c^2) (hm : 0 < m) (sol : Solution m (rateH c) Ψ)
    (h : CompactSet S) (k : CompactSet T) (hp : ∀ σ ∈ S, Positive σ) (ε : ℝ) (he : 0 < ε) :
    ∃ w : tests m, ∀ (ι : Type) [Finite ι], ∀ (σ r : ι → R) (J : ι → Wave →ₗ[ℂ] Space)
      (hs : ∀ i, σ i ∈ S), (∀ i, r i ∈ T) → (∀ i, Extends hm (hp _ (hs i)) (J i)) →
        ∀ᶠ t in atTop, ∀ i, ‖J i w.val - Ψ (σ i)‖ < ε ∧
          ‖J i (dressed t c a m u Λ (r i) w.val)‖ < ε := by
  obtain ⟨w,e⟩ := ((dressed_solution model branch phase mass hm sol.speed).mpr sol) S T h k hp ε he
  refine ⟨w,fun ι _ σ r J hs hr hJ => eventually_all.mpr (fun i => ?_)⟩
  obtain ⟨x,y⟩ := e _ (hs i) _ (hr i) _ (hJ i)
  exact y.mono fun _ a => ⟨x,a⟩

#print axioms dressed_transfer
#print axioms dressed_solution
#print axioms simultaneous
end WaveGraph
end ADM.Quantum.Response
