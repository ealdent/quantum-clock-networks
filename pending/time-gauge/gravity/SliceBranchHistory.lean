import SliceBranchHistoryCorrelation

/-! # Persistent two-time correlations of the physical shear -/

noncomputable section
namespace ADM.Slice.Branch.History
open Filter Set
open scoped Topology InnerProductSpace
open Quantum Quantum.Motion
open Quantum.AntiWick.Infinite (neutral)
open Quantum.AntiWick.Infinite.Packet (Localized)
open Quantum.TorusAtlas (Atlas)
open Quantum.TorusAtlas.Clip (Window)
open Quantum.Osgood (Detector UniformZero packetState clockU atPlanck)
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 3800
set_option maxHeartbeats 1450000

variable {s c a p₁ p₂ T₁ T₂ ε₁ ε₂ D : ℝ} {j : Fin 5} {u : Atlas s c}
  {γ₁ γ₂ : ℝ → TorusAtlas.State}
  {q₁ : Launch u a j p₁ T₁ ε₁ γ₁} {q₂ : Launch u a j p₂ T₂ ε₂ γ₂}

variable (hs : Split q₁ q₂ D) (hd : 0 ≤ D)
  (w : Window u a) (hb : WaveBounds u a) (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
  (ψ χ : ℝ → ↥neutral) (hψ : Localized (label β ρ γ₁ 0) ψ)
  (hχ : Localized (label β ρ γ₂ 0) χ) (hm : D ≤ min T₁ T₂)
include hs hd w hb hψ hχ
include hm

/-- A positive lower bound on nonfactorization for any two nonzero times,
including distinct times of either sign. This survives the classical mixture. -/
theorem nonfactorization {z v : ℂ} (hw : ‖z‖^2 + ‖v‖^2 = 1)
    (hz : z ≠ 0) (hv : v ≠ 0) (hg : Distinct.Separated q₁ q₂)
    {r t : ℝ} (hr : |r| ≤ D) (ht : |t| ≤ D) (hr₀ : r ≠ 0) (ht₀ : t ≠ 0) :
    let speed := Readout.speed u a j p₁
    let floor := ‖z‖^2 * ‖v‖^2 * (speed * (|r|/2)) * (speed * (|t|/2)) / 2
    0 < floor ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), floor <
      ‖connected β ρ w (prepare ψ χ z v) (Readout.detector a ρ j,r)
        (Readout.detector a ρ j,t) h‖ := by
  intro speed floor
  have hsp : 0 < speed := Readout.speed_pos w.pos q₁.clock
  have h₀ : 0 < floor := by unfold floor; positivity
  refine ⟨h₀,?_⟩
  have gap (b : ℝ) (h : |b| ≤ D) : speed * (|b|/2) ≤
      |Readout.pointer u a γ₁ j b - Readout.pointer u a γ₂ j b| := by
    rw [show |b| / 2 = |b| - |b|/2 by ring]
    exact Distinct.candidate_gap hg w.pos (h.trans (le_min_iff.mp hm).1)
      (h.trans (le_min_iff.mp hm).2)
  refine (shear_limit hs hd w hb β ρ ψ χ hψ hχ hm hw hr ht).norm.eventually
    (p:=fun n => floor < n) (lt_mem_nhds ?_)
  rw [Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_mul,
    abs_of_nonneg (show 0 ≤ ‖z‖^2 * ‖v‖^2 by positivity)]
  exact (half_lt_self (show 0 < ‖z‖^2 * ‖v‖^2 * (speed * (|r|/2)) *
    (speed * (|t|/2)) by positivity)).trans_le
    (mul_le_mul (mul_le_mul_of_nonneg_left (gap r hr) (by positivity)) (gap t ht)
      (by positivity) (by positivity))

#print axioms nonfactorization
end ADM.Slice.Branch.History
