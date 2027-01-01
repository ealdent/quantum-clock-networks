import SliceMeterDistance

/-! # Physical calibration of a geometric detector at arbitrary positive h -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology InnerProductSpace
open Pair (Block Op)
open Quantum
open Quantum.TorusAtlas (Atlas Gauge)
open Quantum.TorusAtlas.Clip (Window)
open Quantum.Motion (Launch WaveBounds label)
open Quantum.Motion.Readout (meter pointer speed speed_pos)
open Quantum.Sharp.Free (path U_eq_packet)
open Quantum.AntiWick.Infinite (neutral)
open Quantum.AntiWick.Infinite.Packet (Initialized Localized)
open Quantum.Osgood (packetState expect)
open Quantum.TorusUnitary (Path)
attribute [local instance] Quantum.TorusUnitary.Path.realE
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 1300000

variable {s c a T ε δ p r t h L : ℝ} {u : Atlas s c}
  {γ : ℝ → TorusAtlas.State} {j : Fin 5} {w : Window u a}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {ψ : ℝ → ↥neutral}

variable {Z : Op ↥neutral}

/-- Residual against a prescribed classical reading in a physical state. -/
def meterError (Z : Op ↥neutral) (x : ↥neutral) (y : ℝ) :=
  ‖Z x - (y:ℂ) • x‖

/-- Absolute calibration has a cost for every positive h. Any normalized
input suffices. No propagation estimate or localization assumption is used. -/
theorem calibration_gap (q : Launch u a j p T ε γ) (w : Window u a)
    (hh : 0 < h) (hx : ‖ψ h‖ = 1) (hr : |r| ≤ T) (ht : |t| ≤ T)
    (hz : IsSelfAdjoint Z) (hg : Geometric (path β ρ w h) h Z r t) :
    let x := packetState β ρ w ψ h
    let P := pointer u a γ j
    speed u a j p * |t-r| / 2 ≤ max (meterError Z (x t) (P t)) (meterError Z (x r) (P r)) := by
  have he := hg.cost hh hz hx (pointer u a γ j r) (pointer u a γ j t)
  rw [U_eq_packet β ρ w hh ψ t,U_eq_packet β ρ w hh ψ r] at he
  have hd := (Motion.Readout.separated w.pos q.clock q.segment.margin ht hr).trans he
  dsimp only [meterError]
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2),mul_two]
  exact hd.trans (add_le_add (le_max_left _ _) (le_max_right _ _))

theorem no_exact_calibration (q : Launch u a j p T ε γ) (w : Window u a)
    (hh : 0 < h) (hx : ‖ψ h‖ = 1) (hr : |r| ≤ T) (ht : |t| ≤ T) (hrt : r ≠ t)
    (hz : IsSelfAdjoint Z) (hg : Geometric (path β ρ w h) h Z r t) :
    let x := packetState β ρ w ψ h
    let P := pointer u a γ j
    ¬ (Z (x r) = (P r:ℂ) • x r ∧ Z (x t) = (P t:ℂ) • x t) := by
  dsimp only
  rintro ⟨h₁,h₂⟩
  have he := calibration_gap q w hh hx hr ht hz hg
  dsimp only [meterError] at he
  rw [h₁,h₂,sub_self,sub_self,norm_zero,max_self] at he
  exact (half_pos (mul_pos (speed_pos w.pos q.clock)
    (abs_pos.mpr (sub_ne_zero.mpr hrt.symm)))).not_ge he

/-- A single threshold excludes all nondegenerate observation intervals,
even those whose duration shrinks with h. -/
theorem meter_not_geometric (q : Launch u a j p T ε γ) (w : Window u a)
    (hb : WaveBounds u a) (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ r t : ℝ, |r| ≤ T → |t| ≤ T → r ≠ t →
      ¬ Geometric (path β ρ w h) h (meter a ρ j h) r t := by
  have hs := speed_pos w.pos q.clock
  filter_upwards [meter_gap q w hb β ρ (half_lt_self hs)] with h he r t hr ht hrt hg
  have hz := he r t hr ht _ (Motion.Readout.hermitian _ _ _ _) hg
  rw [sub_self,norm_zero] at hz
  exact (half_pos (mul_pos (half_pos hs) (abs_pos.mpr (sub_ne_zero.mpr hrt.symm)))).not_ge hz

#print axioms calibration_gap
#print axioms no_exact_calibration
#print axioms meter_not_geometric

end ADM.Slice
