import GowdyVolumeUVHigh
import GowdyVolumeUVPositive

/-! # Two neutral radiation preparations with opposite changes in one volume detector -/
noncomputable section
namespace ADM.Gowdy.VolumeUV
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Product (Op Vacuum Space cutoff)
open VolumeUVProduct (Admissible implement implement_tendsto)
open Weyl (phase phase_add phase_norm phase_zero phase_cont)
open scoped InnerProductSpace ComplexConjugate
open History (Kin Dynamics)
open MeasureTheory VolumeUVDirect
open VolumeUVCdf (cdf)
open ArealFourier (fourier tensor tensor_norm tensor_ae)
open VolumeUVZeno (compressed factor Step Locality project_inner)
open VolumeUVCdf (cdf_shift cdf_top cdf_bot)
open Product (site)
open ArealFree (lift)
open VolumeSubtract (run run_ae)
open ArealWindow (event_ae)
open VolumeFlow (left)

/-- Keep the launch, arrival, momentum wavefunction and *entire* initial volume
law fixed. The vacuum and high balanced pairs give opposite signs at c. -/
def Opposite (U : ℝ → ℝ → Op State) (l u A B c v : ℝ) : Prop :=
  ∃ a b : ℝ, A ≤ a ∧ a < b ∧ b < B ∧ ∃ f : Weyl.H, ‖f‖ = 1 ∧
    (∀ᵐ k : ℝ, k ∉ Set.Icc l u → f k = 0) ∧
    cdf (tensor f Ω) c + v*(b-a) < cdf (U a b (tensor f Ω)) c ∧
    (∀ n d, cdf (tensor f (excite n Ω)) d = cdf (tensor f Ω) d) ∧
    ∀ᶠ n : ℕ in atTop, cdf (U a b (tensor f (excite n Ω))) c < cdf (tensor f Ω) c / 2

theorem Implements.opposite {U : ℝ → ℝ → Op State} (h : Implements U) {l u A B v : ℝ}
    (hlu : l < u) (hAB : A < B) (c : ℝ) (hv : 0 ≤ v) :
    Opposite U l u A B c v := by
  obtain ⟨a,b,ha,hab,hb,f,hf,hs,hpos,hgain⟩ := (h.reversal hlu hAB c hv).positive hlu
  exact ⟨a,b,ha,hab,hb,f,hf,hs,hgain,fun n => excited_input n f,
    (h.high_escape hab f c).eventually_lt_const (half_pos hpos)⟩

#print axioms Opposite
#print axioms Implements.opposite

end ADM.Gowdy.VolumeUV
