import TorusCounterflowPhasePair

/-! # A physical projection that resolves the phase exactly and its distance to regular families -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Packet.Counterflow
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open MeasureTheory TorusSpace
open Charge (outside wave budget radius)
open Sector (Supported carrier carrier_iff Restricted vacuumSet)
open TorusAtlas.Clip.Defect (Escaped Regular)
open TorusAtlas.Clip.Boundary (particles)
open TorusRead (balanced balanced_unit)
open TorusAtlas (Atlas Ball Coord)
open TorusAtlas.Clip (Window domain domain_iff)
open Chart (canonical)
variable {s c a r h : ℝ} {u : Atlas s c}

open TorusRead (effect probability effect_apply expectation)
open TorusAtlas.Clip.Short (mix_factor detect)
variable {B : ScaleTT.Frame} {ρ : TorusQuantum.Width}

/-- A projection onto the plus state, chosen separately at each Planck scale. -/
def detector (r h : ℝ) : End := effect (pair r 1 h)

theorem detector_yes (r h : ℝ) : signal r (detector r) h 1 = 1 := by
  rw [signal,detector,TorusRead.expectation,TorusRead.probability,inner_self_eq_norm_sq_to_K,unit _ _ (norm_one)]
  simp

theorem detector_no (r h : ℝ) : signal r (detector r) h (-1) = 0 := by
  have hf := detect (ket_unit _ (zero (level r h) true))
    (ket_unit _ (zero (level r h) false)) (orthogonal _) 1 1 (1 * (-1))
  rw [mix_factor,one_smul] at hf
  have ho : ⟪pair r 1 h,pair r (-1) h⟫_ℂ = 0 := by simpa using hf
  rw [signal,detector,TorusRead.expectation,TorusRead.probability,ho]
  simp

theorem signal_error (H G : ℝ → End) {z : ℂ} (hz : ‖z‖ = 1) (r h : ℝ) :
    ‖signal r H h z - signal r G h z‖ ≤ ‖H h - G h‖ := by
  rw [signal,signal,← inner_sub_right,← ContinuousLinearMap.sub_apply]
  exact (norm_inner_le_norm (𝕜:=ℂ) _ _).trans
    ((mul_le_mul_of_nonneg_left ((H h - G h).le_opNorm _) (norm_nonneg _)).trans
      (by rw [unit _ _ hz,one_mul,mul_one]))

theorem distance (ha : Window u a) (hi : Inside B ρ a r) (hr : 0 < r)
    {H : ℝ → End} (hH : Regular 0 H) {t : ℝ} (ht : t < 1/2) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), t < ‖detector r h - H h‖ := by
  filter_upwards [phase_blind ha hi hr hH (1 - 2*t) (by linarith)] with h hl
  have hx := hl 1 (-1) norm_one (by simp)
  have hp := signal_error (detector r) H norm_one r h
  have hm := signal_error (detector r) H (z:=-1) (by simp) r h
  rw [detector_yes] at hp
  rw [detector_no,norm_sub_rev,sub_zero] at hm
  have co := norm_sub_le_norm_sub_add_norm_sub (1:ℂ) (signal r H h 1) (signal r H h (-1))
  have hn := norm_sub_le_norm_sub_add_norm_sub (1:ℂ) (signal r H h (-1)) 0
  rw [sub_zero,sub_zero,norm_one] at hn
  linarith

#print axioms detector_yes
#print axioms detector_no
#print axioms signal_error
#print axioms distance

end ADM.Quantum.AntiWick.Infinite.Packet.Counterflow
