import TorusGravitonSymbolRemainder

/-! # Symbol increment for two opposite traveling gravitational waves -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair
open Filter Set
open scoped Topology ContDiff ComplexConjugate
open Real (exp)
open AntiWick.Infinite (AllMode)
open AntiWick.Infinite.Packet (Labels)
open LatticeCharge (Site idx)
open LatticeAtlas (site envelope envelope_pos coefficient)
open TensorForm (Index K)
open TorusAtlas (Atlas Coord wave tone_apply weakCoord weaken)
open TorusAtlas.Clip (Plane Slots sqLength Window domain domain_iff data rawQ rawP sumLabel diffLabel)
open Noise (phasePoint energy point_mem clock_value)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1100000
variable {a s c r t m M C E : ℝ} {u : Atlas s c} {w : Window u a}
  {d : ChartState} {i : Site} {z : Labels}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width}
open TorusAtlas.Clip (normalize compress denormalize single)

theorem peak_four (i : Site) (z : Labels) : peak i z ^ 4 ≤ ‖z (left i)‖^4 + ‖z (right i)‖^4 := by
  unfold peak
  rcases le_total ‖z (left i)‖ ‖z (right i)‖ with h|h
  · rw [max_eq_right h]; exact le_add_of_nonneg_left (by positivity)
  rw [max_eq_left h]; exact le_add_of_nonneg_right (by positivity)

/-- No moment or cutoff assumption on the spectator labels. -/
theorem expansion_all (w : Window u a) (ρ : TorusQuantum.Width) (i : Site) :
    ∃ C ≥ (0:ℝ), ∀ β : ScaleTT.Frame, Matched s β → ∀ t : ℝ, |t| ≤ a → ∀ z : Labels,
      let m := β.unit
      let H := (clockK β ρ w t).value
      |H z - H (erase i z) - β.hbar * form (gain s c i) t (z (left i)) (z (right i))| ≤
        (1 + ‖z (left i)‖^4 + ‖z (right i)‖^4) *
          (C * (m ^ ((9:ℝ)/4) + m * spectator β ρ w i t z ^ ((5:ℝ)/8))) := by
  obtain ⟨C,hC,h⟩ := precise w ρ i
  refine ⟨C,hC,fun β hm t ht z => ?_⟩
  have hu := β.positive
  have hv := spectator_nonnegative β ρ w i t z
  exact ((h β hm t ht z).trans
    (Noise.price_four (peak_nn _ _) hu.le hv hC)).trans
      (mul_le_mul_of_nonneg_right (by rw [add_assoc]; exact add_le_add le_rfl (peak_four i z))
        (by positivity))

theorem expansion (w : Window u a) (ρ : TorusQuantum.Width) (i : Site) :
    ∃ C ≥ (0:ℝ), ∀ β : ScaleTT.Frame, Matched s β → β.unit ≤ 1 →
    ∀ t : ℝ, |t| ≤ a → ∀ z : Labels,
      let m := β.unit
      let H := (clockK β ρ w t).value
      |H z - H (erase i z) - β.hbar * form (gain s c i) t (z (left i)) (z (right i))| ≤
        (1 + ‖z (left i)‖^4 + ‖z (right i)‖^4) *
          (C * (m ^ ((9:ℝ)/4) + m * spectator β ρ w i t z ^ ((5:ℝ)/8))) := by
  obtain ⟨C,hC,h⟩ := expansion_all w ρ i
  exact ⟨C,hC,fun β hm _ => h β hm⟩

#print axioms peak_four
#print axioms expansion_all
#print axioms expansion
#print axioms spectator_le
#print axioms spectator_update
#print axioms matched_form

end ADM.Quantum.Osgood.Pair
