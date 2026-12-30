import TorusGravitonUniformGrowth

/-! # Uniform symbol and energy estimates on the whole lattice -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair
open LatticeCharge (Site)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open AntiWick.Infinite (vacuum vacuum_unit)
open AntiWick.Infinite.Packet (Labels)
open Noise (phasePoint)
open Real (exp)
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {s c a : ℝ} {u : Atlas s c}

/-- Keep the site dependence of the nonlinear increment and radial clipping
explicit. No smallness of the labels or of the frame unit is used here. -/
theorem uniform_precise (w : Window u a) :
    ∃ C ≥ (0:ℝ), ∀ ρ : TorusQuantum.Width, ∀ i : Site, ∀ β : ScaleTT.Frame,
      Matched s β → ∀ t : ℝ, |t| ≤ a → ∀ z : Labels,
      |fluctuation β ρ w i t z| ≤ C * exp (2 * siteFreq i) *
        ((β.unit * peak i z)^((9:ℝ)/4) +
          β.unit * peak i z * spectator β ρ w i t z ^ ((5:ℝ)/8)) := by
  obtain ⟨M,hM,h⟩ := increment w
  obtain ⟨C,hC,hg⟩ := uniform_symbol_growth s c w.pos hM
  refine ⟨C,hC,fun ρ i β hm t ht z => ?_⟩
  let d := phasePoint β ρ w t z
  have hx := h i d (Noise.point_mem β ρ w ht z)
  have hy := clip_error hm ρ w i ht z
  rw [fluctuation,Noise.clock_value β ρ w ht,Noise.clock_value β ρ w ht,point_freeze]
  refine (abs_sub_le _ (oscillator c i d) _).trans
    (((add_le_add hx hy).trans (perturbation_bound hm ρ w i ht z hM)).trans ?_)
  have hβ := β.positive
  have hz := peak_nn i z
  have he := spectator_nonnegative β ρ w i t z
  have h₁ := increase_nn s c i w.pos hM
  have h₂ := interaction_nn s a i hM
  rw [mul_add (C * exp _)]
  exact add_le_add
    (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right h₂).trans (hg i)) (by positivity))
    (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_left h₁).trans (hg i)) (by positivity))

/-- The quartic weight involves just the two selected labels. The cost
operator depends only on the remaining labels. -/
theorem uniform_cost (w : Window u a) :
    ∃ C ≥ (0:ℝ), ∀ ρ : TorusQuantum.Width, ∀ i : Site, ∀ β : ScaleTT.Frame,
      Matched s β → β.unit ≤ 1 → ∀ t : ℝ, |t| ≤ a → ∀ z : Labels,
      |fluctuation β ρ w i t z| ≤ (1 + ‖z (left i)‖^4 + ‖z (right i)‖^4) *
        (cost (C * exp (2 * siteFreq i)) β ρ w i t).value z := by
  obtain ⟨C,hC,h⟩ := uniform_precise w
  refine ⟨C,hC,fun ρ i β hm hu t ht z => ?_⟩
  have hp : 0 ≤ C * exp (2 * siteFreq i) := by positivity
  have hβ := β.positive
  have he := spectator_nonnegative β ρ w i t z
  refine ((h ρ i β hm t ht z).trans (Noise.price_four (peak_nn i z) hβ.le he hp)).trans ?_
  refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
  · rw [add_assoc]
    exact add_le_add le_rfl (peak_four i z)
  exact (mul_le_mul_of_nonneg_left (young hβ hu he) hp).trans_eq (mul_assoc _ _ _).symm

/-- Propagate the vacuum energy at a specified frame size. The same constant
works for all matched frames satisfying the initial smallness condition. -/
theorem uniform_energy_small (w : Window u a) (ρ : TorusQuantum.Width) :
    ∃ D ≥ (0:ℝ), ∀ β : ScaleTT.Frame, Matched s β → β.unit * allowance s ≤ 1 →
      ∀ t : ℝ, |t| ≤ a → Noise.loadEnergy β ρ w vacuum t ≤ D * β.hbar ^ ((9:ℝ)/10) := by
  obtain ⟨B,hB,h⟩ := energy_growth w ρ
  have hp := allowance_positive s
  have hv := Noise.vacuumConstant_nonneg s w.pos ρ
  refine ⟨B * Noise.vacuumConstant s a ρ * allowance s ^ ((9:ℝ)/5),by positivity,?_⟩
  intro β hm hu t ht
  refine (h β hm vacuum vacuum_unit.le t ht).trans ?_
  refine (mul_le_mul_of_nonneg_left (initial w ρ hm hu) hB.le).trans_eq ?_
  rw [Real.mul_rpow β.positive.le hp.le,ScaleTT.Frame.hbar,
    ← Real.rpow_natCast_mul β.positive.le]
  norm_num
  ring

#print axioms uniform_precise
#print axioms uniform_cost
#print axioms uniform_energy_small

end ADM.Quantum.Osgood.Pair
