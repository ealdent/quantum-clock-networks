import TorusFluctShearPrice

/-! # A global estimate for all positive Planck units, without a cutoff on labels -/
noncomputable section
namespace ADM.Quantum.Osgood.Noise
open Filter Set MeasureTheory
open scoped Topology Uniformity ContDiff
open Real (exp)
open AntiWick.Infinite (AllMode)
open AntiWick.Infinite.Packet (Labels)
open TorusAtlas (Atlas Ball Coord shearUnit weaken weakCoord)
open TorusAtlas.Clip (Slots slots Window domain domain_iff data rawQ rawP single)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1100000
variable {a s c r t m B C E : ℝ} {u : Atlas s c} {w : Window u a}
  {d d₀ : ChartState} {j : Fin 5} {z : Labels}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width}

def fluctuation (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (j : Fin 5) (t : ℝ) (z : Labels) :=
  (clockK β ρ w t).value z - (clockK β ρ w t).value (erase j z) -
    (β.unit^2 * linearPrice c (s+t) ρ) * (2 * (z (.inl j)).im^2)

/-- One constant works for all five shears and all frames, without a
smallness assumption on the selected input label or the Planck unit. -/
theorem shear_precise (w : Window u a) (ρ : TorusQuantum.Width) :
    ∃ C ≥ (0:ℝ), ∀ β : ScaleTT.Frame, ∀ j : Fin 5, ∀ t : ℝ, |t| ≤ a → ∀ z : Labels,
      |fluctuation β ρ w j t z| ≤ C *
        ((β.unit * ‖z (.inl j)‖)^((9:ℝ)/4) +
          β.unit * ‖z (.inl j)‖ * spectator β ρ w j t z ^ ((5:ℝ)/8)) := by
  obtain ⟨B,hB,h⟩ := increment w
  let A := costAmp ρ B + clipPrice s a c ρ
  let F := costEnv s a ρ B
  have ha : 0 ≤ A := add_nonneg (costAmp_nn ρ hB) (clipPrice_nn s c w.pos ρ)
  have hf : 0 ≤ F := costEnv_nn s a ρ hB
  refine ⟨A+F,add_nonneg ha hf,fun β j t ht z => ?_⟩
  let d := phasePoint β ρ w t z
  have hd := point_mem β ρ w ht z
  have hx := (h j d hd).trans (perturbation_bound β ρ w j ht z hB)
  have hy := clip_error β ρ w j ht z
  rw [fluctuation,clock_value β ρ w ht,clock_value β ρ w ht,point_freeze]
  refine (abs_sub_le _ (speedFactor c d.1 / 2 * (d.2.2.1 j)^2) _).trans
    ((add_le_add hx hy).trans ?_)
  have hu := β.positive
  have hv := spectator_nonnegative β ρ w j t z
  have hu' : 0 ≤ β.unit * ‖z (.inl j)‖ := by positivity
  rw [mul_add (A+F)]
  refine le_trans ?_ (add_le_add
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hf : A ≤ A+F) (by positivity))
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left ha : F ≤ A+F) (by positivity)))
  unfold A F
  exact le_of_eq (by ring)

#print axioms shear_precise

end ADM.Quantum.Osgood.Noise
