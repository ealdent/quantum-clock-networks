import TorusUniversalLaw
import TorusClipOperator

/-! # A strict neutral spectral witness for every positive oscillator scale -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.Universal
open TorusSpace Wheeler Filter Set
open AntiWick.Infinite (AllMode law)
open scoped InnerProductSpace
open LatticeCharge (Site)
open TensorForm (Index)
open LatticeAtlas (Sequence envelope loss lighter site)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1200000

variable {s c a : ℝ} {d : State} {u : Atlas s c}
variable (b : ScaleTT.Frame) (ρ : TorusQuantum.Width)

open MeasureTheory
open AntiWick.Infinite.Quadrature (Y setY mirror scaleTest scaleTest_measurable scaleTest_zero
  scaleTest_bounded_mul measurable_Y measurable_setY mirror_law centered interval)

variable (ha : Window u a) (hc : Curved u a) (g : Fin 5)
include hc

theorem signal {t : ℝ} (hs : |t-s| ≤ a) :
    0 < ∫ z, weight (pivot a (sigma b ρ)) (Y (.inl g) z) *
      symbol b ρ ha b.unit t z ∂law AllMode := by
  let r := pivot a (sigma b ρ)
  let f := symbol b ρ ha b.unit t
  have hh (z : Labels) := rising ha hc g (data_mem b ρ ha.pos hs b.unit z)
  have hσ := sigma_pos b ρ
  have hr : 0 < r := pivot_pos ha.pos hσ
  obtain ⟨hi,he⟩ := mean_contrast (.inl g) r f (symbol_measurable b ρ ha hs _)
    (global_bound b ρ ha hs _)
  have hn (z : Labels) : 0 ≤ contrast (.inl g) r f z := by
    rw [show contrast (.inl g) r f z = _ from contrast_eq b ρ ha g t z]
    exact nonneg ha.pos hσ (hh z) _
  have hp : 0 < ∫ z, contrast (.inl g) r f z ∂law AllMode := by
    apply (integral_pos_iff_support_of_nonneg hn hi).mpr
    refine lt_of_lt_of_le (interval (.inl g) (Real.sqrt_pos.mpr hr)) (measure_mono ?_)
    intro z hz
    change 0 < Y (.inl g) z ∧ Y (.inl g) z < Real.sqrt r at hz
    have hw : (Y (.inl g) z)^2 < r := (Real.lt_sqrt hz.1.le).mp hz.2
    apply ne_of_gt
    rw [show contrast (.inl g) r f z = _ from contrast_eq b ρ ha g t z]
    exact lower ha.pos hσ (hh z) hw
  rw [he] at hp
  exact pos_of_mul_pos_right hp (by norm_num)

#print axioms signal

end ADM.Quantum.TorusAtlas.Clip.Universal
