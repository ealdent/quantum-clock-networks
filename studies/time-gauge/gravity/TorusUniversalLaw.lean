import TorusUniversalIntegral

/-! # Converting the Gaussian contrast to a comparison of two classical energies -/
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

variable (ha : Window u a) (g : Fin 5) (r : ℝ)

theorem shifted (z : Labels) (y : ℝ) :
    symbol b ρ ha b.unit r (setY (.inl g) z y) +
      symbol b ρ ha b.unit r (setY (.inl g) z (-y)) =
      two u g (data b ρ ha.pos b.unit r z) (radialSize a (sigma b ρ) y) := by
  rw [symbol,symbol,replace,replace,mul_neg,single_odd]
  rcases le_total 0 (single a (sigma b ρ * y)) with h|h
  · rw [radialSize,abs_of_nonneg h]; rfl
  · rw [radialSize,abs_of_nonpos h,two,neg_neg,add_comm]

theorem contrast_eq (z : Labels) :
    contrast (.inl g) (pivot a (sigma b ρ)) (symbol b ρ ha b.unit r) z =
      diff (two u g (data b ρ ha.pos b.unit r z)) a (sigma b ρ) (Y (.inl g) z) := by
  have h := shifted b ρ ha g r z (Y (.inl g) z)
  rw [Y_self] at h
  rw [contrast,mirror,h,shifted,diff]

#print axioms shifted
#print axioms contrast_eq

end ADM.Quantum.TorusAtlas.Clip.Universal
