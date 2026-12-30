import TorusSharpPhysical
import TorusShearLift

/-! # Exact obstruction to the symmetric metric rule on a clipped physical position -/
noncomputable section
namespace ADM.Quantum.Sharp
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open MeasureTheory AntiWick
open scoped Real
variable {f : ℝ → ℝ} {a C : ℝ}

open NormalField ShearLift
open AntiWick.Infinite Osgood
open scoped NNReal

variable {D : Type} [AddCommGroup D] [Module ℂ D]
  {j : D →ₗ[ℂ] ↥neutral} {U P : Op D} {x : D} {i : Fin 5}
  {h k M : ℝ} {A : Detector}

open TorusSpace Wheeler HJ
variable {ρ : TorusQuantum.Width}

theorem no_unit_rate (ha : 0 < a) (hh : 0 < h) (hx : j x = vacuum)
    (hu : ∀ v, j (U v) = (positionDetector ha ρ h i).act (j v))
    (hp : NormalField.Sym j P) : move P U ≠ 1 := by
  have he := no_symmetric_momentum ha hh hx hu (hp.scale (h:ℂ) (by simp))
  rw [actAt_scaled hh.ne'] at he
  exact he

variable {ρ₀ : Positions D} {K F : Op D} {Q₀ : Tensor R → Op D}

/-- If one normalized metric coordinate is identified with its physical
anti-Wick readout, the symmetric unit-lapse principal rule fails. -/
theorem no_metric (ha : 0 < a) (hh : 0 < h) (hx : j x = vacuum)
    (r : ℝ) (hu : ∀ v, j (shapeQ Q₀ r i v) = (positionDetector ha ρ h i).act (j v))
    (hk : NormalField.Sym j K) (hf : NormalField.Sym j F)
    (hq : ∀ A, NormalField.Sym j (Q₀ A)) : ¬ MetricRule ρ₀ K F Q₀ := by
  intro m
  have hp : NormalField.Sym j (shapeP K F Q₀ r i) :=
    (build_sym hk hf hq _).scale _ (Complex.conj_ofReal _)
  exact no_unit_rate ha hh hx hu hp (by rw [m.sharp,if_pos rfl])

/-- At variable scale we need agreement of the marked readout with a
single ratio on the domain. We never invert the trace operator. -/
theorem no_normalized_metric (ha : 0 < a) (hh : 0 < h) (hx : j x = vacuum)
    (hu : ∀ v, j (U v) = (positionDetector ha ρ h i).act (j v))
    (hqU : sizeOp Q₀ * U = Q₀ (TorusModuli.basis i)) (hc : move (sizeOp Q₀) U = 0)
    (hk : NormalField.Sym j K) (hf : NormalField.Sym j F)
    (hq : ∀ A, NormalField.Sym j (Q₀ A)) : ¬ MetricRule ρ₀ K F Q₀ := by
  intro m
  have hs : NormalField.Sym j (sizeOp Q₀) :=
    (hq delta).scale _ (by simp [map_ofNat])
  have hp := sym_product (build_sym hk hf hq _) hs (m.scale i)
  have he := no_unit_rate ha hh hx hu hp
  have ec : build K F Q₀ (TorusModuli.basis i) * sizeOp Q₀ =
      sizeOp Q₀ * build K F Q₀ (TorusModuli.basis i) :=
    sub_eq_zero.mp ((smul_eq_zero.mp (m.scale i)).resolve_left Complex.I_ne_zero)
  exact he (by rw [ec,m.normalized i i hqU hc,if_pos rfl])

open Slice
variable {s c r : ℝ} {u : TorusAtlas.Atlas s c}

/-- The commuting correction to an algebraic derivative may be arbitrary.
Even the image of a nonconstant section may serve as the vacuum. -/
theorem no_slice_drift (ha : 0 < a) (hh : 0 < h) {J : Slice.Space u r →ₗ[ℂ] ↥neutral}
    {v : Slice.Space u r} (hv : J v = vacuum)
    (hu : ∀ z, J (positionOp u r i z) = (positionDetector ha ρ h i).act (J z))
    (V : Interaction) (Λ : ℝ) (T : Op (Slice.Space u r))
    (hc : move T (positionOp u r i) = 0) :
    ¬ NormalField.Sym J (momentumOp u r i V Λ + T) := by
  intro hp
  exact no_unit_rate ha hh hv hu hp (by rw [add_move,ccr,hc,add_zero,if_pos rfl])
#print axioms no_unit_rate
#print axioms no_metric
#print axioms no_normalized_metric
#print axioms no_slice_drift

end ADM.Quantum.Sharp
