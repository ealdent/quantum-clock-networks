import TorusOsgoodSections

/-! # Physical test estimates obtained before quantization -/
noncomputable section
namespace ADM.Quantum.Osgood
open Filter Set MeasureTheory
open scoped Topology
open Real (log exp)
variable {D C T A x y : ℝ}

open AntiWick (Fock)
open AntiWick.Infinite (analyze law resolution_sq operator operator_sub operator_norm
  operator_selfAdjoint operator_const diagonal diagonal_integrable operator_square)
open scoped InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 2500
set_option maxHeartbeats 720000
variable {κ : Type} [DecidableEq κ]

open AntiWick (Invariant)
open AntiWick.Infinite (AllMode neutral physical component)

open AntiWick.Infinite (embed End)
open LatticeCharge (Site)
open TorusQuantum (Mode)
variable {A₀ B₀ P₀ : Detector} {h a b c : ℝ}


theorem Detector.distance {a : ℝ} (ha : ∀ z, |A₀.value z - B₀.value z| ≤ a) :
    ‖A₀.act - B₀.act‖ ≤ a :=
  AntiWick.Infinite.physical_distance A₀.value A₀.measurable A₀.bounded A₀.invariant
    B₀.value B₀.measurable B₀.bounded B₀.invariant ha

theorem Detector.drift {R G P : Detector} (ha : ∀ z, |R.value z + P.value z - G.value z| ≤ a) :
    ‖R.act - (G.act - P.act)‖ ≤ a := by
  have e := AntiWick.Infinite.physical_distance R.value R.measurable R.bounded R.invariant
    (fun z => (1:ℝ) * (G.value z - P.value z)) (measurable_const.mul (G.measurable.sub P.measurable))
    (AntiWick.Infinite.difference_bound _ _ G.bounded P.bounded 1)
    (AntiWick.Infinite.difference_invariant _ _ G.invariant P.invariant 1)
    (K:=a) (fun z => by dsimp only; rw [one_mul, show R.value z - (G.value z - P.value z) = R.value z + P.value z - G.value z by ring]; exact ha z)
  rw [AntiWick.Infinite.physical_difference,one_smul] at e
  exact e

/-- Time continuity in the sup norm of the *bounded* observable. -/
def TimeContinuous (F : ℝ → Detector) : Prop :=
  ∀ t, ∀ ε : ℝ, 0 < ε → ∀ᶠ s in 𝓝 t, ∀ z, |(F s).value z - (F t).value z| < ε

variable {F G K B R P : ℝ → Detector}

theorem TimeContinuous.act (p : TimeContinuous F) : Continuous (measureOp F) :=
  continuous_iff_continuousAt.mpr fun t =>
    AntiWick.Infinite.physical_tendsto (fun s => (F s).value) (fun s => (F s).measurable)
      (fun s => (F s).bounded) (fun s => (F s).invariant)
      (F t).value (F t).measurable (F t).bounded (F t).invariant (p t)

/-- The time derivative may exist only pointwise on a set of full product
Gaussian measure. No operator-norm derivative is needed. -/
structure Symbolic (T h a b c : ℝ) (K F G B R P : ℝ → Detector) : Prop where
  target : TimeContinuous G
  test : TimeContinuous B
  rate : TimeContinuous R
  slo : ∀ t, |t| ≤ T → ∃ M : ℝ, ∀ᶠ s in 𝓝[≠] t,
    ∀ᵐ z ∂law AllMode, |(s-t)⁻¹ * ((B s).value z - (B t).value z)| ≤ M
  deriv : ∀ t, |t| ≤ T → ∀ᵐ z ∂law AllMode, HasDerivAt (fun s => (B s).value z) ((R t).value z) t
  cylinders : ∀ t, |t| ≤ T → Sections h c (K t) (B t) (P t)
  value_error : ∀ t, |t| ≤ T → ∀ z, |(F t).value z - (B t).value z| ≤ a
  rate_error : ∀ t, |t| ≤ T → ∀ z, |(R t).value z + (P t).value z - (G t).value z| ≤ b

theorem Symbolic.operator_deriv (e : Symbolic T h a b c K F G B R P)
    (t : ℝ) (ht : |t| ≤ T) (y : ↥neutral) :
    HasDerivAt (fun s => measureOp B s y) (measureOp R t y) t := by
  obtain ⟨M,hm⟩ := e.slo t ht
  exact AntiWick.Infinite.physical_strong_derivative (fun s => (B s).value)
    (fun s => (B s).measurable) (fun s => (B s).bounded) (fun s => (B s).invariant)
    t (R t).value (R t).measurable (R t).bounded (R t).invariant hm (e.deriv t ht) y

theorem Symbolic.velocity_error (e : Symbolic T h a b c K F G B R P)
    (hh : 0 < h) (t : ℝ) (ht : |t| ≤ T) :
    ‖velocity h (measureOp K) (measureOp B) (measureOp R) t - measureOp G t‖ ≤ b + c*h := by
  change ‖(R t).act + bracket h (K t).act (B t).act - (G t).act‖ ≤ _
  rw [show (R t).act + bracket h (K t).act (B t).act - (G t).act =
    ((R t).act - ((G t).act - (P t).act)) +
      (bracket h (K t).act (B t).act - (P t).act) by abel]
  exact (norm_add_le _ _).trans (add_le_add (Detector.drift (e.rate_error t ht))
    ((e.cylinders t ht).error hh))

#print axioms Detector.drift
#print axioms Symbolic.operator_deriv
#print axioms Symbolic.velocity_error
end ADM.Quantum.Osgood
