import TorusSharpHusimi
import TorusSharpBudget
import TorusShortLower

/-! # Large integrated errors with small changes of all event probabilities -/
noncomputable section
namespace ADM.Quantum.Sharp.Free
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open AntiWick (Fock)
open AntiWick.Infinite (neutral physical_selfAdjoint)
open Osgood (Detector)
open NormalField (Op)
variable {a b k h : ℝ} {i : Fin 5}
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window Labels)
open Osgood (axis TimeContinuous measureOp clockK clock_regular atPlanck packetState)
open Motion (Input label)
open Motion.Moving (Segment)
open TorusUnitary (Path)
variable {c s T ε t : ℝ} {u : Atlas s c}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {w : Window u a}
  {x y : ↥neutral}

open AntiWick.Infinite.Packet (Localized Initialized)
open Motion.Moving (Corresponds)
open Osgood (UniformZero Propagates)
variable {ψ : ℝ → ↥neutral} {γ : ℝ → Input} {F : ℝ → Detector}

open MeasureTheory
open AntiWick.Infinite (AllMode law physical_norm)
open AntiWick.Infinite.Packet (husimi scaled observable husimi_eq scaled_bound scaled_invariant)
open TorusAtlas.Clip.Short (expectation_bound)
open Husimi (miss miss_measurable miss_bound miss_invariant)
variable {X Y : State}

theorem Unresolved.error {R : ℝ → ℝ}
    (hr : Unresolved T ρ R X) (hx : ∀ h > 0, ∀ t, ‖X h t‖ = 1)
    (hh : 0 < h) (ht : |t| ≤ T) (hm : 0 ≤ R h) (i : Fin 5) (q p : ℝ) :
    Integrable (husimiError i h (husimiCenter ρ q p) (X h t)) (law AllMode) ∧
    (ρ.val^2/2 + 1/(2*ρ.val^2))*(R h)^2 + h/2 <
      ∫ z, husimiError i h (husimiCenter ρ q p) (X h t) z ∂law AllMode := by
  obtain ⟨⟨y,hy,hl⟩,⟨z,hz,hk⟩⟩ := hr h hh t ht i
  obtain ⟨hi,he⟩ := husimi_exact hh (hx h hh t) hy hz q p
  refine ⟨hi,?_⟩
  rw [he,add_mul]
  have hv := ρ.property
  exact add_lt_add_right (add_lt_add
    (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ (hl q) hm (by decide : 2 ≠ 0)) (by positivity : 0 < ρ.val^2/2))
    (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ (hk p) hm (by decide : 2 ≠ 0)) (by positivity : 0 < 1/(2*ρ.val^2)))) _

theorem miss_gap (α : Labels) (δ h : ℝ) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    |husimi x h (miss α δ) - husimi y h (miss α δ)| ≤ 2*‖x-y‖ := by
  rw [← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sub,
    husimi_eq _ (miss_measurable α δ) (miss_bound α δ) (miss_invariant α δ),
    husimi_eq _ (miss_measurable α δ) (miss_bound α δ) (miss_invariant α δ)]
  exact expectation_bound (physical_norm _ _ (scaled_bound (miss_bound α δ) h)
    (scaled_invariant (miss_invariant α δ) h)) hx hy

#print axioms Unresolved.error
#print axioms miss_gap

end ADM.Quantum.Sharp.Free
