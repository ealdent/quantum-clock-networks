import Formal.ClockLampLimitComparison

/-!
After a common phase adjustment, the bound depends only on
squared amplitudes and the modulus of their overlap.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampLimit
open Readout Resonance Register Offset Apparatus Grouped

open scoped ComplexConjugate
open FiniteDial LampDecision Selection Reservoir
variable {A : Type} [Fintype A]

variable (q : A → ℝ) (u v : A → ℂ)
theorem overlap (b : ∀ i, 0 ≤ q i) :
    variation q u v ^ 2 ≤ (energy q u + energy q v)^2 - 4*Complex.normSq (inner q u v) := by
  obtain ⟨c,n,e⟩ := align (inner q u v)
  let w := fun i => c * v i
  have h : inner q u w = (‖inner q u v‖:ℂ) := by
    rw [← e,inner,inner,sum_mul]
    exact sum_congr rfl fun i _ => by dsimp [w]; rw [map_mul]; ring
  have m := weighted q u w b
  rw [product,h,Complex.ofReal_re] at m
  simpa only [variation,energy,w,Complex.normSq_mul,n,one_mul,← Complex.normSq_eq_norm_sq]
    using m

theorem estimate (b : ∀ i, 0 ≤ q i) {x : ℝ} (g : energy q u = x) (h : energy q v = x) :
    variation q u v / 2 ≤ Real.sqrt (x^2 - Complex.normSq (inner q u v)) := by
  have e := overlap q u v b
  rw [g,h] at e
  have f : (variation q u v / 2)^2 ≤ x^2 - Complex.normSq (inner q u v) := by linarith
  exact (Real.le_sqrt_of_sq_le f)

end ClockNetwork.LampLimit
