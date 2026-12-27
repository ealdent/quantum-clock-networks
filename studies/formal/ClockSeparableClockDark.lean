import Formal.ClockSeparableClockVertices

/-!
A fifth preparation contributes no clicks at any setting.
It places all weight outside the correlated subspace while
each half retains its uniform distribution.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.SeparableClock
open Readout Resonance Register Offset Apparatus Grouped

open ToneRead BinaryStates Selection Witness DualTone ClockTrials
open scoped ComplexConjugate
variable {r s u β t δ ε : ℝ} {p q n : ℕ} {f j : Bool}
variable {I : Type} [Fintype I] {ρ : Mat Joint}
variable {w : I → ℝ} {v : I → Joint → ℂ} {m : ℝ} {z : Bool → ℂ}
variable {a b : Site → ℂ} {σ : I → Mat Joint}

def opposite : Site ≃ Site where
  toFun k := (!k.1,k.2)
  invFun k := (!k.1,k.2)
  left_inv k := by simp
  right_inv k := by simp

theorem basis (k : Site) : weight (Meter.ket k) = 1 := by
  simp [weight,Meter.ket,apply_ite Complex.normSq,sum_ite_eq]

theorem even (e : Site ≃ Site) : Balanced (uniform Site) (fun k => Meter.ket (e k)) := by
  intro i
  have t : ∀ k : Site, uniform Site k = 1/4 := fun _ => by norm_num [uniform,Site]
  simp only [t,← mul_sum]
  rw [e.sum_comp (fun k => Complex.normSq (Meter.ket k i))]
  simp [Meter.ket,apply_ite Complex.normSq]

theorem dark (r : ℝ) : Build r 0 0 := by
  have e (k : Site) : Meter.ket k * Meter.ket (opposite k) = 0 := by
    funext i
    by_cases g : k=i
    · have d : opposite k ≠ k := by rcases k with ⟨_|_,b⟩ <;> simp [opposite]
      subst i
      simp [Meter.ket,d]
    simp [Meter.ket,g]
  refine prepare r (fair Site) basis (fun k => basis (opposite k)) (even (Equiv.refl _))
    (even opposite) ?_ ?_
  · intro k;rw [e];simp [weight]
  intro k
  rw [e]
  funext j
  simp [amplitude,edges]

end ClockNetwork.SeparableClock
