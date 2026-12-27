import Formal.ClockToneReadPhysical
import Formal.ClockBinaryStatesBorn

/-!
Separable states are arbitrary finite convex mixtures of products
of pure states of the two halves. Neither stationarity nor local
privacy is assumed in the upper bounds.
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

def density (w : I → ℝ) (v : I → Joint → ℂ) : Mat Joint :=
  ∑ i, w i • ray (v i)

def Separable (ρ : Mat Joint) : Prop :=
  ∃ (K : Type) (_ : Fintype K) (w : K → ℝ) (a b : K → Site → ℂ),
    (∀ k, 0 ≤ w k) ∧ (∑ k, w k) = 1 ∧
    (∀ k, weight (a k) = 1) ∧ (∀ k, weight (b k) = 1) ∧
    ρ = density w (fun k => Apparatus.product (a k) (b k))

theorem state_of_separable (h : Separable ρ) : State ρ := by
  obtain ⟨K,_,w,a,b,p,d,c,e,rfl⟩ := h
  refine ⟨sum_psd w _ p,?_⟩
  simp only [density,Matrix.trace_sum,Matrix.trace_smul,trace_ray,mass_product,c,e,
    Complex.ofReal_one,Complex.real_smul,mul_one,← Complex.ofReal_sum,d]

theorem integrate (w : I → ℝ) (v : I → Joint → ℂ) (M : Operator Joint) :
    probability M (density w v) = ∑ i, w i * mean M (v i) := by
  simp only [BinaryStates.probability,density,Matrix.mul_sum,Matrix.mul_smul,Matrix.trace_sum,
    Matrix.trace_smul,ray_prob,Complex.real_smul,Complex.re_sum,
    Complex.re_ofReal_mul,mean]

theorem convex {w : I → ℝ} {x : I → ℝ} {y : ℝ}
    (p : ∀ i, 0 ≤ w i) (d : (∑ i, w i) = 1) (g : ∀ i, x i ≤ y) :
    ∑ i, w i * x i ≤ y := by
  calc
    _ ≤ ∑ i, w i * y := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (g i) (p i)
    _ = y := by rw [← sum_mul,d,one_mul]

end ClockNetwork.SeparableClock
