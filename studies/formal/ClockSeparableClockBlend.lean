import Formal.ClockSeparableClockNecessary

/-!
Mixing states keeps the density matrix positive and normalized.
Mixing finite separable preparations produces one finite
separable preparation by retaining both ticket indices.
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

def blend (w : I → ℝ) (σ : I → Mat Joint) : Mat Joint := ∑ i, w i • σ i

def Law (w : I → ℝ) := (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1

def uniform (K : Type) [Fintype K] (_ : K) := (Fintype.card K : ℝ)⁻¹

theorem fair (K : Type) [Fintype K] [Nonempty K] : Law (uniform K) := by
  have g : 0 < (Fintype.card K : ℝ) := by exact_mod_cast Fintype.card_pos
  exact ⟨fun _ => inv_nonneg.mpr g.le,by simp [uniform,Finset.sum_const,nsmul_eq_mul,g.ne']⟩

theorem expected (w : I → ℝ) (σ : I → Mat Joint) (M : Operator Joint) :
    BinaryStates.probability M (blend w σ) = ∑ i, w i * BinaryStates.probability M (σ i) := by
  simp only [BinaryStates.probability,blend,Matrix.mul_sum,Matrix.mul_smul,Matrix.trace_sum,
    Matrix.trace_smul,Complex.real_smul,Complex.re_sum,Complex.re_ofReal_mul]

open scoped ComplexOrder MatrixOrder in
theorem blend_state (p : Law w) (h : ∀ i, State (σ i)) : State (blend w σ) := by
  constructor
  · apply Matrix.nonneg_iff_posSemidef.mp
    exact sum_nonneg fun i _ => ((h i).positive.smul (p.1 i)).nonneg
  simp only [blend,Matrix.trace_sum,Matrix.trace_smul,fun i => (h i).normalized,
    Complex.real_smul,mul_one,← Complex.ofReal_sum,p.2,Complex.ofReal_one]

theorem blend_products (p : Law w) (h : ∀ i, Separable (σ i)) : Separable (blend w σ) := by
  unfold Separable at h
  choose K ins g a b h using h
  letI := ins
  refine ⟨Σ i, K i,inferInstance,fun t => w t.1 * g t.1 t.2,fun t => a t.1 t.2,
    fun t => b t.1 t.2,fun t => mul_nonneg (p.1 _) ((h _).1 _),?_,
    fun t => (h _).2.2.1 _,fun t => (h _).2.2.2.1 _,?_⟩
  · rw [Fintype.sum_sigma]
    simpa only [← mul_sum,fun i => (h i).2.1,mul_one] using p.2
  simp only [blend,fun i => (h i).2.2.2.2,density,Finset.smul_sum,smul_smul,
    Fintype.sum_sigma]

end ClockNetwork.SeparableClock
