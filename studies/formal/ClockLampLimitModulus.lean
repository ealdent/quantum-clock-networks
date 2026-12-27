import Formal.ClockLampDecisionTarget

/-!
Bound an absolute intensity difference by a product of
amplitudes. Align the one common phase so their overlap is real.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampLimit
open Readout Resonance Register Offset Apparatus Grouped

open scoped ComplexConjugate
open FiniteDial LampDecision Selection Reservoir
variable {A : Type} [Fintype A]

theorem intensity (u v : ℂ) :
    |Complex.normSq u - Complex.normSq v| ≤ ‖u+v‖ * ‖u-v‖ := by
  have e : ((u+v) * conj (u-v)).re = Complex.normSq u - Complex.normSq v := by
    simp only [Complex.mul_re,Complex.conj_re,Complex.add_re,Complex.sub_re,
      Complex.conj_im,Complex.add_im,Complex.sub_im,Complex.normSq_apply]
    ring
  rw [← e]
  apply (Complex.abs_re_le_norm _).trans_eq
  rw [norm_mul,RCLike.norm_conj]

theorem align (z : ℂ) : ∃ c : ℂ, Complex.normSq c = 1 ∧ z * conj c = (‖z‖:ℂ) := by
  by_cases h : z = 0
  · exact ⟨1,by simp,by simp [h]⟩
  have b := norm_ne_zero_iff.mpr h
  refine ⟨z/(‖z‖:ℂ),?_,?_⟩
  · rw [Complex.normSq_eq_norm_sq,norm_div,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _),div_self b,one_pow]
  rw [map_div₀,Complex.conj_ofReal,← mul_div_assoc,Complex.mul_conj,
    Complex.normSq_eq_norm_sq,Complex.ofReal_pow,pow_two]
  exact mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr b)

end ClockNetwork.LampLimit
