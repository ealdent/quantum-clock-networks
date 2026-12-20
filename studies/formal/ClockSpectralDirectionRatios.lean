import Formal.ClockSpectralDirectionApproximation

/-!
Reversal conjugates the Fourier coefficients. A ratio
of a conjugate to the original coefficient is an admissible
target phase precisely when every equal-rate product is real.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.SpectralDirection
open Readout Resonance Register Offset Apparatus Grouped

open Density Storage
open scoped ComplexConjugate
variable {I J : Type} [Fintype I] {ω : I → ℝ} {z c : I → ℂ} {ε : ℝ}

def ratio (c : I → ℂ) (i : I) := conj (c i) / c i

theorem nonzero (h : ∀ i, c i ≠ 0) (m : I → ℕ) : word c m ≠ 0 :=
  prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (h i))

omit [Fintype I] in
theorem unit (h : ∀ i, c i ≠ 0) (i : I) : ‖ratio c i‖ = 1 := by
  rw [ratio,norm_div,RCLike.norm_conj,div_self (norm_ne_zero_iff.mpr (h i))]

theorem ratio_word (c : I → ℂ) (m : I → ℕ) : word (ratio c) m = conj (word c m)/word c m := by
  simp only [word,ratio,div_pow,prod_div_distrib,map_prod,map_pow]

theorem real_iff {x : ℂ} : x.im = 0 ↔ conj x = x := by
  constructor
  · intro h
    exact Complex.ext (by simp) (by simp [h])
  intro h
  have r := congrArg Complex.im h
  rw [Complex.conj_im] at r
  linarith

theorem criterion (h : ∀ i, c i ≠ 0) :
    Compatible ω (ratio c) ↔ ¬ Witness ω c := by
  have d (m n : I → ℕ) : word (ratio c) m = word (ratio c) n ↔
      (moment c m n).im = 0 := by
    rw [ratio_word,ratio_word,div_eq_div_iff (nonzero h _) (nonzero h _),
      real_iff,moment,map_mul,starRingEnd_self_apply,mul_comm (conj (word c n))]
  unfold Witness Compatible
  push_neg
  simp_rw [d]

end ClockNetwork.SpectralDirection
