import Formal.ClockDensityCharacters

/-!
Average against a shifted exponential. Every undesired frequency
cancels exactly, even after translation by an arbitrary real T.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Density
open Readout Resonance Register Offset Apparatus Grouped

open Storage
variable {Y : Type} [Fintype Y] {ω : Y → ℝ}
open scoped ComplexConjugate

open FiniteDial

def wave (ω : Y → ℝ) (c : Y → ℂ) (t : ℝ) := ∑ j, c j * rotation (ω j) t

variable {A : Type} [Fintype A] {i : Y} (D : Sample (offsets ω i) A)

theorem orthogonal (T : ℝ) (j : Y) :
    (∑ k, (D.prob k:ℂ) * rotation (ω j-ω i) (T+D.time k)) =
      if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst j
    simp only [if_true,sub_self,rotation,zero_mul,Complex.ofReal_zero,Complex.exp_zero,
      mul_one,← Complex.ofReal_sum,D.total,Complex.ofReal_one]
  rw [if_neg h]
  have f := D.zero ⟨j,Ne.symm h⟩
  change ∑ k, (D.prob k:ℂ) * rotation (ω j-ω i) (D.time k) = 0 at f
  simp_rw [rotation_add,mul_left_comm (↑(D.prob _)) (rotation _ T),← mul_sum,f,mul_zero]

theorem one_shift (T : ℝ) (j : Y) (c : ℂ) :
    (∑ k, (D.prob k:ℂ) * (c * rotation (ω j) (T+D.time k) * rotation (-ω i) (T+D.time k))) =
      if i = j then c else 0 := by
  simp_rw [mul_assoc c,← sub,mul_left_comm (↑(D.prob _)) c,← mul_sum,orthogonal D]
  split <;> simp

theorem extract (T : ℝ) (c : Y → ℂ) :
    (∑ k, (D.prob k:ℂ) * (wave ω c (T+D.time k) * rotation (-ω i) (T+D.time k))) = c i := by
  unfold wave
  simp only [sum_mul,mul_sum]
  rw [sum_comm]
  simp only [one_shift D T,sum_ite_eq,mem_univ,if_true]

end ClockNetwork.Density
