import ClockFlow.Interpolation
import ClockFlow.SharpDistance

/-! Uniqueness of the best degree-s grouping rule requires a spectral
bound at only the s+1 designated extrema. -/
noncomputable section
namespace ClockFlow.Distance
open Finset
variable {s : ℕ} {t : ℝ} {p : ℝ → ℝ}

def Short (s : ℕ) (p : ℝ → ℝ) :=
  ∃ c : Fin (s+1) → ℝ, ∀ x, p x = ∑ i, c i * x^i.val

theorem Short.formula (h : Short s p) (hs : 0 < s) (x : ℝ) :
    p x = ∑ j : Fin (s+1), p (grid j) * lagrange j x := by
  obtain ⟨c,e⟩ := h
  simp only [e,sum_mul,mul_assoc]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun i _ => by
    rw [← mul_sum,interpolate hs x (Nat.le_of_lt_succ i.isLt)]

theorem unique_group (h : Short s p) (hs : 0 < s) (ht : 1 < t)
    (safe : ∀ j : Fin (s+1), |p (grid j)| ≤ 1) :
    p t ≤ wave s t ∧ (p t = wave s t ↔ p = wave s) := by
  have a (j : Fin (s+1)) : 0 ≤ (wave s (grid j) - p (grid j)) * lagrange j t := by
    have w := sq_peak hs j
    have b := sq_nonneg (wave s (grid j)-p (grid j))
    have c := pow_le_pow_left₀ (abs_nonneg _) (safe j) 2
    rw [sq_abs,one_pow] at c
    have d : 0 ≤ 1-wave s (grid j)*p (grid j) := by nlinarith
    convert mul_nonneg d (grid_mass hs ht j).le using 1
    linear_combination (p (grid j) * lagrange j t) * w
  have diff : wave s t - p t = ∑ j : Fin (s+1), (wave s (grid j)-p (grid j))*lagrange j t := by
    rw [← mass_sum hs t,h.formula hs t,← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => (sub_mul _ _ _).symm
  constructor
  · rw [← sub_nonneg,diff]
    exact sum_nonneg fun j _ => a j
  refine ⟨fun sat => ?_,fun e => by rw [e]⟩
  rw [sat,sub_self] at diff
  have same (j : Fin (s+1)) : p (grid j) = wave s (grid j) :=
    (sub_eq_zero.mp ((mul_eq_zero.mp
      ((sum_eq_zero_iff_of_nonneg fun i _ => a i).mp diff.symm j (mem_univ _))).resolve_right
      (right_ne_zero_of_mul (grid_mass hs ht j).ne'))).symm
  funext x
  rw [h.formula hs x,← mass_sum hs x]
  exact sum_congr rfl fun j _ => by rw [same]

end ClockFlow.Distance
