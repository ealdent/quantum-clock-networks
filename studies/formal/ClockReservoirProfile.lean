import Formal.ClockReservoirMoments

/-!
Normalize the finite ladder and prove its exact
mean, variance and neighboring overlap. All coordinates
are real before the complex tensor products are formed.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Reservoir
open Readout Resonance Register Offset Apparatus

variable (n : ℕ) [NeZero n]

def unit (n : ℕ) (k : ℝ) := height (step n) k / Real.sqrt (mass (step n))
def wave (n : ℕ) (i : Fin n) := (unit n i.val:ℂ)
def position (n : ℕ) (i : Fin n) := level (step n) i.val

theorem mass_at (i : Fin n) :
    Complex.normSq (wave n i) = height (step n) i.val ^ 2 / mass (step n) := by
  rw [wave,Complex.normSq_ofReal,← sq,unit,div_pow,Real.sq_sqrt (mass_pos n).le]

theorem normalized : weight (wave n) = 1 := by
  simp only [weight,mass_at,← sum_div,sum_square,div_self (mass_pos n).ne']

theorem centered : ∑ i, Complex.normSq (wave n i) * position n i = 0 := by
  simp only [mass_at,div_mul_eq_mul_div,position,← sum_div,sum_center,zero_div]

theorem second : ∑ i, Complex.normSq (wave n i) * position n i ^ 2 = spread n := by
  simp only [mass_at,div_mul_eq_mul_div,position,← sum_div,sum_width,raw_width,
    mul_div_cancel_left₀ _ (mass_pos n).ne']

theorem neighbors :
    ∑ i : Fin n, unit n i.val * unit n (i.val + 1:ℝ) = matchRate n := by
  simp only [unit,div_mul_div_comm,← sq,Real.sq_sqrt (mass_pos n).le,← sum_div,
    sum_neighbor,raw_match,mul_div_cancel_left₀ _ (mass_pos n).ne']

end ClockNetwork.Reservoir
