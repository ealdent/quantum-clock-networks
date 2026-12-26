import Formal.ClockWitnessArrayRead

/-!
Normalize the reciprocal prices in the exact physical
norm, which differs from the probability of the pair's
agreement. The resulting scores saturate every line.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Witness
open Readout Resonance Register

variable {d : ℕ} [NeZero d]

open Real

def size (d : ℕ) [NeZero d] (a : ℝ) := resource (d:=d) (fun q => (price a q)⁻¹)
def amplitude (a : ℝ) (q : ZMod d) := (price a q)⁻¹ / √(size d a)
def accuracy (d : ℕ) [NeZero d] (a : ℝ) := ∑ q : ZMod d, amplitude a q ^ 2
def optimum (d : ℕ) [NeZero d] (a : ℝ) := ((∑ q : ZMod d, amplitude a q)^2) / (d:ℝ)

variable {a : ℝ} (h : 0 ≤ a)
include h
theorem size_pos : 0 < size d a :=
  sum_pos (fun i _ => mul_pos (inv_pos.mpr (cap_pos i))
    (pow_pos (inv_pos.mpr (price_pos h i)) 2)) univ_nonempty

theorem normalized : resource (d:=d) (amplitude a) = 1 := by
  simp only [resource,amplitude,div_pow,Real.sq_sqrt (size_pos h).le,
    mul_div_assoc',← sum_div]
  exact div_self (size_pos h).ne'

theorem value :
    (1 + a*(1-accuracy d a)) = (∑ q : ZMod d, (price a q)⁻¹) / size d a := by
  have g (q : ZMod d) : (capacity q)⁻¹ * amplitude a q ^ 2 +
      a * ((capacity q)⁻¹ * amplitude a q ^ 2 - amplitude a q ^ 2) =
      (price a q)⁻¹ / size d a := by
    calc
      _ = price a q * amplitude a q ^ 2 := by rw [price,excess];ring
      _ = _ := by
        rw [amplitude,div_pow,Real.sq_sqrt (size_pos h).le]
        have k := (price_pos h q).ne'
        field_simp
  have b := sum_congr (s₁:=univ) rfl fun q _ => g q
  simp only [sum_add_distrib,← mul_sum,sum_sub_distrib,← sum_div] at b
  change resource (d:=d) (amplitude a) + a * (resource (d:=d) (amplitude a) - accuracy d a) = _ at b
  rwa [normalized h] at b

theorem optimal_score : optimum d a = factor d a * (1+a*(1-accuracy d a)) := by
  rw [value h]
  simp only [optimum,amplitude,← sum_div,div_pow,Real.sq_sqrt (size_pos h).le,
    factor,inverseMean]
  ring

omit h in
theorem agreement_formula (b : ℝ) :
    accuracy d b = lengthSq (d:=d) (price b) / size d b := by
  have j : 0 ≤ size d b := sum_nonneg fun q _ =>
    mul_nonneg (inv_pos.mpr (cap_pos q)).le (sq_nonneg _)
  simp only [accuracy,amplitude,div_pow,Real.sq_sqrt j,← sum_div,lengthSq]

end ClockNetwork.Witness
