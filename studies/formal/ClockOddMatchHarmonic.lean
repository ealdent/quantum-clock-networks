import Formal.ClockOddMatchMoment

/-!
Equality at the positive Chebyshev bound forces every occupied angle to satisfy cos(mθ) = 1. Thus the entire cosine sequence is periodic and mirror-symmetric within a period.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.OddMatch
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open OddLag (moment First mass)
open OddPeak (cosLevels harmonicSum Quiet)
open Real (cos sin arccos)
open scoped Real ComplexConjugate
open Filter Topology
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {p f θ : X → ℝ} {q g φ : Y → ℝ}
variable {k j n m : ℕ} {R : ℝ}

def coef (p θ : X → ℝ) (n : ℕ) := ∑ i, p i * cos (n * θ i)
def Maximal (p θ : X → ℝ) (k : ℕ) :=
  (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧ Quiet p (cosLevels θ) k ∧
    OddLag.moment p (cosLevels θ) (2*k+1) = 1/(2:ℝ)^(2*k)

theorem supported (h : Maximal p θ k) (i : X) (b : p i ≠ 0) :
    cos (((2*k+1:ℕ):ℝ)*θ i) = 1 := by
  have a := OddPeak.identity h.2.2.1
  rw [h.2.2.2,mul_div_cancel₀ _ (by positivity : (2:ℝ)^(2*k) ≠ 0),← h.2.1] at a
  have t := (sum_eq_sum_iff_of_le (fun j _ =>
    mul_le_of_le_one_right (h.1 j) (Real.cos_le_one (((2*k+1:ℕ):ℝ)*θ j)))).mp a
  exact (mul_eq_left₀ b).mp (t i (mem_univ i))

theorem interval (h : Maximal p θ k) (i : X) (b : p i ≠ 0) :
    sin (((2*k+1:ℕ):ℝ)*θ i) = 0 := by
  have w := Real.sin_sq_add_cos_sq (((2*k+1:ℕ):ℝ)*θ i)
  rw [supported h i b] at w
  nlinarith

theorem periodic (h : Maximal p θ k) (n : ℕ) : coef p θ (n+(2*k+1)) = coef p θ n := by
  unfold coef
  apply sum_congr rfl
  intro i _
  by_cases b : p i = 0
  · simp [b]
  rw [Nat.cast_add,add_mul,Real.cos_add,supported h i b,interval h i b,mul_one,mul_zero,sub_zero]

theorem mirror (h : Maximal p θ k) (b : n ≤ 2*k+1) :
    coef p θ (2*k+1-n) = coef p θ n := by
  unfold coef
  apply sum_congr rfl
  intro i _
  by_cases a : p i = 0
  · simp [a]
  rw [Nat.cast_sub b,sub_mul,Real.cos_sub,supported h i a,interval h i a,
    one_mul,zero_mul,add_zero]

end ClockNetwork.OddMatch
