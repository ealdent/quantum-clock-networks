import Formal.ClockOddPeakPolygon

/-!
Scaling the folded cosine law gives exact equality at any positive radius. Its k plus one levels are all distinct, and the lower odd moments vanish.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.OddPeak
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open OddLag (moment First)
open UnitaryClock (Model)
open Filter Topology
variable {X : Type} [Fintype X] {p q f g c r : X → ℝ}
variable {d m k n j : ℕ} {t a b : ℝ}
open Real (cos sin arccos)
open scoped Real
open scoped ComplexConjugate
variable {θ : X → ℝ} {R : ℝ}

def values (k : ℕ) (R : ℝ) (i : Fin (k+1)) := R * cosLevels (angles k) i

theorem moment (k : ℕ) (R : ℝ) (n : ℕ) :
    OddLag.moment (law k) (values k R) n =
      R^n * OddLag.moment (law k) (cosLevels (angles k)) n := by
  simp only [OddLag.moment,values,mul_pow,mul_sum]
  apply sum_congr rfl
  intro i _
  ring

theorem exact (k : ℕ) (R : ℝ) :
    OddLag.moment (law k) (values k R) (2*k+1) = R^(2*k+1)/(2:ℝ)^(2*k) := by
  rw [moment,exact_moment,← mul_div_assoc,mul_one]

theorem first (k : ℕ) (y : 0 < R) : First (law k) (values k R) k := by
  refine ⟨fun j b => ?_,?_⟩
  · rw [moment,low _ _ b,mul_zero]
  rw [exact]
  positivity

theorem within (k : ℕ) (y : 0 < R) (i : Fin (k+1)) : |values k R i| ≤ R := by
  rw [values,abs_mul,abs_of_pos y]
  exact mul_le_of_le_one_right y.le (Real.abs_cos_le_one _)

theorem raised (k : ℕ) (R : ℝ) : values k R 0 = R := by
  simp [values,cosLevels,angles,angle]

theorem distinct (k : ℕ) (y : 0 < R) : Function.Injective (values k R) := by
  have b : 0 < BandClock.tick (2*k+1) := by rw [BandClock.tick];positivity
  have e (i : Fin (k+1)) : angles k i ∈ Set.Icc 0 π := by
    rw [angles,angle,BandClock.tick]
    constructor
    · positivity
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    have w : (i.val:ℝ) ≤ k := by exact_mod_cast (show i.val ≤ k by omega)
    push_cast
    nlinarith [Real.pi_pos]
  intro i j h
  have a := Real.strictAntiOn_cos.injOn (e i) (e j) (mul_left_cancel₀ y.ne' h)
  exact Fin.ext (Nat.cast_injective (R:=ℝ) (mul_right_cancel₀ b.ne' a))

end ClockNetwork.OddPeak
