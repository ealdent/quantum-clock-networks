import Formal.ClockOddMatchRecover

/-!
Move the occupied values into the interval from minus one to one, ignoring empty slots. Equality at the positive endpoint implies that the original masses are exactly those of the folded polygon.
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

def scaled (f : X → ℝ) (R : ℝ) (i : X) := arccos (f i/R)

omit [Fintype X] in
theorem back (y : 0 < R) (w : ∀ i, p i ≠ 0 → |f i| ≤ R) (i : X) (q : p i ≠ 0) :
    cosLevels (scaled f R) i = f i/R := by
  have a : |f i/R| ≤ 1 := by rw [abs_div,abs_of_pos y,div_le_one y];exact w i q
  exact Real.cos_arccos (abs_le.mp a).1 (abs_le.mp a).2

theorem reduce (y : 0 < R) (w : ∀ i, p i ≠ 0 → |f i| ≤ R) (n : ℕ) :
    OddLag.moment p (cosLevels (scaled f R)) n = OddLag.moment p f n/R^n := by
  rw [← OddPeak.rescale]
  apply sum_congr rfl
  intro i _
  by_cases a : p i=0
  · simp [a]
  rw [back y w i a]

theorem original {R : ℝ} (y : 0 < R) (w : ∀ i, p i ≠ 0 → |f i| ≤ R) (a : ℝ) :
    OddLag.mass p (cosLevels (scaled f R)) (a/R) = OddLag.mass p f a := by
  simp only [OddLag.mass,sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases b : p i=0
  · simp [b]
  simp only [back y w i b,div_left_inj' y.ne']

theorem winner (y : 0 < R) (w : ∀ i, p i ≠ 0 → |f i| ≤ R) (v : ∀ i, 0 ≤ p i)
    (o : ∑ i, p i = 1) (h : Quiet p f k)
    (e : OddLag.moment p f (2*k+1) = R^(2*k+1)/(2:ℝ)^(2*k)) :
    OddLag.mass p f = OddLag.mass (OddPeak.law k) (OddPeak.values k R) := by
  have b : Maximal p (scaled f R) k := by
    refine ⟨v,o,fun j m => ?_,?_⟩
    · rw [reduce y w,h j m,zero_div]
    rw [reduce y w,e,div_right_comm,div_self (pow_ne_zero _ y.ne')]
  have g : Maximal (OddPeak.law k) (OddPeak.angles k) k :=
    ⟨fun i => (OddPeak.positive k i).le,OddPeak.normalized k,OddPeak.low k,OddPeak.exact_moment k⟩
  funext a
  rw [← original y w a,unique b g,OddLag.mass,OddLag.mass]
  simp only [OddPeak.values,eq_div_iff y.ne',mul_comm R]

end ClockNetwork.OddMatch
