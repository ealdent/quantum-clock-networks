import Formal.ClockOddMatchHarmonic

/-!
The lower odd moments and periodic reflection force all the harmonics. Reverse the cosine recursion to recover every polynomial moment and therefore the full law.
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

theorem odd (h : Maximal p θ k) (b : n < 2*k+1) (w : Odd n) : coef p θ n = 0 := by
  obtain ⟨j,rfl⟩ := w
  have z : Quiet p (cosLevels θ) j :=
    fun l r => h.2.2.1 _ (by omega)
  rw [coef,OddPeak.identity z,h.2.2.1 _ (by omega),mul_zero]

theorem lower (h : Maximal p θ k) (u : 0 < n) (w : n < 2*k+1) :
    coef p θ n = 0 := by
  rcases Nat.even_or_odd n with ⟨j,rfl⟩|b
  · rw [← mirror h w.le]
    exact odd h (by omega) ⟨k-j,by omega⟩
  exact odd h w b

theorem sequence (h : Maximal p θ k) (b : Maximal q φ k) (n : ℕ) :
    coef p θ n = coef q φ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases r : n=0
    · simp [r,coef,h.2.1,b.2.1]
    by_cases l : n < 2*k+1
    · rw [lower h (by omega) l,lower b (by omega) l]
    rw [show n = n-(2*k+1)+(2*k+1) by omega,periodic h,periodic b]
    exact ih _ (by omega)

theorem powers (w : ∀ n, coef p θ n = coef q φ n) (j n : ℕ) :
    harmonicSum p θ j n = harmonicSum q φ j n := by
  induction j generalizing n with
  | zero => simpa only [OddPeak.harmonicSum,pow_zero,mul_one,coef] using w n
  | succ j ih =>
    cases n with
    | zero => rw [OddPeak.zero,OddPeak.zero,← OddPeak.one,← OddPeak.one,ih]
    | succ n =>
      have a := OddPeak.recurrence p θ j n
      have b := OddPeak.recurrence q φ j n
      rw [ih,ih] at a
      linarith

theorem unique (h : Maximal p θ k) (b : Maximal q φ k) :
    OddLag.mass p (cosLevels θ) = OddLag.mass q (cosLevels φ) := by
  apply determine
  intro j _
  rw [← OddPeak.zero,← OddPeak.zero,powers (sequence h b)]

end ClockNetwork.OddMatch
