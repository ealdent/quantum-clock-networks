import Formal.ClockOddPeakScale

/-!
Translate the extremal cosine distribution to build a normalized stationary-pair source for any radius below pi in the standard one-step realization.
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
variable {U : Mat X} {C : Model U} {x : X → ℂ}

def energies (k : ℕ) (R : ℝ) (i : Fin (k+1)) := π + values k R i

theorem allowed (k : ℕ) (y : 0 < R) (b : R < π) : UnitaryClock.Levels (energies k R) := by
  intro i
  have w := abs_le.mp (within k y i)
  rw [energies]
  constructor <;> linarith

theorem center (a : 0 < k) (y : 0 < R) :
    OddLag.center (law k) (energies k R) = values k R := by
  have v := (first k y).vanish 0 a
  norm_num [OddLag.moment] at v
  funext i
  simp only [OddLag.center,energies,OddLag.mean,mul_add,sum_add_distrib,← sum_mul,normalized,
    v,add_zero,one_mul,add_sub_cancel_left]

theorem realization (a : 0 < k) (y : 0 < R) (b : R < π) :
    ∃ (U : Mat (Fin (k+1))) (C : Model U) (x : Fin (k+1) → ℂ), dot x x = 1 ∧
      Function.Injective C.F ∧ OddLag.weight C x = law k ∧ OddFlip.levels C x = values k R := by
  have n (i) := (positive k i).le
  let C := OddFlip.diagonal (allowed k y b)
  have e : Function.Injective C.F :=
    fun _ _ q => distinct k y (add_left_cancel q)
  have w := OddFlip.probability (allowed k y b) n
  refine ⟨_,C,_,OddFlip.unit n (normalized k),e,w,?_⟩
  rw [OddFlip.levels]
  change OddLag.center (OddLag.weight (OddFlip.diagonal (allowed k y b)) _) _ = _
  rw [w]
  exact center a y

end ClockNetwork.OddPeak
