import Formal.ClockOddProbeDetector

/-!
For a finite catalogue of sources one short step separates all nonreflected pairs of forward and reverse response tables simultaneously.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.OddProbe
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
open UnitaryClock (Model)
variable {U : Mat X} {C : Model U} {x y : X → ℂ}
variable {a t : ℝ} {z w : ℂ}
open UnitaryAverage (BasisChange)
local instance (priority := 2000) : DecidableEq (Fin 3) := fun a b => Classical.propDecidable (a=b)
variable {W : Mat (X × X)} {b : Bool}

theorem centered (C : Model U) (e : dot x x = 1) :
    OddLag.Centered (OddLag.weight C x) (OddFlip.levels C x) :=
  OddLag.centered _ (OddLag.normalized C e)

theorem neg (s : OddLag.Centered p f) : OddLag.Centered p (-f) := by
  simpa only [OddLag.Centered,OddLag.moment,pow_one,Pi.neg_apply,mul_neg,sum_neg_distrib,
    neg_eq_zero] using s

theorem same (C : Model U) (e : dot x x = 1) (h : dot y y = 1) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), target (value C x t) = target (value C y t) ↔
      OddFlip.law C x = OddFlip.law C y := by
  simpa only [identify,value,OddFlip.law] using separate (OddLag.normalized C e)
    (OddLag.normalized C h) (centered C e) (centered C h)

theorem opposite (C : Model U) (e : dot x x = 1) (h : dot y y = 1) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), target (value C x t) = target (value C y (-t)) ↔
      OddFlip.Opposite C x y := by
  simp only [identify,value,OddFlip.opposite,← reversed]
  exact separate (OddLag.normalized C e) (OddLag.normalized C h) (centered C e)
    (neg (centered C h))

theorem catalogue (C : Model U) (f : Y → X → ℂ) (e : Normal f) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i j,
      (target (value C (f i) t) = target (value C (f j) t) ↔
        OddFlip.law C (f i) = OddFlip.law C (f j)) ∧
      (target (value C (f i) t) = target (value C (f j) (-t)) ↔
        OddFlip.Opposite C (f i) (f j)) := by
  rw [eventually_all]
  intro i
  rw [eventually_all]
  exact fun j => (same C (e i) (e j)).and (opposite C (e i) (e j))

theorem obstruction (w : OddFlip.Opposite C x y) (t : ℝ) :
    value C x t = value C y (-t) := by
  rw [value,value,← reversed]
  exact identical ((OddFlip.opposite C x y).mp w) t

end ClockNetwork.OddProbe
