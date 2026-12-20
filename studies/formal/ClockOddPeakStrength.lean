import Formal.ClockOddPeakSource

/-!
The exact best coefficient of equal-gap three-date advantage at fixed onset order and occupied energy radius. The optimizer uses the minimum dimension compatible with this order.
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

def cap (k : ℕ) (R : ℝ) := R^(2*k+1)/(2:ℝ)^(2*k) /
  (2*k+1).factorial / Real.sqrt 3 * OddScore.shape (2*k+1) 1 1

def leadingGain (C : Model U) (x : X → ℂ) (k : ℕ) :=
  OddScore.gain C x k * OddScore.shape (2*k+1) 1 1

theorem expand (C : Model U) (x : X → ℂ) (k : ℕ) :
    leadingGain C x k =
      |OddLag.moment (OddLag.weight C x) (OddFlip.levels C x) (2*k+1)| /
        (2*k+1).factorial / Real.sqrt 3 * OddScore.shape (2*k+1) 1 1 := by
  simp only [leadingGain,OddScore.gain,OddPower.scale,OddFlip.levels,abs_div,abs_mul,
    abs_pow,abs_neg,abs_one,one_pow,one_mul,Nat.abs_cast]

theorem ceiling (e : dot x x = 1)
    (h : First (OddLag.weight C x) (OddFlip.levels C x) k)
    (y : 0 < R) (r : ∀ i, OddLag.weight C x i ≠ 0 → |OddFlip.levels C x i| ≤ R) :
    leadingGain C x k ≤ cap k R := by
  have g := OddLag.normalized C e
  have a := (OddLag.range h (OddLag.centered C.F g)).1
  rw [expand,cap]
  have v : 0 < OddScore.shape (2*k+1) 1 1 := sub_pos.mpr (OddPower.strict a zero_lt_one zero_lt_one)
  have b := occupied (OddLag.nonnegative C x) g (k:=k) h.vanish y r
  gcongr

theorem sharp (a : 0 < k) (y : 0 < R) (b : R < π) :
    ∃ (U : Mat (Fin (k+1))) (C : Model U) (x : Fin (k+1) → ℂ), dot x x = 1 ∧
      Function.Injective C.F ∧ (∀ i, 0 < OddLag.weight C x i ∧ |OddFlip.levels C x i| ≤ R) ∧
      First (OddLag.weight C x) (OddFlip.levels C x) k ∧
      Tendsto (fun t : ℝ => (OddScore.score C x 1 1 t - 1/2) / t^(2*k+1))
        (𝓝[>] 0) (𝓝 (cap k R)) := by
  obtain ⟨U,C,x,e,i,w,z⟩ := realization a y b
  have h : First (OddLag.weight C x) (OddFlip.levels C x) k := by
    rw [w,z]
    exact first k y
  have l : leadingGain C x k = cap k R := by
    rw [expand,w,z,exact,abs_of_pos (by positivity : 0 < R^(2*k+1)/(2:ℝ)^(2*k)),cap]
  refine ⟨U,C,x,e,i,?_,h,?_⟩
  · rw [w,z]
    exact fun j => ⟨positive k j,within k y j⟩
  rw [← l]
  exact OddScore.limit e h zero_lt_one zero_lt_one

end ClockNetwork.OddPeak
