import Formal.ClockLastSignalDates

/-!
With all short lags zero, an informative triple in a first complete window must occupy the endpoints and the midpoint. The condition is symmetric in the port labels.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LastSignal
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection SignWindow RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X : Type} [Fintype X] {U : Mat X} {x y : X → ℂ}
variable {a b : ℝ} {z w : ℂ} {n m i j k t d : ℕ}
variable {f g : ℕ → X → ℂ} {c : ℕ → ℂ}
open SignWindow (lag)
open LateSign (triangle echo)
open LastWindow (Gap Delayed Witness Coordinates)
open LateSign (peak stay leak)
variable {l s : ℕ}

def Covers (s t i j k : ℕ) :=
  (i=s ∨ j=s ∨ k=s) ∧ (i=s+t ∨ j=s+t ∨ k=s+t) ∧
  (i=s+2*t ∨ j=s+2*t ∨ k=s+2*t)

theorem repeated (u : Orbit f) (i j : ℕ) : signal f i i j = 0 := by
  rw [signal,mark,u.normal,one_mul,← dual (f i) (f j),Complex.mul_conj,
    Complex.ofReal_im,abs_zero]

theorem short (u : Orbit f) (q : Gap f t) (r : i ≤ j) (h : j < i+t) (k : ℕ) :
    signal f i j k = 0 := by
  rcases r.eq_or_lt with rfl|e
  · exact repeated u _ _
  rw [signal,mark,LastWindow.quiet u q e h,zero_mul,zero_mul,Complex.zero_im,abs_zero]

open scoped Classical

theorem ordered (u : Orbit f) (q : Gap f t) (p : 0 < t)
    (l : s ≤ i) (r : i ≤ j) (g : j ≤ k) (h : k ≤ s+2*t) :
    signal f i j k = if Covers s t i j k then |(triangle f t t).im| else 0 := by
  rcases lt_or_ge j (i+t) with a|a
  · rw [if_neg (by unfold Covers; omega),short u q r a]
  rcases lt_or_ge k (j+t) with b|b
  · rw [if_neg (by unfold Covers; omega),rotate,short u q g b]
  rw [if_pos (by unfold Covers; omega),show i=s by omega,
    show j=s+t by omega,show k=s+2*t by omega,center u]

theorem placement (u : Orbit f) (q : Gap f t) (p : 0 < t)
    (a : i ∈ Set.Icc s (s+2*t)) (b : j ∈ Set.Icc s (s+2*t)) (c : k ∈ Set.Icc s (s+2*t)) :
    signal f i j k = if Covers s t i j k then |(triangle f t t).im| else 0 := by
  have rot (i j k : ℕ) : Covers s t i j k = Covers s t j k i := by
    apply propext; unfold Covers; omega
  have sw (i j k : ℕ) : Covers s t i j k = Covers s t j i k := by
    apply propext; unfold Covers; omega
  rcases le_total i j with r|r
  · rcases le_total j k with l|l
    · exact ordered u q p a.1 r l c.2
    rcases le_total k i with e|e
    · rw [rotate,rot,rotate,rot]
      exact ordered u q p c.1 e r b.2
    rw [rotate,rot,swap,sw,rotate,rot,rotate,rot]
    exact ordered u q p a.1 e l b.2
  rcases le_total i k with l|l
  · rw [swap,sw]
    exact ordered u q p b.1 r l c.2
  rcases le_total j k with e|e
  · rw [rotate,rot]
    exact ordered u q p b.1 e l a.2
  rw [rotate,rot,swap,sw]
  exact ordered u q p c.1 e r a.2

end ClockNetwork.LastSignal
