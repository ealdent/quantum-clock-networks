import Formal.ClockLampCutAssign

/-!
The lamp can be used directly or reversed at each label.
Equally likely input states and equal row probabilities make
these two actions sufficient for optimal decoding.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampCut
open Readout Resonance Register Offset Apparatus Grouped

open LampOrder LampOrbit LampLimit LampDecision FiniteDial Spectrum Storage Onset
variable {A Y : Type} [Fintype A] [Fintype Y] {a d z δ : ℝ}
variable {R : Rule levels a A} {D : Rule levels a (A ⊕ Y)}

def flag (x : Bool) : ZMod 2 := if x then 0 else 1

def hit (p : Results A) (g : A → Bool) := ∑ i, p i (flag (g i))

def rate (p n : Results A) (g : A → Bool) := (1 + hit p g - hit n g)/2

def sign (p n : Results A) (i : A) := decide (n i 0 ≤ p i 0)

def contribution (p n : Results A) (g : A → Bool) (i : A) :=
  p i (flag (g i)) - n i (flag (g i))

variable {p n : Results A} {r : A → ℝ}
variable (m : ∀ i, ∑ j, p i j = r i) (w : ∀ i, ∑ j, n i j = r i)

theorem formula (p n : Results A) (g : A → Bool) :
    rate p n g = 1/2 + (∑ i, contribution p n g i)/2 := by
  simp only [rate,hit,contribution,sum_sub_distrib]
  ring

include m w
omit [Fintype A] in
theorem signed (g : A → Bool) (i : A) :
    contribution p n g i = if g i then LampDecision.diff p n i else -(LampDecision.diff p n i) := by
  have x := (m i).trans (w i).symm
  have j : (univ : Finset (ZMod 2)) = {0,1} := by decide
  simp [j] at x
  cases h : g i <;> simp [contribution,h,flag,LampDecision.diff]
  linarith

theorem best : rate p n (sign p n) = LampDecision.value (LampDecision.diff p n) := by
  rw [formula,LampDecision.value]
  have j (i : A) : contribution p n (sign p n) i = |LampDecision.diff p n i| := by
    rw [signed m w]
    simp only [sign,decide_eq_true_eq,LampDecision.diff]
    split
    · exact (abs_of_nonneg (by linarith)).symm
    exact (abs_of_nonpos (by linarith)).symm
  simp only [j]

theorem dominates (g : A → Bool) : rate p n g ≤ LampDecision.value (LampDecision.diff p n) := by
  rw [formula,LampDecision.value]
  refine add_le_add le_rfl (div_le_div_of_nonneg_right (sum_le_sum fun i _ => ?_) (by norm_num))
  rw [signed m w]
  split
  · exact le_abs_self _
  exact neg_le_abs _

end ClockNetwork.LampCut
