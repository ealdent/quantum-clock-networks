import Formal.ClockLampProfileSignal

/-!
Keep the signs of the original row differences as fixed labels.
The two resulting pools provide nearly the original positive
and negative amounts at each new group of visits.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampProfile
open Readout Resonance Register Offset Apparatus Grouped

open LampOrder LampOrbit LampLimit LampCut FiniteDial Spectrum Storage
variable {I J A Y : Type} [Fintype I] [Fintype J] [Fintype A] [Fintype Y]
variable {a d z ε : ℝ} {n : ℕ}
open Stationary LampFrame
variable {X : Type} [Fintype X] {F K P : Operator X} {b : ℝ}
variable (B : Bands K levels) (W : HiddenBit.Twins F K P b)
variable (R : Rule levels a A)

def high (x y : A → ℝ) := ∑ i, if 0 ≤ x i then y i else 0

def low (x y : A → ℝ) := ∑ i, if 0 ≤ x i then 0 else y i

theorem pools {x y f : A → ℝ} (z : ∑ i, x i = 0) (e : ∀ i, |y i-x i| ≤ f i) :
    amount x - ∑ i, f i ≤ high x y ∧ amount x - ∑ i, f i ≤ -low x y := by
  have g (i : A) : 0 ≤ f i := (abs_nonneg _).trans (e i)
  constructor
  · rw [← rises z,← sum_sub_distrib,high]
    apply sum_le_sum
    intro i _
    rw [rise]
    split_ifs with h
    · rw [max_eq_left h]
      linarith only [(abs_le.mp (e i)).1]
    rw [max_eq_right (le_of_not_ge h)]
    linarith only [g i]
  rw [← falls z,← sum_sub_distrib,low,← sum_neg_distrib]
  apply sum_le_sum
  intro i _
  rw [rise,Pi.neg_apply]
  split_ifs with h
  · rw [max_eq_right (neg_nonpos.mpr h)]
    linarith only [g i]
  rw [max_eq_left (neg_nonneg.mpr (le_of_not_ge h))]
  linarith only [(abs_le.mp (e i)).2]

def budget (ε p : ℝ) := LampOrbit.share ε * (p-2*ε)

omit [Fintype J] in
theorem capacity (s : SymmetricOp K) (p : Sharp P)
    {t : A × J → ℝ} (q : Hits R ε t) (e : 0 < ε) (j : J) :
    let x := LampCut.delta B W R
    let y := row B W R t j
    budget ε (amount x) ≤ LampOrbit.share ε * high x y ∧
    budget ε (amount x) ≤ -(LampOrbit.share ε * low x y) := by
  have u := pools (blind B W s R) (LampProfile.stable B W R s p q e j)
  rw [← sum_mul,R.total,one_mul] at u
  simpa only [budget, mul_neg] using And.intro
    (mul_le_mul_of_nonneg_left u.1 (share_pos e).le)
    (mul_le_mul_of_nonneg_left u.2 (share_pos e).le)

end ClockNetwork.LampProfile
