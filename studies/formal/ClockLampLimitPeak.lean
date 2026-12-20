import Formal.ClockLampLimitRecords
import Formal.ClockLampLimitResidual

/-!
A correct answer at the designated time has a strict price
in average success. Count every row carrying the same time.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampLimit
open Readout Resonance Register Offset Apparatus Grouped

open Spectrum HiddenBit Arithmetic
open scoped ComplexConjugate
open Stationary Storage Selection
variable {X : Type} [Fintype X] {F K P : Operator X} {e : ℝ}
variable (D : HiddenBit.Block F K P e) (B : Bands K levels) (s : SymmetricOp K)
variable {α β : ℂ} (o : Setting α β)
open FiniteDial LampDecision
variable {a : ℝ} {A : Type} [Fintype A] (R : Rule levels a A)

def anchor := ∑ i, if R.time i = 0 then R.prob i else 0

def price := (weight (amplitudes 1 1)-ceiling)/(2*ceiling)

theorem price_bounds : 303/10^5 < price ∧ price < 304/10^5 := by
  have m := strict.1
  rw [price,lt_div_iff₀ (by positivity),div_lt_iff₀ (by positivity)]
  constructor <;> linarith [bracket,weight_bounds]

theorem anchor_pos {i : A} (h : R.time i = 0) : 0 < anchor R := by
  refine sum_pos' (fun j _ => ?_) ⟨i,mem_univ i,?_⟩
  · split
    · exact (R.positive _).le
    exact le_rfl
  simp [h,R.positive i]

include o in
theorem square_value :
    ceiling^2 = weight (amplitudes 1 1)^2 -
      Complex.normSq (overlapSum (amplitudes 1 1) (amplitudes α β)) := by
  have h := strict.1
  rw [← formula o,edge] at h ⊢
  exact Real.sq_sqrt (Real.sqrt_pos.mp h).le

include D B s o in
theorem payment (p : Sharp P) (f : SymmetricOp F) :
    best R α β + anchor R * price ≤ 1/2+ceiling := by
  let u := amplitudes 1 1
  let v := amplitudes α β
  let r := fun i => if R.time i = 0 then R.prob i else 0
  have j : ∀ i, r i ≤ (restrict R).prob i := by
    intro i
    dsimp [r,restrict]
    split
    · exact le_rfl
    exact (R.positive i).le
  have k : ∀ i, r i ≠ 0 → Complex.normSq (sample (restrict R) u i) = 1 ∧
      sample (restrict R) v i = 0 := by
    intro i t
    have g : R.time i = 0 := by
      by_contra m
      simp [r,m] at t
    have m := target D B s o p f a e
    simp only [sample,restrict,g]
    exact ⟨m.1,Complex.normSq_eq_zero.mp m.2⟩
  have d := residual (LampLimit.norm (restrict R) u) ((LampLimit.norm (restrict R) v).trans
    (shifted o)) r j k
  rw [gram] at d
  have l : 0 ≤ ∑ i, r i := sum_nonneg fun i _ => by
    dsimp [r]
    split
    · exact (R.positive i).le
    exact le_rfl
  have g : advantage (restrict R) u v ≤ ceiling := (limit _ _ _ (shifted o)).trans_eq (formula o)
  rw [best,add_assoc]
  exact add_le_add le_rfl (loss strict.1 l (show variation (restrict R).prob
    (sample (restrict R) u) (sample (restrict R) v)/2 ≤ ceiling from g) (square_value o) d)

end ClockNetwork.LampLimit
