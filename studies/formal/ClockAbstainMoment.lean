import Formal.ClockAbstainDephase

/-!
A source-independent upper bound comes from the second
trigonometric moment of the energy populations. It
simultaneously controls abstention and the advantage of
a forced direction guess.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Abstain
open Readout Resonance Register Offset Apparatus Grouped

open ExchangeRead BinaryStates BinarySign EnergyShell Selection Witness Real
open Frozen (pop)
open scoped ComplexConjugate
variable {X Y Z J : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype J]
variable {H F : Z → ℝ} {t s : ℝ} {f : Bool} {ρ σ : Mat Z}
variable {i j : Z} {T : Operator Z} {U : Bool → Operator Z}
variable {M : Operator (Z × Z)} {V : Bool → Operator (Z × Z)} {x y : Z × Z}

def angle2 (F : Z → ℝ) (s : ℝ) (i : Z) := 2*(F i*s)
def cosine (F : Z → ℝ) (ρ : Mat Z) (s : ℝ) := ∑ i, pop ρ i * cos (angle2 F s i)
def sine (F : Z → ℝ) (ρ : Mat Z) (s : ℝ) := ∑ i, pop ρ i * sin (angle2 F s i)
def moment (F : Z → ℝ) (ρ : Mat Z) (s : ℝ) := cosine F ρ s ^ 2 + sine F ρ s ^ 2

theorem weights (h : State ρ) : ∑ x : Z × Z, population ρ x = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [population,← mul_sum,Frozen.total h,mul_one]

theorem wave_sum (F : Z → ℝ) (ρ : Mat Z) (s : ℝ) :
    ∑ x, population ρ x * cos (2*angle F s x.1 x.2) = moment F ρ s := by
  rw [Fintype.sum_prod_type,moment,cosine,sine,sq,sq,sum_mul,sum_mul,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  have e : 2*angle F s i j = angle2 F s i - angle2 F s j := by
    rw [angle,angle2,angle2];ring
  change (pop ρ i * pop ρ j) * cos (2*angle F s i j) = _
  rw [e,cos_sub];ring

theorem second (h : State ρ) (F : Z → ℝ) (s : ℝ) :
    ∑ x, population ρ x * (1 - cos (angle F s x.1 x.2)^2) = (1-moment F ρ s)/2 := by
  have p (x : Z × Z) : population ρ x * (1 - cos (angle F s x.1 x.2)^2) =
      (population ρ x - population ρ x * cos (2*angle F s x.1 x.2))/2 := by
    rw [cos_two_mul];ring
  simp only [p,← sum_div,sum_sub_distrib,weights h,wave_sum]

theorem budget (h : State ρ) (F : Z → ℝ) (s : ℝ) :
    rate F ρ s ≤ (1-moment F ρ s)/2 := by
  rw [← second h]
  refine sum_le_sum fun x _ => ?_
  rw [formula]
  have c := abs_cos_le_one (angle F s x.1 x.2)
  have u := (data h x).1.trans (data h x).2
  have b := mul_le_of_le_one_right (abs_nonneg (cos (angle F s x.1 x.2))) c
  rw [← sq,sq_abs] at b
  split
  · exact mul_le_mul_of_nonneg_left (by linarith) u
  exact mul_nonneg u (by linarith)

theorem half (h : State ρ) (F : Z → ℝ) (s : ℝ) : rate F ρ s ≤ 1/2 :=
  (budget h F s).trans (by unfold moment; nlinarith [sq_nonneg (cosine F ρ s),sq_nonneg (sine F ρ s)])

end ClockNetwork.Abstain
