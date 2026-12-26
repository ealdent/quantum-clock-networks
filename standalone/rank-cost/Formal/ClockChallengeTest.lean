import Formal.ClockChallengePoint

/-!
A bound for translated events also controls the difference of
expectations of any test with values between zero and one.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Challenge
open Readout Resonance Register Offset Apparatus Storage

variable {X I Y Z : Type} [Fintype X] [Fintype I] [Fintype Y] [Fintype Z]
variable {H P : Operator X}

variable {p : Law I} {g δ : ℝ}

theorem test_bound (h : p.closeBy g δ) (F : ℝ → ℝ)
    (b : ∀ x, F x ∈ Set.Icc 0 1) :
    ∑ i, p.prob i * (F (p.level i) - F (p.level i + g)) ≤ δ := by
  let E := p.footprint ∪ univ.image (fun i => p.level i+g)
  have l (i : I) : p.level i+0 ∈ E := by simp [E,Law.footprint]
  have r (i : I) : p.level i+g ∈ E := mem_union_right _ (mem_image_of_mem _ (mem_univ i))
  let A := {x | atom p g x ≤ atom p 0 x}
  let J := fun x => if x ∈ A then (1:ℝ) else 0
  have c (t : ℝ) : ∑ i, p.prob i * J (p.level i+t) = p.mass A t := by
    simp [J,Law.mass,Law.takes,mul_ite]
  have d (x : ℝ) : (atom p 0 x - atom p g x) * F x ≤
      (atom p 0 x - atom p g x) * J x := by
    by_cases a : x ∈ A
    · rw [show J x = 1 from if_pos a]
      exact mul_le_mul_of_nonneg_left (b x).2 (sub_nonneg.mpr a)
    · rw [show J x = 0 from if_neg a]
      exact mul_le_mul_of_nonpos_left (b x).1 (sub_nonpos.mpr (not_le.mp a).le)
  have u := sum_le_sum (s:=E) fun x _ => d x
  simp only [sub_mul,sum_sub_distrib,integrate p E _ 0 l,integrate p E _ g r,c] at u
  simp only [add_zero] at u
  simp only [mul_sub,sum_sub_distrib]
  apply u.trans
  have w := (abs_le.mp (h A 0)).1
  rw [zero_add] at w
  linarith only [w]

end ClockNetwork.Challenge
