import ClockFlow.TickMotion

/-! The first moment of the finite Neumann integrals. -/
noncomputable section
namespace ClockFlow.Tick
open Finset
variable {ι : Type*} {s : Finset ι} {freq : ι → ℝ} {x v : ι → ℝ → ℝ} {t : ℝ}

theorem area (unit : ∑ j ∈ s, (x j t)^2 = 1)
    (tan : ∑ j ∈ s, x j t*v j t = 0) :
    ∑ i ∈ s, ∑ j ∈ s, wr x v i j t ^ 2 = 2 * ∑ i ∈ s, v i t ^ 2 := by
  have h : ∑ i ∈ s, ∑ j ∈ s, wr x v i j t*x j t*v i t = -∑ i ∈ s, v i t^2 := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_mul, inner_sum x v unit tan]
    ring
  have flip : ∑ i ∈ s, ∑ j ∈ s, wr x v j i t*x i t*v j t =
      ∑ j ∈ s, ∑ i ∈ s, wr x v j i t*x i t*v j t := sum_comm
  calc
    _ = ∑ i ∈ s, ∑ j ∈ s, (-(wr x v j i t*x i t*v j t) -
        wr x v i j t*x j t*v i t) := by
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      unfold wr
      ring
    _ = _ := by
      simp only [sum_sub_distrib, sum_neg_distrib]
      rw [flip, h]
      ring

def term (freq : ι → ℝ) (x v : ι → ℝ → ℝ) (t : ℝ) (i j : ι) :=
  freq i * (wr x v i j t ^ 2 / (freq j - freq i))

theorem pair (inj : Function.Injective freq) (i j : ι) :
    term freq x v t i j + term freq x v t j i = -(wr x v i j t ^ 2) := by
  by_cases h : j = i
  · subst j; simp [term,wr]
  unfold term
  rw [skew x v j i, neg_sq, ← neg_sub (freq j) (freq i)]
  have n := sub_ne_zero.mpr (inj.ne h)
  field_simp
  ring

theorem moment (inj : Function.Injective freq) (unit : ∑ j ∈ s, (x j t)^2 = 1)
    (tan : ∑ j ∈ s, x j t*v j t = 0) :
    ∑ i ∈ s, freq i * invariant s freq x v i t =
      (∑ i ∈ s, freq i * x i t^2) - ∑ i ∈ s, v i t^2 := by
  have h : ∑ i ∈ s, ∑ j ∈ s, (term freq x v t i j + term freq x v t j i) =
      ∑ i ∈ s, ∑ j ∈ s, -(wr x v i j t ^ 2) :=
    sum_congr rfl fun i _ => sum_congr rfl fun j _ => pair inj i j
  simp only [sum_add_distrib,sum_neg_distrib, area unit tan] at h
  have swap : ∑ i ∈ s, ∑ j ∈ s, term freq x v t j i =
      ∑ j ∈ s, ∑ i ∈ s, term freq x v t j i := sum_comm
  rw [swap] at h
  simp only [invariant, mul_add, mul_sum, sum_add_distrib]
  unfold term at h
  linarith

end ClockFlow.Tick
