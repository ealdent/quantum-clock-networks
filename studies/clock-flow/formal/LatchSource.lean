import ClockFlow.Latch
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Pull back the successful preparation of a persistent record
to a test of the source orbit. An environment is included in the
success vectors. The step input need not be orthogonal. -/
noncomputable section
namespace ClockFlow.Source
open Finset Latch
variable {A B : Type*} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    {q : ℝ} {K : A →ₗ[ℂ] B} {s : ℤ → A} {M : B → B}

structure Writer (K : A →ₗ[ℂ] B) (s : ℤ → A) (M : B → B) (q : ℝ) : Prop where
  shrink : ∀ x, ‖K x‖ ≤ ‖x‖
  chance : ∀ i, ‖K (s i)‖^2 = q
  grid : Grid (fun n _ => K (s n) : ℤ → Unit → B) M

theorem unambiguous (h : Writer K s M q) (i j : ℤ) :
    inner ℂ (K (s i)) (K (s j)) = if i = j then (q:ℂ) else 0 := by
  split_ifs with p
  · subst j
    rw [inner_self_eq_norm_sq_to_K,← h.chance i]
    simp
  exact all_dates h.grid p () ()

theorem budget (h : Writer K s M q) (D : Finset ℤ) (z : ℤ → ℂ) :
    q * (∑ i ∈ D, ‖z i‖^2) ≤ ‖∑ i ∈ D, z i • s i‖^2 := by
  apply le_trans _ (pow_le_pow_left₀ (norm_nonneg _) (h.shrink _) 2)
  rw [map_sum,← inner_self_eq_norm_sq (𝕜 := ℂ),mul_sum]
  simp only [map_smul,inner_sum,sum_inner,map_sum]
  apply le_of_eq
  refine sum_congr rfl fun i hi => ?_
  rw [sum_eq_single_of_mem i hi]
  · rw [inner_self_eq_norm_sq,norm_smul,mul_pow,h.chance,mul_comm]
  · intro j _ hj
    rw [inner_smul_left,inner_smul_right,unambiguous h,if_neg hj]
    simp

theorem no_repeat (h : Writer K s M q) (p : 0 < q)
    {i j : ℤ} (n : i ≠ j) (a : ℂ) : s i ≠ a • s j := by
  intro l
  have e := unambiguous h i j
  rw [if_neg n,l,map_smul,inner_smul_left,unambiguous h,if_pos rfl] at e
  have g := h.chance i
  have u : a = 0 := by simpa [p.ne'] using e
  rw [l,u,zero_smul,map_zero,norm_zero] at g
  nlinarith

end ClockFlow.Source
