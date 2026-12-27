import Frontiers.path_capacity.extensions.SelectedOptimum

/-! Every allowance for failures helps strictly at an interior budget. The required number to lose in order to match the sender has a closed expression. -/
namespace ChosenDate
open RemoteTime PathClock PathMoments Matrix Finset SignalInfo MeasureTheory Real
open scoped MatrixOrder ComplexOrder
noncomputable section
variable {d : ℕ}

open SignalRead DateBit

variable {L q : ℝ}

theorem threshold (h : 0 < L) (v : L ≤ π/2) (p : 0 < q) (u : q ≤ 1) :
    best L q = 1/2 + sin L/2 ↔ q ≤ 1/(1+cos L) := by
  have a := cos_nonneg_of_mem_Icc (x:=L) ⟨by linarith [pi_pos],v⟩
  rw [le_div_iff₀ (by positivity)]
  refine ⟨fun e => ?_,sender_case L v⟩
  by_contra! n
  obtain ⟨t,z,_⟩ := clipped h v p u n
  have w := mul_lt_mul_of_pos_left (gain_falls h t z) h
  rw [show gain L = sin L / L from rfl,mul_div_cancel₀ _ h.ne'] at w
  simp only [best,min_eq_left v,bound,step,if_neg h.ne',if_neg (not_le.mpr n)] at e
  linarith only [e,w]

theorem beats (h : 0 < L) (v : L < π/2) (p : 0 < q) (u : q < 1) :
    1/2 + L/π < best L q := by
  have a := valid h.le v.le p u.le
  have k : step L q < π/2 := by
    apply lt_of_le_of_ne a.hi
    intro z
    rcases a.optimal with r|r|r
    · linarith
    · exact h.ne' r
    rw [z,cos_pi_div_two,add_zero,mul_one] at r
    exact (not_le.mpr u) r
  have w := mul_lt_mul_of_pos_left (gain_falls a.pos k le_rfl) h
  rw [gain,sin_pi_div_two] at w
  rw [best,min_eq_left v.le]
  change 1/2 + L/π < bound L (step L q)
  have z : L*(1/(π/2)) = 2*(L/π) := by ring
  rw [z] at w
  unfold bound
  linarith only [w]

theorem quarter :
    best (π/4) 1 = 3/4 ∧
    best (π/4) (2/3) = 1/2 + 3*√3/16 ∧
    best (π/4) (2-√2) = 1/2 + √2/4 ∧
    4/5 < best (π/4) (2/3) := by
  have a : 0 < π/4 := by positivity
  have v : π/4 ≤ π/2 := by linarith
  have e : step (π/4) (2/3) = π/3 :=
    at_boundary (by positivity) (by linarith) (by norm_num) a (by linarith)
      (by rw [cos_pi_div_three];norm_num)
  have f : best (π/4) (2/3) = 1/2 + 3*√3/16 := by
    simp only [best,min_eq_left v,bound,e,gain,sin_pi_div_three]
    field_simp
    ring
  have z : (2-√2)*(1+cos (π/4)) ≤ 1 := by
    rw [cos_pi_div_four]
    nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  refine ⟨?_,f,?_,?_⟩
  · rw [all_kept _ a.le v]
    field_simp
    ring
  · rw [sender_case _ v z,sin_pi_div_four]
    ring
  rw [f]
  nlinarith [sqrt_nonneg 3,sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

end
end ChosenDate
