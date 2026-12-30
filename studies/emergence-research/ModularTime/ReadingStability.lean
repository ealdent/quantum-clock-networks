import ModularTime.DistanceScale
import ModularTime.PassingStability

open Set Filter Topology
open scoped ComplexConjugate InnerProductSpace
noncomputable section
namespace ModularTime.Comparison.Noise
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
variable {J : H → H → K}
namespace Frame
variable [CompleteSpace H] (C : Frame H) {z : ℂ} {ξ : K} {x : H}

open Real

theorem nonzero_part (h : copies J) (r : ξ ∈ accepted J C.passed)
    (e : ‖x‖ = 1) (p : prob C.g x < 1) :
    ∃ b t : ℝ, 0 < b ∧ b < 1 ∧
    (1-prob C.g x)*separate x (C.dated b t)^2 ≤ 2*‖J x x-ξ‖^2 := by
  obtain ⟨w,a,u⟩ := C.stable_exp h r e p
  obtain ⟨b,m,n,j⟩ := represent a
  refine ⟨b,(cayley w).im,m,n,?_⟩
  rw [j] at u
  rw [dated,unit_misses e (C.raw_nonzero _ _)]
  exact u

/-- Distance to the line selected by the given ground probability. -/
theorem stabilized (h : copies J) (r : ξ ∈ accepted J C.passed)
    (e : ‖x‖ = 1) {a : ℝ} (w : prob C.g x = a) (p : 0 < a) (q : a < 1) :
    ∃ t : ℝ, (1-a)*separate x (C.dated a t)^2 ≤
      2*(1+√(2/a))^2*‖J x x-ξ‖^2 := by
  obtain ⟨b,t,m,n,j⟩ := C.nonzero_part h r e (w.trans_lt q)
  rw [w] at j
  have u := C.to_scale e w p q m n t
  have k : separate (C.dated a t) (C.dated b t) ≤ √(2/a)*separate x (C.dated b t) := by
    apply le_of_sq_le_sq _ (mul_nonneg (sqrt_nonneg _) (separate_nonneg _ _))
    rw [mul_pow,sq_sqrt (by positivity),div_mul_eq_mul_div,le_div_iff₀ p]
    linarith
  have f : separate x (C.dated a t) ≤ (1+√(2/a))*separate x (C.dated b t) := by
    rw [add_mul,one_mul]
    exact (triangle e (C.unit_dated b t) (C.unit_dated a t)).trans (add_le_add le_rfl k)
  refine ⟨t,?_⟩
  have g := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (separate_nonneg _ _) f 2)
    (sub_pos.mpr q).le
  linarith [mul_le_mul_of_nonneg_left j (sq_nonneg (1+√(2/a)))]

theorem balanced_line (h : copies J) (r : ξ ∈ accepted J C.passed)
    (e : ‖x‖ = 1) (w : prob C.g x = 1/2) :
    ∃ t : ℝ, separate x (C.dated (1/2) t)^2 ≤ 36*‖J x x-ξ‖^2 := by
  obtain ⟨t,u⟩ := C.stabilized h r e w (by norm_num) (by norm_num)
  rw [show √(2/(1/2)) = 2 by rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num] at u
  exact ⟨t,by linarith⟩

end Frame

end ModularTime.Comparison.Noise
end
