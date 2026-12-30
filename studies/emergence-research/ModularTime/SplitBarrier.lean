import ModularTime.LiftTransference

open Set Filter Topology
open scoped ComplexConjugate InnerProductSpace
noncomputable section
namespace ModularTime.Comparison.Evolution
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable {D C L : H →L[ℂ] H} {k r : ℝ}
variable {b : Band L}
namespace High

theorem residual (f : High D C b r) (h : Leg D C L k) :
    controls b.S (f.D₀ - f.C₀) b.q (k+3*r) := by
  have d := crude f.r0 f.smallD b.low
  have c := crude (mul_nonneg (by norm_num) f.r0) f.smallC b.low
  rw [show f.D₀ - f.C₀ = (D-C + (C-f.C₀)) - (D-f.D₀) by abel,
      show k+3*r = k + 2*r + r by ring]
  exact ((h.anticommutator b).plus c).minus d

theorem improve {u w p q j W : ℝ} (pos : 0 < W) (a : 6*j < u) (u0 : 0 ≤ u)
    (gap : q ≤ 6*(w-p)) (hi : w ≤ W*q) :
    u * p + j * q ≤ (u-(u-6*j)/(6*W)) * w := by
  have s : w/W ≤ q := (div_le_iff₀ pos).mpr (by linarith)
  have l := mul_le_mul_of_nonneg_left s (sub_pos.mpr a).le
  have m : (u-6*j)/(6*W) * w * 6 = (u-6*j) * (w/W) := by field_simp
  have d : 0 ≤ u → u * p + j * q ≤ (u-(u-6*j)/(6*W)) * w := by
    intro z
    linarith [mul_le_mul_of_nonneg_left gap z]
  exact d u0

theorem uniform (f : High D C b r) (h : Leg D C L k) :
    controls f.upper f.D₀ f.w (6*(k+3*r)) := by
  have pos := f.r0
  have k0 := h.k0
  have st : controls f.upper f.D₀ f.w (2+r) := by
    refine crude (by positivity) (fun y => ?_) f.floor
    have eq : f.D₀ y = D y - (D-f.D₀) y := by simp
    calc
      _ = _ := congrArg norm eq
      _ ≤ ‖D y‖+‖(D-f.D₀) y‖ := norm_sub_le _ _
      _ ≤ _ := by linarith [h.boundedD y,f.smallD y]
  refine bootstrap (fun x hx => (sq_nonneg _).trans (f.floor x hx)) st ?_
  intro u hu t
  have v := f.pos
  refine ⟨u - (u-6*(k+3*r))/(6*f.W),
    sub_lt_self _ (div_pos (sub_pos.mpr hu) (by positivity)), ?_⟩
  intro x hx y hy
  have p := f.split.transfer t x hx y hy
  have q := f.residual h x (f.subset hx) y (f.subset hy)
  rw [ContinuousLinearMap.sub_apply,inner_sub_right] at q
  have step := improve f.pos hu (by linarith) (f.gap x hx) (f.ceiling x hx)
  have step' := improve f.pos hu (by linarith) (f.gap y hy) (f.ceiling y hy)
  linarith [norm_sub_norm_le ⟪x,f.D₀ y⟫_ℂ ⟪x,f.C₀ y⟫_ℂ]

end High

end ModularTime.Comparison.Evolution
end
