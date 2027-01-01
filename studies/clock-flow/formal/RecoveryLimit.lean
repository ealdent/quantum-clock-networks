import ClockFlow.Signal

/-! Saturating the late probability along any unbounded sequence
makes the residual entirely visible at those ports, in Hilbert norm. -/
noncomputable section
namespace ClockFlow.Backward
open Module Filter Topology Sustained Distance Real
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] {q : ℝ}

structure Reading (S : Signal Y q) where
  w : Y
  B : ℕ → End ℝ Y
  base : S.T w = pole q • w
  sym : ∀ n, (B n).IsSymmetric
  proj : ∀ n, detector (B n)
  far : ∀ n, B n (op S.T n (w+S.e)) = 0

namespace Reading
variable {S : Signal Y q} (R : Reading S)

def optimal (f : ℕ → ℕ) : Prop :=
    Tendsto (fun j => ‖R.B (f j) R.w‖^2/(q^(f j))^2) atTop (𝓝 (2*‖S.e‖^2))

theorem transported (n : ℕ) :
    R.B n (S.D n) - wave n (pole q) • R.B n R.w = q^n • R.B n S.v := by
  have m := R.far n
  rw [map_add,eigen _ R.base,map_add,map_smul,add_eq_zero_iff_neg_eq] at m
  rw [Signal.D,map_sub,map_smul,← m]
  abel

theorem excess (n : ℕ) :
    |‖R.B n (S.D n)‖ - ‖wave n (pole q) • R.B n R.w‖| ≤ q^n*‖S.v‖ := by
  apply (abs_norm_sub_norm_le _ _).trans
  rw [R.transported,norm_smul,Real.norm_eq_abs,abs_of_pos (pow_pos S.pos n)]
  apply mul_le_mul_of_nonneg_left _ (pow_pos S.pos _).le
  nlinarith [(R.proj n).bound S.v,norm_nonneg S.v]

variable {f : ℕ → ℕ}

theorem visible (u : Tendsto f atTop atTop) (h : R.optimal f) :
    Tendsto (fun j => ‖wave (f j) (pole q) • R.B (f j) R.w‖^2)
      atTop (𝓝 (‖S.e‖^2/2)) := by
  have l : Tendsto (fun j => q^(f j)*wave (f j) (pole q)) atTop (𝓝 (1/2)) := by
    simp_rw [scaled_wave S.pos]
    have v := tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg q)
      (show q^2 < 1 by nlinarith [S.pos,S.small])
    simpa using ((v.comp u).add_const 1).div_const 2
  rw [show ‖S.e‖^2/2 = ((1:ℝ)/2)^2*(2*‖S.e‖^2) by ring]
  apply ((l.pow 2).mul h).congr'
  filter_upwards with j
  rw [norm_smul,Real.norm_eq_abs,mul_pow,mul_pow,sq_abs]
  have p := S.pos
  field_simp

theorem recover (u : Tendsto f atTop atTop) (h : R.optimal f) :
    Tendsto (fun j => ‖S.D (f j)-R.B (f j) (S.D (f j))‖) atTop (𝓝 0) := by
  have l : Tendsto (fun j => ‖R.B (f j) (S.D (f j))‖ -
      ‖wave (f j) (pole q) • R.B (f j) R.w‖) atTop (𝓝 0) := by
    apply squeeze_zero_norm (a := fun j => q^(f j)*‖S.v‖)
    · exact fun j => (Real.norm_eq_abs _).trans_le (R.excess _)
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one S.pos.le S.small).comp u).mul_const ‖S.v‖
  have a := (R.visible u h).sqrt
  simp only [sqrt_sq (norm_nonneg _)] at a
  have g := (l.add a).pow 2
  simp only [sub_add_cancel,zero_add,sq_sqrt (by positivity : 0 ≤ ‖S.e‖^2/2)] at g
  have b := ((S.budget.comp u).sub g).sqrt
  simp only [Function.comp_apply,sub_self,sqrt_zero] at b
  apply b.congr'
  filter_upwards with j
  rw [(R.proj (f j)).split,add_sub_cancel_left,sqrt_sq (norm_nonneg _)]

end Reading
end ClockFlow.Backward
