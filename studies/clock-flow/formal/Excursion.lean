import ClockFlow.Crossing

/-! A missing amplitude at an intermediate reading cannot exceed the
sine of the coupling budget to the nearer certified reading. -/
noncomputable section
namespace ClockFlow.Transport
open Real Set
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {z v : ℝ → E} {m a b : ℝ}

theorem BallPath.one_end (p : BallPath z v m) (u : 0 ≤ m) (l : 0 ≤ a) (h : b ≤ 1)
    (d : a ≤ b) (left : ‖z a‖ = 1 ∨ ‖z b‖ = 1) :
    arccos (inner ℝ (z a) (z b)) ≤ m*(b-a) := by
  rcases d.eq_or_lt with e|e
  · subst b
    rw [or_self] at left
    simp [real_inner_self_eq_norm_sq,left]
  rcases left with j|j
  · have t := p.angle (constant_circle j) l h e
    rw [real_inner_self_eq_norm_sq,j,one_pow,arccos_one,sub_zero,zero_pow (by decide : 2 ≠ 0),
      add_zero,sqrt_sq u,abs_of_nonneg (arccos_nonneg _)] at t
    exact t
  have t := p.angle (constant_circle j) l h e
  rw [real_inner_self_eq_norm_sq,j,one_pow,arccos_one,zero_sub,abs_neg,real_inner_comm,
    zero_pow (by decide : 2 ≠ 0),add_zero,sqrt_sq u,abs_of_nonneg (arccos_nonneg _)] at t
  exact t

theorem BallPath.inside (p : BallPath z v m) (u : 0 ≤ m)
    (l : ‖z 0‖ = 1) (r : ‖z 1‖ = 1) {x : ℝ} (hx : x ∈ Icc 0 1) :
    1-‖z x‖^2 ≤ sin (min (m*min x (1-x)) (π/2))^2 := by
  let s := m*min x (1-x)
  have w : ∃ y, ‖y‖ = 1 ∧ arccos (inner ℝ y (z x)) ≤ s := by
    rcases le_total x (1-x) with k|k
    · refine ⟨z 0,l,?_⟩
      simpa [s,min_eq_left k] using p.one_end u le_rfl hx.2 hx.1 (.inl l)
    refine ⟨z 1,r,?_⟩
    rw [real_inner_comm]
    simpa [s,min_eq_right k] using p.one_end u hx.1 le_rfl hx.2 (.inr r)
  obtain ⟨y,hy,cy⟩ := w
  have a : |inner ℝ y (z x)| ≤ ‖z x‖ := by simpa [hy] using abs_real_inner_le_norm y (z x)
  have b := abs_le.mp (a.trans (p.small x hx))
  have k : cos (min s (π/2)) ≤ ‖z x‖ := by
    rcases le_total s (π/2) with w|w
    · rw [min_eq_left w]
      have q := cos_le_cos_of_nonneg_of_le_pi (arccos_nonneg _) (by linarith [pi_pos]) cy
      rw [cos_arccos b.1 b.2] at q
      exact q.trans (abs_le.mp a).2
    rw [min_eq_right w,cos_pi_div_two]
    exact norm_nonneg _
  have c : 0 ≤ min s (π/2) :=
    le_min (mul_nonneg u (le_min hx.1 (sub_nonneg.mpr hx.2))) (by positivity)
  have g := cos_nonneg_of_mem_Icc (x := min s (π/2))
    ⟨by linarith [pi_pos],min_le_right _ _⟩
  change 1-‖z x‖^2 ≤ sin (min s (π/2))^2
  linarith [sin_sq_add_cos_sq (min s (π/2)),pow_le_pow_left₀ g k 2]

end ClockFlow.Transport
