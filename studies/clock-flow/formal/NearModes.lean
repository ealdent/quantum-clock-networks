import ClockFlow.Nullity

/-! Project a near-zero subspace onto the tag amplitudes. A lower
singular value estimate supplies coverage of the entire control space. -/
noncomputable section
namespace ClockFlow.Tag
open Module LinearMap
variable {V C : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup C] [NormedSpace ℂ C] [FiniteDimensional ℂ V] [FiniteDimensional ℂ C]
    {r : V →ₗ[ℂ] C} {M : C →ₗ[ℂ] C} {a b ε : ℝ}

theorem near_modes (dim : finrank ℂ V = finrank ℂ C) (pa : 0 ≤ a)
    (pe : 0 ≤ ε) (small : b*ε < 1)
    (left : ∀ u, ‖u‖ ≤ a*‖r u‖ + b*ε*‖u‖)
    (right : ∀ u, ‖M (r u)‖ ≤ a*ε*‖u‖) (w : C) :
    ‖M w‖ ≤ a^2*ε/(1-b*ε) * ‖w‖ := by
  have inj : Function.Injective r := by
    apply ker_eq_bot.mp
    apply ker_eq_bot'.mpr
    intro u e
    have t := left u
    rw [e,norm_zero,mul_zero,zero_add] at t
    by_contra n
    exact (mul_lt_of_lt_one_left (norm_pos_iff.mpr n) small).not_ge t
  obtain ⟨u,rfl⟩ := (injective_iff_surjective_of_finrank_eq_finrank dim).mp inj w
  rw [div_mul_eq_mul_div,le_div_iff₀ (by linarith)]
  have m := mul_le_mul_of_nonneg_left (left u) (mul_nonneg pa pe)
  have t := mul_le_mul_of_nonneg_right (right u) (sub_nonneg.mpr small.le)
  linarith

end ClockFlow.Tag
