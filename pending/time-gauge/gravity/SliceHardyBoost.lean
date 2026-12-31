import SliceHardyBoostPacket

/-! Simultaneous approximation for all bounded scalar multiplication tests. -/
noncomputable section
namespace ADM.Slice.Hardy
open MeasureTheory Set Filter Shift
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1000000

variable {A : Pair.Op H} {f : ℝ → ℂ}

/-- Every common phase boost commutes with the entire scalar multiplication
algebra, with a separate almost-everywhere equality allowed per input. -/
theorem boost_commute (ha : ∀ ψ : H, ⇑(A ψ) =ᵐ[volume] fun r => f r * ψ r)
    (a : ℝ) (x : H) : A (Gowdy.Weyl.W 0 a x) = Gowdy.Weyl.W 0 a (A x) := by
  apply Lp.ext
  filter_upwards [ha (Gowdy.Weyl.W 0 a x),Gowdy.Weyl.W_ae 0 a x,ha x,
    Gowdy.Weyl.W_ae 0 a (A x)] with r h₁ h₂ h₃ h₄
  simp only [h₁,h₄,h₂,Gowdy.Weyl.action,sub_zero,h₃,mul_left_comm]

theorem boost_matrix (ha : ∀ ψ : H, ⇑(A ψ) =ᵐ[volume] fun r => f r * ψ r)
    (a : ℝ) (x y : H) :
    ⟪Gowdy.Weyl.W 0 a x, A (Gowdy.Weyl.W 0 a y)⟫_ℂ = ⟪x,A y⟫_ℂ := by
  rw [boost_commute ha,(Gowdy.Weyl.W 0 a).inner_map_map]

private theorem matrix_bound (A : Pair.Op H) {v w x y : H} (hx : ‖x‖ = 1) (hw : ‖w‖ = 1) :
    ‖⟪v,A w⟫_ℂ - ⟪x,A y⟫_ℂ‖ ≤ ‖A‖ * (‖v - x‖ + ‖w - y‖) := by
  rw [show ⟪v,A w⟫_ℂ - ⟪x,A y⟫_ℂ = ⟪v - x,A w⟫_ℂ + ⟪x,A (w-y)⟫_ℂ by
        rw [map_sub,inner_sub_left,inner_sub_right]; abel,mul_add]
  apply norm_add_le_of_le
  · refine (norm_inner_le_norm _ _).trans ?_
    rw [mul_comm ‖A‖]
    exact mul_le_mul_of_nonneg_left (A.unit_le_opNorm w hw.le) (norm_nonneg _)
  · refine (norm_inner_le_norm _ _).trans ?_
    rw [hx,one_mul]
    exact A.le_opNorm _

theorem packet_matrix_bound (ha : ∀ ψ : H, ⇑(A ψ) =ᵐ[volume] fun r => f r * ψ r)
    (n : ℕ) {x y : H} (hx : ‖x‖ = 1) (_hy : ‖y‖ = 1) :
    ‖⟪embed (packet n x), A (embed (packet n y))⟫_ℂ - ⟪x,A y⟫_ℂ‖ ≤ ‖A‖ *
      (‖embed (packet n x) - Gowdy.Weyl.W 0 (n:ℝ) x‖ +
       ‖embed (packet n y) - Gowdy.Weyl.W 0 (n:ℝ) y‖) := by
  rw [← boost_matrix ha (n:ℝ) x y]
  exact matrix_bound A ((Gowdy.Weyl.W 0 (n:ℝ)).norm_map x |>.trans hx)
    ((embed.norm_map _).trans (packet_unit n y))

theorem packet_expectation_bound (ha : ∀ ψ : H, ⇑(A ψ) =ᵐ[volume] fun r => f r * ψ r)
    (n : ℕ) {x : H} (hx : ‖x‖ = 1) :
    ‖⟪embed (packet n x), A (embed (packet n x))⟫_ℂ - ⟪x,A x⟫_ℂ‖ ≤
      2 * ‖A‖ * ‖embed (packet n x) - Gowdy.Weyl.W 0 (n:ℝ) x‖ := by
  refine (packet_matrix_bound ha n hx hx).trans ?_
  rw [← two_mul,mul_left_comm,← mul_assoc]

/-- The same index works for every multiplication contraction at once. -/
theorem packet_matrix_uniform {x y : H} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (A : Pair.Op H) (f : ℝ → ℂ),
      (∀ ψ : H, ⇑(A ψ) =ᵐ[volume] fun r => f r * ψ r) → ‖A‖ ≤ 1 →
      ‖⟪embed (packet n x), A (embed (packet n y))⟫_ℂ - ⟪x,A y⟫_ℂ‖ < ε := by
  have he := (packet_error hx).add (packet_error hy)
  filter_upwards [he.eventually (gt_mem_nhds (show 0 + (0:ℝ) < ε by simpa))] with n hn A f ha hA
  exact (packet_matrix_bound ha n hx hy).trans_lt
    ((mul_le_of_le_one_left (add_nonneg (norm_nonneg _) (norm_nonneg _)) hA).trans_lt hn)

#print axioms boost_commute
#print axioms boost_matrix
#print axioms packet_matrix_bound
#print axioms packet_expectation_bound
#print axioms packet_matrix_uniform

end ADM.Slice.Hardy
