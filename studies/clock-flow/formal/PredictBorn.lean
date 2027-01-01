import ClockFlow.PredictRule

/-! Pass from probabilities of sharp readings to a witness in
the target subspace. Completeness is unnecessary for this bound. -/
noncomputable section
namespace ClockFlow.SharpPrediction
open Real
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {L G : Type*} [Group G] {α : ℝ} {x y : E} {i j : L}

structure Sharp (R : Readings L E) where
  proj : L → E → E
  orth : ∀ i x y, R.zone i y → inner ℝ x y = inner ℝ (proj i x) y
  normal : ∀ i x, 0 < ‖proj i x‖ → R.zone i (‖proj i x‖⁻¹ • proj i x)

variable {R : Readings L E} {D : Devices G E} {f : G → L → L}

def born (P : Sharp R) (i : L) (x : E) := ‖P.proj i x‖^2

theorem witness (P : Sharp R) (b : 0 ≤ α) :
    α^2 < born P i x ↔ ∃ y, R.zone i y ∧ α < inner ℝ x y := by
  unfold born
  constructor
  · intro h
    have q : α < ‖P.proj i x‖ := by nlinarith [norm_nonneg (P.proj i x)]
    have n := b.trans_lt q
    refine ⟨_,P.normal _ _ n,?_⟩
    rw [P.orth _ _ _ (P.normal _ _ n),real_inner_smul_right,
      real_inner_self_eq_norm_sq,pow_two,← mul_assoc,inv_mul_cancel₀ n.ne',one_mul]
    exact q
  rintro ⟨y,v,k⟩
  rw [P.orth _ _ _ v] at k
  have t := k.trans_le (real_inner_le_norm _ _)
  rw [R.unit v,mul_one] at t
  nlinarith

theorem from_probability (P : Sharp R)
    (h : ∀ g ⦃i x⦄, R.zone i x → 3/4 < born P (f g i) (D.apply g x)) :
    accurate D R (√3/2) f := by
  intro g i x u
  apply (witness P (by positivity)).mp
  rw [div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  norm_num
  exact h g u

end ClockFlow.SharpPrediction
