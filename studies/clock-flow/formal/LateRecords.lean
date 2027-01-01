import ClockFlow.FarPort

/-! A distance-by-distance asymptotic limit for a fixed clock.
Even a sparse sequence of near-optimal tests controls every moment. -/
noncomputable section
namespace ClockFlow.Prediction
open Real Module Filter Topology Submodule
variable {E Y ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] {q : ℝ} {H : Mirror E ι q}

namespace Mirror
variable (H : Mirror E ι q)

theorem defect (i : ι) : ‖H.v i 0-H.rest i‖^2 = ‖H.v i 0‖^2-‖H.rest i‖^2 := by
  have k : inner ℝ (H.rest i) (H.v i 0) = ‖H.rest i‖^2 := by
    rw [← real_inner_self_eq_norm_sq,← project _ (H.keep i) (H.v i 0)]
    rfl
  rw [norm_sub_sq_real,real_inner_comm,k]
  ring

theorem moment_error (i j : ι) (n : ℕ) :
    |inner ℝ (H.v i 0) (H.v j n)-q^n * inner ℝ (H.v i 0) (H.v j 0)| ≤
      ‖H.v i 0-H.rest i‖ * ‖H.dif j n‖ := by
  have w := abs_real_inner_le_norm (H.v i 0-H.rest i) (H.dif j n)
  rw [inner_sub_left] at w
  have h := (H.constraints.mem_orthogonal' _).mp (H.keep i)
    (H.dif j n) (subset_span ⟨j,n,rfl⟩)
  rwa [h,sub_zero,dif,inner_sub_right,real_inner_smul_right] at w

theorem perfect (i : ι) : H.v i 0 = H.rest i ↔
    ∀ j n, inner ℝ (H.v i 0) (H.v j n) = q^n * inner ℝ (H.v i 0) (H.v j 0) := by
  constructor
  · intro h j n
    have e := H.orth i j n
    rwa [← h] at e
  intro h
  apply Eq.symm
  apply starProjection_eq_self_iff.mpr
  apply perpendicular
  rintro _ ⟨j,n,rfl⟩
  rw [dif,inner_sub_right,real_inner_smul_right,h j n,sub_self]

end Mirror
namespace Port
variable (P : Port H Y)

def rescaled (i : ι) (n : ℕ) := ‖P.B n (P.g i)‖^2 / (q^n)^2

theorem finite (n : ℕ) (i : ι) : P.rescaled i n ≤ ‖H.best n i‖^2 := by
  have a := (P.bounded n).bound (P.L n (H.best n i))
  have w := a.trans (pow_le_pow_left₀ (norm_nonneg _) (P.contract n _) 2)
  have t := congrArg (fun y : Y => ‖y‖^2) (P.residual n i)
  simp only [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,norm_neg] at t
  rw [rescaled,div_le_iff₀' (pow_pos (pow_pos H.pos _) _),← t]
  exact mul_le_mul_of_nonneg_left w (sq_nonneg _)

theorem eventual (i : ι) {c : ℝ} (h : 2*‖H.rest i‖^2 < c) :
    ∀ᶠ n in atTop, P.rescaled i n < c := by
  filter_upwards [(H.norm_limit i).eventually (gt_mem_nhds h)] with n p
  exact (P.finite _ _).trans_lt p

theorem ceiling (i : ι) {c : ℝ} (h : 2*‖H.v i 0‖^2 < c) :
    ∀ᶠ n in atTop, P.rescaled i n < c :=
  P.eventual i (by linarith [H.defect i,sq_nonneg ‖H.v i 0-H.rest i‖])

def frequent (i : ι) (c : ℝ) := ∀ r < c, ∃ᶠ n in atTop, r < P.rescaled i n

theorem stability (i : ι) {c : ℝ} (h : P.frequent i c) :
    2*‖H.v i 0-H.rest i‖^2 ≤ 2*‖H.v i 0‖^2-c := by
  have e : c ≤ 2*‖H.rest i‖^2 := by
    by_contra! l
    obtain ⟨r,a,b⟩ := exists_between l
    obtain ⟨_,p,q⟩ := ((h r b).and_eventually (P.eventual i a)).exists
    exact (lt_asymm p q)
  linarith [H.defect i]

theorem equality (i : ι) (h : P.frequent i (2*‖H.v i 0‖^2)) :
    H.v i 0 = H.rest i ∧
    ∀ j n, inner ℝ (H.v i 0) (H.v j n) = q^n * inner ℝ (H.v i 0) (H.v j 0) := by
  have e : H.v i 0 = H.rest i := by
    have a := P.stability i h
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith)))
  exact ⟨e,(H.perfect i).mp e⟩

end Port
end ClockFlow.Prediction
