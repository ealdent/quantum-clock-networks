import ClockFlow.OneSide

/-! Canonical direction and defect amplitude. The distinguished
residual is determined by U and a alone, independently of b. -/
noncomputable section
namespace ClockFlow.Arrow
open Submodule
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U : E ≃ₗᵢ[ℝ] E} {a b x y : E} {i j k : ℤ}

variable [CompleteSpace E]

def fresh (U : E ≃ₗᵢ[ℝ] E) (a : E) := (missed U a).starProjection a

theorem fresh_silent : silent U a (fresh U a) :=
  missed_iff.mp ((missed U a).orthogonalProjection a).property

theorem fitted : a-fresh U a ∈ tail U a :=
  sub_starProjection_mem_orthogonal (K := missed U a) a

theorem silent.agree (h : silent U a b) :
    inner ℝ b (fresh U a) = inner ℝ b a := by
  have e := tail_iff.mp fitted b h
  rw [inner_sub_right,sub_eq_zero] at e
  exact e.symm

theorem fresh_energy : inner ℝ (fresh U a) a = ‖fresh U a‖ ^ 2 := by
  rw [← (fresh_silent (U := U) (a := a)).agree,real_inner_self_eq_norm_sq]

theorem fresh_cost : ‖a-fresh U a‖ ^ 2 = ‖a‖ ^ 2 - ‖fresh U a‖ ^ 2 := by
  rw [norm_sub_sq_real,real_inner_comm,fresh_energy]
  ring

theorem fresh_le : ‖fresh U a‖ ≤ ‖a‖ := by
  have h := fresh_cost (U := U) (a := a)
  nlinarith [sq_nonneg ‖a-fresh U a‖,norm_nonneg a]

theorem fresh_wanders : silent U (fresh U a) (fresh U a) := by
  intro j s
  have d := tail_iff.mp (tail_shift (fitted (U := U) (a := a)) s.le) _ fresh_silent
  change inner ℝ (fresh U a) ((U^j) (a - fresh U a)) = 0 at d
  rw [map_sub,inner_sub_right,sub_eq_zero] at d
  exact d.symm.trans (fresh_silent _ s)

theorem silent.bound (h : silent U a b) :
    |inner ℝ b a| ≤ ‖b‖ * ‖fresh U a‖ :=
  h.agree ▸ abs_real_inner_le_norm b (fresh U a)

theorem silent.nonzero (h : silent U a b) (p : inner ℝ b a ≠ 0) : fresh U a ≠ 0 := by
  intro d
  apply p
  rw [← h.agree,d,inner_zero_right]

theorem unique_residual (h : silent U a x) (f : a-x ∈ tail U a) : x = fresh U a := by
  have d : x-fresh U a ∈ tail U a := by
    simpa only [sub_sub_sub_cancel_left] using (tail U a).sub_mem fitted f
  have i := tail_iff.mp d x h
  have j := tail_iff.mp d _ fresh_silent
  apply sub_eq_zero.mp
  exact (inner_self_eq_zero (𝕜 := ℝ)).mp (by rw [inner_sub_left,i,j,sub_zero])

end ClockFlow.Arrow
