import ClockFlow.PortAnchor

/-! The averaged probes may miss an alternating component. The only
part of the response vector in the strict tail is an eigenvector at -1.
This also covers a nontrivial null space of the skew form. -/
noncomputable section
namespace ClockFlow.Arrow
open Submodule
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U : E ≃ₗᵢ[ℝ] E} {a b x y : E} {i j k : ℤ}

def doublet (U : E ≃ₗᵢ[ℝ] E) (a : E) := a+tick U 1 a

theorem doublet_at (U : E ≃ₗᵢ[ℝ] E) (a : E) (j : ℤ) :
    tick U j (doublet U a) = tick U j a + tick U (j+1) a :=
  by rw [doublet,join,tick,map_add]; rfl

theorem doublet_pair (U : E ≃ₗᵢ[ℝ] E) (x y : E) :
    inner ℝ x (doublet U y) = inner ℝ (x + tick U (-1) x) y := by
  rw [doublet,inner_add_right,adjoint,inner_add_left]

theorem silent.doublet_ortho (s : silent U (doublet U a) b) (h : y ∈ tail U a) :
    inner ℝ b (doublet U y) = 0 := by
  rw [doublet_pair]
  apply tail_iff.mp h
  intro k p
  rw [← doublet_pair]
  have t := s k p
  rwa [doublet_at,add_comm k,join] at t

variable [CompleteSpace E]

def clear (U : E ≃ₗᵢ[ℝ] E) (a b : E) := (missed U a).starProjection b

theorem clear_le : ‖clear U a b‖ ≤ ‖b‖ := norm_starProjection_apply_le _ _

theorem quiet_clear : silent U a (clear U a b) :=
  missed_iff.mp (starProjection_apply_mem _ _)

theorem discarded : b-clear U a b ∈ tail U a :=
  sub_starProjection_mem_orthogonal (K := missed U a) b

theorem silent.alternating (s : silent U (doublet U a) b) :
    tick U 1 (b-clear U a b) = -(b-clear U a b) := by
  let v := b-clear U a b
  have d : v ∈ tail U a := discarded
  have e := s.doublet_ortho d
  have f := tail_iff.mp ((tail U a).add_mem d (tail_shift d (i := 1) (by decide))) _ (quiet_clear (b := b))
  have g : inner ℝ v (v+tick U 1 v) = 0 := by
    rw [show v=b-clear U a b from rfl,inner_sub_left]
    exact sub_eq_zero.mpr (e.trans f.symm)
  rw [inner_add_right,real_inner_self_eq_norm_sq] at g
  suffices v + tick U 1 v = 0 from eq_neg_of_add_eq_zero_right this
  apply norm_eq_zero.mp
  have k := norm_add_sq_real v (tick U 1 v)
  rw [fixed_norm] at k
  nlinarith

theorem silent.reduce (s : silent U (doublet U a) b) :
    inner ℝ b (doublet U a) = inner ℝ b (fresh U a) := by
  let v := b-clear U a b
  have h : inner ℝ v (doublet U a) = 0 := by
    rw [doublet,inner_add_right,← translate U 1 v a,s.alternating,inner_neg_left,
      neg_add_cancel]
  have w : inner ℝ v (fresh U a) = 0 := by
    rw [real_inner_comm]
    exact tail_iff.mp discarded _ fresh_silent
  rw [show b = clear U a b+v by unfold v; abel,inner_add_left,inner_add_left,h,w,
    (quiet_clear (U := U) (a := a) (b := b)).agree,doublet,inner_add_right,
    quiet_clear 1 (by decide),add_zero]

end ClockFlow.Arrow
