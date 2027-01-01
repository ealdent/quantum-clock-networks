import SliceContinuousSpeed

/-! # Recover a sharp inverse-metric entry and its operator-norm error -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace ContinuousMeter
open Pair
variable {Ω E : Type} [TopologicalSpace Ω] [CompactSpace Ω] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [CompleteSpace E] (D : Readout Ω E)
  {f g : C(Ω,ℝ)} {a b L ε : ℝ}

theorem Readout.affine_defect (f : C(Ω,ℝ)) (c : ℝ) :
    D.defect (1 - c • f) (1 - c • f) = c^2 • D.defect f f := by
  simp only [Readout.defect,sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,
    one_mul,mul_one,map_sub,map_smul,D.one,smul_sub,sq,← smul_smul]
  abel

variable (r : Tilt Ω)

theorem Readout.metric_variance :
    ‖D.defect (r.f*r.f) (r.f*r.f)‖ = r.t^4 * ‖D.defect r.m r.m‖ := by
  have he : r.f*r.f = 1 - r.t^2 • r.m := by
    ext ξ
    change r.f ξ * r.f ξ = 1 - r.t^2 * r.m ξ
    rw [← sq,r.square]
  rw [he,D.affine_defect,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  rw [show (r.t^2)^2 = r.t^4 by ring]

theorem Readout.metric_error (ha : r.a ≤ 1) :
    r.a * r.t^4 * ‖D.defect r.m r.m‖ ≤ 4 * ‖D.defect r.f r.g‖ := by
  have hf : ‖r.f‖^2 ≤ 1 := pow_le_one₀ (norm_nonneg _) r.norm_le
  have hb : ‖D.defect (r.f*r.f) (r.f*r.f)‖ ≤ 4 * (‖D.defect r.f r.g‖ / r.a) :=
    (D.defect_square _).trans <| mul_le_mul
      (mul_le_of_le_one_right (by norm_num) hf) (D.speed_error r ha) (norm_nonneg _) (by norm_num)
  rw [mul_assoc,← D.metric_variance,mul_comm r.a]
  rw [← mul_div_assoc] at hb
  exact (le_div_iff₀ r.ha).mp hb

theorem Readout.metric_sharp (ha : r.a ≤ 1) (he : D.avg (r.f*r.g) = D.avg r.f * D.avg r.g) :
    ∀ p : C(Ω,ℝ), D.avg (r.m*p) = D.avg r.m * D.avg p ∧ Commute (D.avg r.m) (D.avg p) := by
  have hz : D.defect r.f r.g = 0 := sub_eq_zero.mpr he
  have h := D.metric_error r ha
  have ht : 0 < r.t^4 := by have ht := r.ht; positivity
  rw [hz,norm_zero,mul_zero] at h
  have hh : ‖D.defect r.m r.m‖ ≤ 0 :=
    le_of_mul_le_mul_left (by rw [mul_zero]; exact h) (mul_pos r.ha ht)
  have hm : D.avg (r.m*r.m) = D.avg r.m * D.avg r.m :=
    sub_eq_zero.mp (norm_le_zero_iff.mp hh)
  exact fun p => ⟨D.multiplicative hm p,D.commute hm p⟩
#print axioms Readout.affine_defect
#print axioms Readout.metric_variance
#print axioms Readout.metric_error
#print axioms Readout.metric_sharp

end ContinuousMeter

end ADM.Slice
