import ClockFlow.BypassNormalized

/-! The relative sign separates the two comparison classes by the
full probability range. Nothing about this device supplies a time variable. -/
noncomputable section
namespace ClockFlow.Repeat
open Matrix Finset Conserving Tag Answer
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I D : Type*} [Fintype I] [DecidableEq I] {H : D → Operator I}
  {U V X Y R Z A B P Q : Operator I}

theorem minus_allowed (H : D → Operator I) : allowed H (-1) := by
  refine ⟨unitary.mem_iff.mpr ⟨by simp,by simp⟩,fun i => ?_⟩
  exact (Commute.one_left _).neg_left

theorem minus_hidden (r : 0 ≤ R) (w : R ∈ symmetries H) :
    normalizedSame H R (-1) 1 := by
  rw [normalized_criterion (minus_allowed H) (idle H) r w,
    linear_criterion (minus_allowed H) (idle H) r w,conjTranspose_one,Matrix.one_mul]
  exact full_implies (fun _ _ => (Commute.one_left _).neg_left) _

theorem minus_visible (R : Operator I) : click 1 (-1) R=(trace R).re := by
  have v : arms (1:Operator I) false (-1)= -1 := by
    rw [dark,sub_eq_add_neg,← two_smul ℂ,smul_smul]
    norm_num
  rw [click,v,channel]
  simp

theorem minus_certain (r : GroundRelation.density R) (w : R ∈ symmetries H) :
    normalizedSame H R (-1) 1 ∧ ¬normalizedAny H R (-1) 1 ∧
      click 1 1 R=0 ∧ click 1 (-1) R=1 := by
  have q : click 1 (-1) R=1 := by rw [minus_visible,r.2,Complex.one_re]
  exact ⟨minus_hidden r.1.nonneg w,(separated (minus_allowed H) (idle H) r.1.nonneg w).mpr
    (Or.inr (by rw [q]; exact zero_lt_one)),(dark_when_equal r.1.nonneg).mpr rfl,q⟩

end ClockFlow.Repeat
