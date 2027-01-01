import ClockFlow.GroundOutside

/-! Exact joint range of three Born probabilities. -/
noncomputable section
namespace ClockFlow.GroundRelation
open Matrix Finset Meter Flux
open scoped ComplexOrder
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {X Y : Matrix J I ℂ}

omit [DecidableEq I] [DecidableEq J] in
theorem ignore_extra {T : Obs J} (k : Xᴴ*T=0) (W : Obs J) (Z : Matrix J I ℂ) :
    cross (W+T) X Z = cross W X Z := by
  rw [cross,cross,Matrix.mul_add,k,add_zero]

theorem attainable [Nonempty I] (h : Images X Y) (b d g : ℝ) :
    attains X Y b d g ↔ region b d g ∧ (side X + side Y = 1 → b+d = 1) := by
  constructor
  · rintro ⟨W,p,rfl,rfl,rfl⟩
    refine ⟨necessary h p, fun s => ?_⟩
    rw [← avg_add,s,avg_id p]
  rintro ⟨r,v⟩
  obtain ⟨T,q,a,u,w⟩ := extra h (sub_nonneg.mpr r.2.2.1) (fun s => sub_eq_zero.mpr (v s).symm)
  let t := g-(b+d)/2
  have z : t^2 ≤ b*d := by
    unfold t
    nlinarith only [r.2.2.2]
  let W := uniform I (joint X Y b d t)
  have p : density (W+T) := by
    refine ⟨PosSemidef.add ((joint_positive X Y r.1 r.2.1 z).smul
      (by positivity : 0 ≤ (Fintype.card I : ℝ)⁻¹)) q,?_⟩
    unfold W
    rw [trace_add,joint_weight h,a,← Complex.ofReal_add,add_sub_cancel,Complex.ofReal_one]
  have e : avg (W+T) (side X) = b := by
    rw [← cross_side,ignore_extra u,cross_side]
    exact (read_pair h b d t).1
  have f : avg (W+T) (side Y) = d := by
    rw [← cross_side,ignore_extra w,cross_side]
    unfold W
    rw [turn]
    exact (read_pair (opposite h) d b t).1
  refine ⟨_,p,e,f,?_⟩
  have k := ground_mass p.1 X Y
  rw [e,f,ignore_extra u,show cross W X Y = t from (read_pair h b d t).2] at k
  unfold t at k
  linarith

end ClockFlow.GroundRelation
