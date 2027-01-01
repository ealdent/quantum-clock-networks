import ClockFlow.GroundTight

/-! The spare probability lives in the orthogonal complement
of both sides. It vanishes if the two images fill the space. -/
noncomputable section
namespace ClockFlow.GroundRelation
open Matrix Finset Meter Flux
open scoped ComplexOrder
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {X Y : Matrix J I ℂ} {S : Obs J}

omit [DecidableEq J] in
theorem pour (s : legal S) {r : ℝ} (p : 0 ≤ r) (z : S = 0 → r = 0) :
    ∃ T : Obs J, T.PosSemidef ∧ trace T = (r:ℂ) ∧ S*T=T := by
  by_cases n : S=0
  · exact ⟨0,PosSemidef.zero,by rw [z n,trace_zero,Complex.ofReal_zero],Matrix.mul_zero _⟩
  have a := Complex.nonneg_iff.mp (positive s).trace_nonneg
  have b : trace S = ((trace S).re:ℂ) := by
    exact Complex.ext (by rfl) (by rw [Complex.ofReal_im,← a.2])
  have d : (trace S).re ≠ 0 := by
    intro u
    apply n
    apply sq_zero
    rw [s.1.eq,s.2,b,u,Complex.ofReal_zero]
  refine ⟨(r/(trace S).re) • S,(positive s).smul (div_nonneg p a.1),?_,?_⟩
  · rw [trace_smul,Complex.real_smul]
    conv_lhs => rhs; rw [b]
    rw [← Complex.ofReal_mul,div_mul_cancel₀ _ d]
  rw [Matrix.mul_smul,s.2]

omit [DecidableEq J] in
theorem on_side (h : Images X Y) :
    Xᴴ * (side X + side Y) = Xᴴ := by
  rw [Matrix.mul_add,side,side,← Matrix.mul_assoc,← Matrix.mul_assoc,h.left,h.away,
    Matrix.one_mul,Matrix.zero_mul,add_zero]

theorem extra (h : Images X Y) {r : ℝ} (p : 0 ≤ r) (z : side X + side Y = 1 → r=0) :
    ∃ T : Obs J, T.PosSemidef ∧ trace T = (r:ℂ) ∧ Xᴴ*T=0 ∧ Yᴴ*T=0 := by
  obtain ⟨T,t,w,k⟩ := pour (complement (both_ok h)) p (fun u => z (sub_eq_zero.mp u).symm)
  have e : Yᴴ * (side X + side Y) = Yᴴ := by
    rw [add_comm,on_side (opposite h)]
  refine ⟨T,t,w,?_,?_⟩
  · rw [← k,← Matrix.mul_assoc,Matrix.mul_sub,Matrix.mul_one,on_side h,sub_self,
      Matrix.zero_mul]
  rw [← k,← Matrix.mul_assoc,Matrix.mul_sub,Matrix.mul_one,e,sub_self,Matrix.zero_mul]

end ClockFlow.GroundRelation
