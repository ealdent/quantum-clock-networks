import ModularTime.BalanceMap

open Set Filter Topology
open scoped ComplexConjugate InnerProductSpace
noncomputable section
namespace ModularTime.Comparison.Noise
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
namespace Frame
variable [CompleteSpace H] (C : Frame H) {z w : ℂ}

theorem cont_span {x : H} (h : x ∈ Submodule.span ℂ (directions C.g C.k)) :
    ContinuousOn (fun z => C.leg z x) disc := by
  induction h using Submodule.span_induction with
  | mem x h =>
    rcases h with rfl|⟨w,a,rfl⟩
    · exact continuousOn_const.congr (fun _ g => C.kills g)
    exact ((smooth a).smul continuousOn_const).congr (fun _ g => C.diagonal g a)
  | zero => simp only [map_zero];exact continuousOn_const
  | add x y _ _ h g => simp only [map_add];exact h.add g
  | smul c x _ h => simp only [map_smul];exact continuousOn_const.smul h

theorem dist_bound (a : z ∈ disc) (x y : H) :
    dist (C.leg z x) (C.leg z y) ≤ dist x y := by
  simpa only [dist_eq_norm,map_sub] using C.contract a (x-y)

theorem strong (x : H) : ContinuousOn (fun z => C.leg z x) disc := by
  rw [Metric.continuousOn_iff]
  intro w a ε p
  have l : 0 < ε/3 := by linarith
  obtain ⟨y,h,e⟩ := Metric.mem_closure_iff.mp (C.total x) _ l
  obtain ⟨δ,d,t⟩ := Metric.continuousOn_iff.mp (C.cont_span h) w a _ l
  refine ⟨δ,d,?_⟩
  intro z b g
  apply lt_of_le_of_lt (dist_triangle4 _ (C.leg z y) (C.leg w y) _)
  have m := C.dist_bound a y x
  rw [dist_comm y x] at m
  linarith [C.dist_bound b x y,t z b g]

theorem boundary (a : z ∈ rim) (x : H) :
    C.leg z x = -z • (x-⟪C.g,x⟫_ℂ • C.g) := by
  revert x
  apply dense_value C.total (isClosed_eq (by fun_prop) (by fun_prop))
  intro x h
  change x ∈ Submodule.span ℂ (directions C.g C.k) at h
  induction h using Submodule.span_induction with
  | mem x h =>
    rcases h with rfl|⟨w,b,rfl⟩
    · rw [kills _ (rim_sub a),C.ground,one_smul,sub_self,smul_zero]
    rw [diagonal _ (rim_sub a) b,edge a b,C.normal,zero_smul,sub_zero]
  | zero => simp
  | add x y _ _ h g =>
    rw [map_add,inner_add_right,h,g,add_smul,← smul_add,sub_add_sub_comm]
  | smul c x _ h =>
    rw [map_smul,inner_smul_right,h,mul_smul,← smul_sub,smul_comm c]

end Frame

end ModularTime.Comparison.Noise
end
