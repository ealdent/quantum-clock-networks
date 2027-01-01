import GowdyVolumeMovingBase

/-! # Positivity, symmetry and spatial covariance of both contributions -/
noncomputable section
namespace ADM.Gowdy.VolumeMoving
open VolumeGraph (fixed spacing spacing_pos square square_sa square_inner square_smul diff)
open VolumeProp
open scoped InnerProductSpace
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3200
set_option maxRecDepth 3200

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {N : ℕ} [NeZero N] (A : VolumeGraph.Lattice N E)

private theorem pair_sa (F G : ZMod N → E →L[ℂ] E) :
    IsSelfAdjoint ((2*Real.pi*spacing N) • ∑ i, (square (F i) + square (G i))) := by
  apply IsSelfAdjoint.smul (show IsSelfAdjoint (2*Real.pi*spacing N) from rfl)
  rw [IsSelfAdjoint,star_sum]
  exact Finset.sum_congr rfl fun i _ => ((square_sa (F i)).add (square_sa (G i))).star_eq

private theorem pair_pos (F G : ZMod N → E →L[ℂ] E) (x : E) :
    0 ≤ (⟪x,((2*Real.pi*spacing N) • ∑ i, (square (F i) + square (G i))) x⟫_ℂ).re := by
  rw [ContinuousLinearMap.smul_apply,← Complex.coe_smul,inner_smul_right,Complex.re_ofReal_mul,
    ContinuousLinearMap.sum_apply,inner_sum,Complex.re_sum]
  refine mul_nonneg (mul_nonneg (by positivity) (spacing_pos N).le)
    (Finset.sum_nonneg fun i _ => ?_)
  rw [ContinuousLinearMap.add_apply,inner_add_right,Complex.add_re,square_inner,square_inner]
  positivity

theorem T_sa : IsSelfAdjoint (T A) :=
  pair_sa A.p (fun i => A.down i * A.M i)

theorem V_sa : IsSelfAdjoint (V A) :=
  pair_sa (diff A.q) (fun i => A.up i * diff A.ψ i)

theorem T_pos (x : E) : 0 ≤ (⟪x,T A x⟫_ℂ).re :=
  pair_pos A.p (fun i => A.down i * A.M i) x

theorem V_pos (x : E) : 0 ≤ (⟪x,V A x⟫_ℂ).re :=
  pair_pos (diff A.q) (fun i => A.up i * diff A.ψ i) x

private theorem aggregate_turn (F : ZMod N → E →L[ℂ] E)
    (hf : ∀ i x, A.turn (F i x) = F (i+1) (A.turn x)) (x : E) :
    A.turn (((2*Real.pi*spacing N) • ∑ i, F i) x) =
      ((2*Real.pi*spacing N) • ∑ i, F i) (A.turn x) := by
  rw [ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,← Complex.coe_smul,
    map_smul,Complex.coe_smul]
  congr 1
  simp only [ContinuousLinearMap.sum_apply,map_sum,hf]
  exact Equiv.sum_comp (Equiv.addRight (1:ZMod N)) (fun i => F i (A.turn x))

theorem T_turn (x : E) : A.turn (T A x) = T A (A.turn x) := by
  refine aggregate_turn A (kinetic A) ?_ x
  intro i y
  simp only [kinetic,ContinuousLinearMap.add_apply,map_add,VolumeGraph.square_turn A (A.p_turn i)]
  congr 1
  apply VolumeGraph.square_turn
  intro z
  rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,A.down_turn,A.M_turn]

theorem V_turn (x : E) : A.turn (V A x) = V A (A.turn x) := by
  refine aggregate_turn A (potential A) ?_ x
  intro i y
  simp only [potential,ContinuousLinearMap.add_apply,map_add,
    VolumeGraph.square_turn A (VolumeGraph.diff_turn A A.q A.q_turn i)]
  congr 1
  apply VolumeGraph.square_turn
  intro z
  rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,A.up_turn,
    VolumeGraph.diff_turn A A.ψ A.ψ_turn]

theorem T_fixed (x : E) (hx : x ∈ fixed A) : T A x ∈ fixed A := by
  rw [VolumeGraph.mem_fixed,T_turn,(VolumeGraph.mem_fixed A x).mp hx]

theorem V_fixed (x : E) (hx : x ∈ fixed A) : V A x ∈ fixed A := by
  rw [VolumeGraph.mem_fixed,V_turn,(VolumeGraph.mem_fixed A x).mp hx]


#print axioms T_sa
#print axioms V_sa
#print axioms T_pos
#print axioms V_pos
#print axioms T_turn
#print axioms V_turn
#print axioms T_fixed
#print axioms V_fixed
end ADM.Gowdy.VolumeMoving
