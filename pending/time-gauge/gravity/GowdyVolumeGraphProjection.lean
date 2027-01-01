import GowdyVolumeGraph

/-! # Exact projection by averaging all N cyclic translates -/
noncomputable section
namespace ADM.Gowdy.VolumeGraph
open History Filter Set MeasureTheory
open ADM.Quantum.TorusUnitary
open VolumeProp
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1000000
set_option maxRecDepth 2800

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

variable {N : ℕ} [NeZero N] (A : Lattice N E)

def average (x : E) : E := (N:ℂ)⁻¹ • ∑ i ∈ Finset.range N, (A.turn^[i]) x

theorem average_fixed (x : E) : average A x ∈ fixed A := by
  have e := Finset.sum_range_sub (fun i => (A.turn^[i]) x) N
  rw [Finset.sum_sub_distrib,A.period,Function.iterate_zero_apply,sub_self,sub_eq_zero] at e
  simp_rw [Function.iterate_succ_apply'] at e
  rw [mem_fixed,average,map_smul,map_sum,e]

theorem average_inner {y : E} (hy : y ∈ fixed A) (x : E) :
    ⟪average A x,y⟫_ℂ = ⟪x,y⟫_ℂ := by
  have he (i : ℕ) : ⟪(A.turn^[i]) x,y⟫_ℂ = ⟪x,y⟫_ℂ := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have ht := A.turn.inner_map_map ((A.turn^[i]) x) y
      rw [(mem_fixed A _).mp hy] at ht
      rw [Function.iterate_succ_apply',ht,ih]
  have hn : (N:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [average,inner_smul_left,sum_inner]
  simp only [he,Finset.sum_const,Finset.card_range,nsmul_eq_mul,map_inv₀,map_natCast]
  rw [inv_mul_cancel_left₀ hn]

theorem projection_eq (x : E) : (fixed A).starProjection x = average A x := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (average_fixed A x) ?_
  intro y hy
  rw [inner_sub_left,average_inner A hy,sub_self]

theorem average_eq_self (x : E) : average A x = x ↔ x ∈ fixed A := by
  rw [← projection_eq,Submodule.starProjection_eq_self_iff]

theorem average_map {B : E →L[ℂ] E} (h : ∀ x, A.turn (B x) = B (A.turn x)) (x : E) :
    average A (B x) = B (average A x) := by
  have he : Function.Commute A.turn B := h
  rw [average,average,map_smul,map_sum]
  exact congrArg _ (Finset.sum_congr rfl fun i _ => he.iterate_left i x)

theorem average_P (x : E) : average A (P A x) = P A (average A x) := average_map A (P_turn A) x

theorem average_C (b : ℝ) (x : E) : average A (C A b x) = C A b (average A x) :=
  average_map A (C_turn A b) x

theorem average_U (k a b : ℝ) (x : E) :
    average A (U (model A) k a b x) = U (model A) k a b (average A x) :=
  average_map A (B := (U (model A) k a b).toLinearIsometry.toContinuousLinearMap)
    (U_turn A k a b) x

#print axioms average
#print axioms average_fixed
#print axioms average_inner
#print axioms projection_eq
#print axioms average_eq_self
#print axioms average_map
#print axioms average_P
#print axioms average_C
#print axioms average_U

end ADM.Gowdy.VolumeGraph
