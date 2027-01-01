import SliceLocalFormPoint

/-! # The cost is in the part of the output beyond the stipulated physical reading -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace LocalForm
open scoped InnerProduct Real
open ContinuousLinearMap Pair LocalAction.Torus
variable {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {J : E →ₗᵢ[ℂ] F} {T : X → (F →ₗᵢ[ℂ] F)}
open Reduction TopologicalSpace
variable {S : Set ℝ} {r : ℝ} {U : Set E}
variable {u v : E} {w : X → F} {b : F} {L d c ε η K : ℝ}
variable {G : ℝ → Op E} {W : ℝ → ℝ → X → E → F}

/-- Norm beyond the prescribed reduced action on one physical input. For
exact calibration this is precisely the amplitude outside the fixed space. -/
def excess (J : E →ₗᵢ[ℂ] F) (G : ℝ → Op E) (W : ℝ → ℝ → X → E → F)
    (K : ℝ) (v : E) (r : ℝ) : Prop :=
  ∀ᶠ d : ℝ in 𝓝[>] 0, d * ‖W r d 0 v - J (G r v)‖ ≤ K * ‖v‖

omit [CompleteSpace E] [CompleteSpace F] in
theorem excess.budget (he : excess J G W K v r) (hK : 0 < K) (hv : v ≠ 0) :
    Budget W (2*K*‖v‖) v r := by
  have ht : Tendsto (fun d : ℝ => d*‖J (G r v)‖) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      ((show Continuous (fun d : ℝ => d*‖J (G r v)‖) by fun_prop).tendsto 0) (s:=Ioi 0))
  filter_upwards [he,ht.eventually (ge_mem_nhds (mul_pos hK (norm_pos_iff.mpr hv))),
    self_mem_nhdsWithin] with d hd hd' hp
  have h₁ := mul_le_mul_of_nonneg_left (norm_le_norm_sub_add (W r d 0 v) (J (G r v)))
    (show 0 < d from hp).le
  linarith only [h₁,hd,hd']

theorem variance_cost {b : F} {u : E} (hf : (J.toContinuousLinearMap†) b = u) :
    ‖b - J u‖^2 = ‖b‖^2 - ‖u‖^2 := by
  have hi : ⟪b,J u⟫_ℂ = ⟪u,u⟫_ℂ := by
    change ⟪b,J.toContinuousLinearMap u⟫_ℂ = _
    rw [← adjoint_inner_left,hf]
  rw [norm_sub_sq (𝕜:=ℂ),hi,J.norm_map,inner_self_eq_norm_sq_to_K]
  simp [sq]
  ring
#print axioms excess.budget
#print axioms variance_cost

end LocalForm

end ADM.Slice
