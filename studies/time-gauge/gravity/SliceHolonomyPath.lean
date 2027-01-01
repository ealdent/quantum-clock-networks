import SliceHolonomyAnchor

/-! # Measuring disagreement between a direct path and a path through a joint surface -/
noncomputable section
namespace ADM.Slice.Holonomy
open Pair Filter Set
open ContinuousMeter (Readout N SmoothFamily)
open Endpoint.TwoSite (FitsAt Pulses periodic)
open LocalAction (ClassData Stays LawAt)
open scoped Topology ContDiff InnerProductSpace
set_option synthInstance.maxHeartbeats 340000
set_option synthInstance.maxSize 4200
set_option maxHeartbeats 1700000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {A G C : Surface} {U : Set Surface}
  {𝒟 : Submodule ℂ (Surface → E)} {K L R : Module.End ℂ ↥𝒟}
  {x y : X} {P Q : X → ℝ} {l : Cov} {μ ν : V →L[ℝ] ℝ} {v : E}
variable {T : Transport E}


namespace Transport
variable (T : Transport E)

/-- Go from G to O through B and A, in that order. -/
def path (O A B G : Surface) : E ≃ₗᵢ[ℂ] E :=
  ((T.move B G).trans (T.move A B)).trans (T.move O A)

/-- Return on the direct comparison O → G. This loop is based at G. -/
def around (O A B G : Surface) : Op E :=
  ((T.path O A B G).trans (T.move G O)).toLinearIsometry.toContinuousLinearMap

theorem around_apply (O A B G : Surface) (v : E) :
    T.around O A B G v = T.move G O (T.move O A (T.move A B (T.move B G v))) := rfl

theorem around_self (A B G : Surface) : T.around A A B G = T.loop A G B := by
  ext v
  rw [around_apply,T.refl,loop_apply]

/-- Transport of the second measurement along G → B → A → O. -/
def detour (O A B G : Surface) (Y : Op E) : Op E :=
  T.across O A (T.across A B (T.across B G Y))

private theorem norm_by_isometry (J : E ≃ₗᵢ[ℂ] E) (D K : Op E)
    (he : ∀ v, ‖D (J v)‖ = ‖K v‖) : ‖D‖ = ‖K‖ := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro w
    obtain ⟨v,rfl⟩ := J.surjective w
    rw [he,J.norm_map]
    exact K.le_opNorm v
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro v
    simpa only [he,J.norm_map] using D.le_opNorm (J v)

theorem norm_across (O A : Surface) (Y : Op E) :
    ‖T.across O A Y‖ = ‖Y‖ := by
  apply norm_by_isometry (T.move O A)
  intro v
  rw [across_apply,T.undo,(T.move O A).norm_map]

/-- No event matching or continuity assumption is needed for the norm identity. -/
theorem disagreement (O A B G : Surface) (Y : Op E) :
    ‖T.across O G Y - T.detour O A B G Y‖ =
      ‖Y * T.around O A B G - T.around O A B G * Y‖ := by
  apply norm_by_isometry (T.path O A B G)
  intro v
  have hp : T.path O A B G v = T.move O A (T.move A B (T.move B G v)) := rfl
  rw [← (T.move G O).norm_map ((T.across O G Y - T.detour O A B G Y) _)]
  simp only [hp,ContinuousLinearMap.sub_apply,map_sub,detour,across_apply,T.undo,
    ContinuousLinearMap.mul_apply,around_apply]

theorem commutator_le_gap {X Y Z : Op E} (hx : Commute X Z) :
    ‖X * Y - Y * X‖ ≤ 2 * ‖X‖ * ‖Y - Z‖ := by
  have he : X * Y - Y * X = X * (Y - Z) - (Y - Z) * X := by
    rw [mul_sub,sub_mul,hx.eq]
    abel
  rw [he]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans ?_)
  exact le_of_eq (by ring)

#print axioms around_self
#print axioms norm_across
#print axioms disagreement
#print axioms commutator_le_gap
end Transport
end ADM.Slice.Holonomy
