import SliceLocalFormSensitive

/-! # At most countably many times allow a subcritical form lift on a dense domain -/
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

omit [CompleteSpace E] in
/-- A sensitive vector is nonzero even if the lifts themselves obey no
algebraic relations as the input is varied. -/
theorem sensitive.ne_zero (h : sensitive G (c*‖v‖^2) v r) : v ≠ 0 := by
  rintro rfl
  obtain ⟨t,ht⟩ := h.exists
  simp at ht

/-- Only the reduced dynamics needs a derivative. A different derivative and
a different test input are allowed at each time. -/
def Fast (G : ℝ → Op E) (c r : ℝ) : Prop :=
  ∃ V : Op E, HasDerivAt G V r ∧ IsSelfAdjoint V ∧ c < ‖G r * V - V * G r‖

/-- No simultaneous norm-continuity or common ultraviolet threshold on
the unreduced output vectors is required. -/
theorem countable_budget (hU : Dense U) (hu : IsSeparable U)
    (ha : ∀ t, IsSelfAdjoint (G t)) (q : Fixed J T)
    (hl : ∀ v ∈ U, LocalOn J T G W L (ε*‖v‖^2) (η*‖v‖^2) S v)
    (hL : 0 < L) (hε : 0 ≤ ε) (hc : 0 ≤ c)
    (hk : 2*(4*π*L)^3*K^2 + ε + η ≤ c) :
    {r ∈ S | Fast G c r ∧ ∀ v ∈ U, v ≠ 0 → Budget W (K*‖v‖) v r}.Countable := by
  obtain ⟨A,hAU,hA,hd⟩ := hu.exists_countable_dense_subset
  have hD : Dense A := fun x => closure_minimal hd isClosed_closure (hU x)
  let B := fun v => {r ∈ S | sensitive G (c*‖v‖^2) v r ∧ Budget W (K*‖v‖) v r}
  have hB (v : E) (hv : v ∈ A) : (B v).Countable := by
    apply (hl v (hAU hv)).scarce q hL (by positivity)
    convert mul_le_mul_of_nonneg_right hk (sq_nonneg ‖v‖) using 1
    ring
  refine (show (⋃ v ∈ A, B v).Countable from hA.biUnion hB).mono ?_
  rintro r ⟨hr,⟨V,hd',hv,hf⟩,hb⟩
  obtain ⟨v,hv',hm⟩ := sensitive_exists hD ha hd' hv hc hf
  exact mem_iUnion₂.mpr ⟨v,hv',hr,hm,hb v (hAU hv') hm.ne_zero⟩
#print axioms sensitive.ne_zero
#print axioms countable_budget

end LocalForm

end ADM.Slice
