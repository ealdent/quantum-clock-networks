import SliceConfidenceSmooth

/-! # Pass the return bound from analytic states to the full strong domain -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Confidence
open GroupLaw Pair
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {U : ℝ → Op E} {x : ↥(GroupLaw.domain U)} {C a σ : ℝ}

def Unavoidable (U : ℝ → Op E) (x : ↥(GroupLaw.domain U)) (c a : ℝ) : Prop :=
  ∀ C : ℝ, 0 ≤ C →
    (∀ t : ℝ, a < |t| → |t| < 36*a → ‖⟪x.val,U t x.val⟫_ℂ‖ ≤ C) →
    Real.exp (-14*a*((⟪x.val,energy U x⟫_ℂ).re-c)) ≤ C

theorem extend_limit (hu : GroupLaw U) (hx : ‖x.val‖ = 1) {c : ℝ}
    (he : ∀ w : ↥(GroupLaw.domain U), ‖w.val‖ = 1 → Extends U w.val → Unavoidable U w c a) :
    Unavoidable U x c a := by
  intro D hD hb
  have hm := hu.normalizedSmooth_mean hx
  have hl := ((tendsto_const_nhds (x := -14*a)).mul
    (hm.sub (tendsto_const_nhds (x := c)))).rexp
  have hd := (tendsto_const_nhds (x := D)).add ((tendsto_const_nhds (x := (2:ℝ))).mul
    ((hu.normalizedSmooth_tendsto hx).sub (tendsto_const_nhds (x := x.val))).norm)

  rw [sub_self,norm_zero,mul_zero,add_zero] at hd
  refine le_of_tendsto_of_tendsto hl hd ?_
  filter_upwards [hu.normalizedSmooth_unit hx,self_mem_nhdsWithin] with σ hn hp
  refine he _ hn (extends_smooth hu x hp) _ (by positivity) (fun t ht ht' => ?_)
  exact (close_overlap hu hn hx t).trans (add_le_add_right (hb t ht ht') _)

#print axioms extend_limit

end Confidence

end ADM.Slice
