import SliceConfidenceEventBinary

/-! # An energy floor for pairwise time discrimination -/
noncomputable section
namespace ADM.Slice.Confidence.Event
open Filter Set Pair GroupLaw Resolve
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {U : ℝ → Op E} {v x y : E} {B c δ ε T a C s t : ℝ}

/-- The two candidate times may be supplied to the experimenter. The effect
may depend on the candidate pair. It must be the same for its two inputs.
Only the equally weighted mean of the two errors is controlled. -/
def Pairs (U : ℝ → Op E) (v : E) (T δ ε : ℝ) : Prop :=
  ∀ s t : ℝ, |s| ≤ T/4 → |t| ≤ T/4 → 2*δ < |t-s| →
    ∃ D : Test E, 1 - D.accept (U s v) + D.accept (U t v) ≤ 2*ε

namespace Pairs

theorem overlap (h : Pairs U v T δ ε) (hu : GroupLaw U) (hv : ‖v‖ = 1)
    (ht : 2*δ < |t|) (hT : |t| ≤ T/2) :
    ‖⟪v,U t v⟫_ℂ‖^2 + (max 0 (1-2*ε))^2 ≤ 1 := by
  have hp : |t/2| ≤ T/4 := by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith
  have hm : |-(t/2)| ≤ T/4 := by rwa [abs_neg]
  obtain ⟨D,hD⟩ := h _ _ hm hp (by rw [show t/2 - -(t/2) = t by ring]; exact ht)
  rw [← hu.inner (-(t/2)) v,← ContinuousLinearMap.mul_apply,← hu.add,
    show -(t/2)+t=t/2 by ring]
  exact D.overlap ((hu.avg_orbit_norm _ v).trans hv) ((hu.avg_orbit_norm _ v).trans hv) hD

/-- The full binary discrimination tradeoff. For ε ≤ 1/2 this gives
exp(−56δB) ≤ 4ε(1−ε), including errors averaged across the candidate pair. -/
theorem tradeoff (h : Pairs U v T δ ε) (hu : GroupLaw U) (hl : Lower U c)
    (hv : ‖v‖ = 1) (hb : MeanBound U c v B)
    (hd : 0 < δ) (he : 0 ≤ ε) (hT : 144*δ ≤ T) :
    Real.exp (-56*δ*B) + (max 0 (1-2*ε))^2 ≤ 1 := by
  have hh : (max 0 (1-2*ε))^2 ≤ 1 := by
    have hm : max 0 (1-2*ε) ≤ 1 := max_le zero_le_one (by linarith)
    simpa using pow_le_pow_left₀ (le_max_left _ _) hm 2
  have hret : Real.exp (-14*(2*δ)*B) ≤ Real.sqrt (1-(max 0 (1-2*ε))^2) := by
    apply unavoidable_mean hu hl hv hb (by positivity) (Real.sqrt_nonneg _)
    intro t ha ht
    exact Real.le_sqrt_of_sq_le (le_sub_iff_add_le.mpr (h.overlap hu hv ha (by linarith)))
  have h' := pow_le_pow_left₀ (Real.exp_pos _).le hret 2
  rw [Real.sq_sqrt (sub_nonneg.mpr hh),sq,← Real.exp_add] at h'
  rw [show -56*δ*B = -14*(2*δ)*B + -14*(2*δ)*B by ring]
  exact le_sub_iff_add_le.mp h'

theorem confidence_floor_mean (h : Pairs U v T δ ε) (hu : GroupLaw U) (hl : Lower U c)
    (hv : ‖v‖ = 1) (hb : MeanBound U c v B)
    (hd : 0 < δ) (he : 0 ≤ ε) (hT : 144*δ ≤ T) :
    Real.exp (-56*δ*B) / 4 ≤ ε := by
  have h' := h.tradeoff hu hl hv hb hd he hT
  have h₀ : 1-2*ε ≤ max 0 (1-2*ε) := le_max_right _ _
  nlinarith only [h',h₀,sq_nonneg (max 0 (1-2*ε)-1)]

#print axioms overlap
#print axioms tradeoff
#print axioms confidence_floor_mean
end Pairs
end ADM.Slice.Confidence.Event
