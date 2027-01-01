import SliceConfidenceUniversal
import SliceAverage

/-! # Shifted mean energy of an arbitrary initial vector -/
noncomputable section
namespace ADM.Slice.Confidence
open Filter Set Pair GroupLaw Resolve
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {U : ℝ → Op E} {v : E} {B c δ ε T a C : ℝ}

/-- Uniform bound for the shifted form of the unnormalized short-time averages. -/
def MeanBound (U : ℝ → Op E) (c : ℝ) (v : E) (B : ℝ) : Prop :=
  ∀ τ : ℝ, 0 < τ → avgForm U c v τ ≤ B

theorem meanBound_domain (hu : GroupLaw U) (hl : Lower U c) (x : ↥(GroupLaw.domain U)) :
    MeanBound U c x.val B ↔ form U c x ≤ B := by
  constructor
  · intro hb
    apply le_of_tendsto (hu.avgForm_tendsto c x)
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    exact hb τ hτ
  · exact fun hx τ hτ => (hu.avgForm_le hl x hτ).trans hx

theorem meanBound_unit (hu : GroupLaw U) (hl : Lower U c)
    {x : ↥(GroupLaw.domain U)} (hx : ‖x.val‖ = 1) :
    MeanBound U c x.val B ↔ (⟪x.val, energy U x⟫_ℂ).re - c ≤ B := by
  rw [meanBound_domain hu hl, form, hx, one_pow, mul_one]

/-- The energy sublevel set is the Hilbert-norm closure of its restriction
to the generator domain. This uses no normalization on either sublevel set. -/
theorem meanBound_iff_closure (hu : GroupLaw U) (hl : Lower U c) :
    MeanBound U c v B ↔
      v ∈ closure {w : E | ∃ x : ↥(GroupLaw.domain U), x.val = w ∧ form U c x ≤ B} := by
  constructor
  · intro hb
    apply mem_closure_of_tendsto (orbitAverage_tendsto U hu.joint hu.zero v)
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    exact ⟨hu.avg v τ,rfl,by rw [← hu.avgForm_eq]; exact hb τ hτ⟩
  · intro hv τ hτ
    refine closure_minimal (t := {w : E | avgForm U c w τ ≤ B}) ?_
      (isClosed_le (hu.avgForm_continuous c τ) continuous_const) hv
    rintro _ ⟨x,rfl,hx⟩
    exact (hu.avgForm_le hl x hτ).trans hx

/-- A finite bound yields a true small-time limit, equal to the supremum
over all positive averaging widths. No monotonicity in the width is assumed. -/
theorem MeanBound.limit (hb : MeanBound U c v B) (hu : GroupLaw U) (hl : Lower U c) :
    ∃ m : ℝ, 0 ≤ m ∧ m ≤ B ∧ IsLUB (avgForm U c v '' Ioi 0) m ∧
      Tendsto (avgForm U c v) (𝓝[>] 0) (𝓝 m) := by
  let s := avgForm U c v '' Ioi 0
  have hs : s.Nonempty := ⟨_,1,mem_Ioi.mpr zero_lt_one,rfl⟩
  have hb' : B ∈ upperBounds s := by
    rintro _ ⟨τ,hτ,rfl⟩
    exact hb τ hτ
  have hL := isLUB_csSup hs ⟨B,hb'⟩
  refine ⟨sSup s, (hu.avgForm_nonneg hl v 1).trans (hL.1 ⟨1,mem_Ioi.mpr zero_lt_one,rfl⟩),
    hL.2 hb',hL,tendsto_order.2 ⟨?_,?_⟩⟩
  · intro a ha
    obtain ⟨_,⟨δ,hδ,rfl⟩,had⟩ := exists_lt_of_lt_csSup hs ha
    have hg : Tendsto (fun τ => avgForm U c (orbitAverage U v τ) δ)
        (𝓝[>] 0) (𝓝 (avgForm U c v δ)) :=
      (hu.avgForm_continuous c δ).continuousAt.tendsto.comp
        (orbitAverage_tendsto U hu.joint hu.zero v)
    filter_upwards [hg.eventually (lt_mem_nhds had)] with τ h
    rw [hu.avgForm_eq v c τ]
    exact lt_of_lt_of_le h (hu.avgForm_le hl (hu.avg v τ) hδ)
  · intro b hb''
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    exact lt_of_le_of_lt (hL.1 ⟨τ,hτ,rfl⟩) hb''

/-- Equivalently, only the right limit at zero needs to be bounded.
The reverse implication follows by comparing each fixed width with averages
whose width shrinks to zero. -/
theorem meanBound_iff_limit (hu : GroupLaw U) (hl : Lower U c) :
    MeanBound U c v B ↔ ∃ m : ℝ, m ≤ B ∧
      Tendsto (avgForm U c v) (𝓝[>] 0) (𝓝 m) := by
  constructor
  · intro hb
    obtain ⟨m,_,hm,_,hlim⟩ := hb.limit hu hl
    exact ⟨m,hm,hlim⟩
  · rintro ⟨m,hm,hlim⟩ δ hδ
    have hg : Tendsto (fun τ => avgForm U c (orbitAverage U v τ) δ)
        (𝓝[>] 0) (𝓝 (avgForm U c v δ)) :=
      (hu.avgForm_continuous c δ).continuousAt.tendsto.comp
        (orbitAverage_tendsto U hu.joint hu.zero v)
    refine le_trans (le_of_tendsto_of_tendsto hg hlim ?_) hm
    exact Eventually.of_forall fun τ =>
      (hu.avgForm_le hl (hu.avg v τ) hδ).trans_eq (hu.avgForm_eq v c τ).symm

#print axioms meanBound_iff_limit
#print axioms meanBound_domain
#print axioms meanBound_unit
#print axioms meanBound_iff_closure
#print axioms MeanBound.limit
end ADM.Slice.Confidence
