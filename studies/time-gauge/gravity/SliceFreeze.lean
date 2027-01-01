import SliceFormPair
import SlicePhase

/-! # A lower energy bound and sublinear self-commutators force exact stationarity -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace GroupLaw
open MeasureTheory Pair
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {U : ℝ → Op E} {W R Y : Op E} {c δ r t a b : ℝ} {x y : E}


theorem Balanced.preserves (hu : GroupLaw U) (hl : Lower U c)
    (hb : Balanced U c W R) (hw : Pulse W R) (x : ↥(domain U)) :
    ∃ y : ↥(domain U), y.val = W x.val ∧ energy U y = W (energy U x) :=
  hu.maximal hu.domain_dense _ _ (hb.pair hu hl hw x)

theorem Balanced.orbit_pair (hu : GroupLaw U) (hl : Lower U c)
    (hb : Balanced U c W R) (hw : Pulse W R) (x y : ↥(domain U)) (t : ℝ) :
    ⟪U t y.val,W (U t x.val)⟫_ℂ = ⟪y.val,W x.val⟫_ℂ := by
  have hd (s : ℝ) : HasDerivAt (fun r => ⟪U r y.val,W (U r x.val)⟫_ℂ) 0 s := by
    have hz : HasDerivAt (fun r => W (U r x.val)) (W ((-Complex.I) • U s (energy U x))) s :=
      (W.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s (hu.orbit_deriv x s)
    apply ((hu.orbit_deriv y s).inner ℂ hz).congr_deriv
    obtain ⟨x',hx,he⟩ := hu.invariant x s
    obtain ⟨y',hy,hf⟩ := hu.invariant y s
    have h := hb.pair hu hl hw x' y'
    rw [hx,he,hy,hf] at h
    rw [map_smul,inner_smul_left,inner_smul_right,map_neg,Complex.conj_I,h]
    ring
  simpa only [hu.zero,ContinuousLinearMap.one_apply] using
    is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0

theorem Balanced.commutes (hu : GroupLaw U) (hl : Lower U c)
    (hb : Balanced U c W R) (hw : Pulse W R) (t : ℝ) : Commute W (U t) := by
  apply ContinuousLinearMap.ext
  intro x
  refine closure_minimal (s:=(domain U : Set E)) (t:={z | (W * U t) z = (U t * W) z}) ?_
    (isClosed_eq (W * U t).continuous (U t * W).continuous) (hu.domain_dense x)
  intro w hw'
  apply ext_inner_left ℂ
  intro y
  obtain ⟨v,hv⟩ : ∃ v, y = U t v :=
    ⟨U (-t) y,by rw [← ContinuousLinearMap.mul_apply,← hu.add,add_neg_cancel,hu.zero,
      ContinuousLinearMap.one_apply]⟩
  rw [hv,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,hu.inner]
  exact closure_minimal (s:=(domain U : Set E))
    (t:={z | ⟪U t z,W (U t w)⟫_ℂ = ⟪z,W w⟫_ℂ})
    (fun z hz => hb.orbit_pair hu hl hw ⟨w,hw'⟩ ⟨z,hz⟩ t)
    (isClosed_eq ((U t).continuous.inner continuous_const)
      (continuous_id.inner continuous_const)) (hu.domain_dense v)

/-- No differentiability of Y or invariance of a domain under Y is assumed. -/
theorem quiet_commutes (hu : GroupLaw U) (hl : Lower U c) (hy : IsSelfAdjoint Y)
    (hq : Quiet U Y Y) (t : ℝ) : Commute Y (U t) := by
  apply commute_of_kicks
  intro a
  have hw := pulse_kick hy a
  exact (hu.balanced hl hw (hu.quiet_kick hy hq a)).commutes hu hl hw t
#print axioms Balanced.preserves
#print axioms Balanced.orbit_pair
#print axioms Balanced.commutes
#print axioms quiet_commutes

end GroupLaw

end ADM.Slice
