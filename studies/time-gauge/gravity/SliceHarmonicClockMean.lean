import SliceHarmonicClockBase
import SliceMeanConfidence

/-! # From an analytic return estimate to all vectors of bounded shifted mean -/
noncomputable section
namespace ADM.Slice.Confidence.Harmonic
open Filter Set Pair GroupLaw Resolve
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {U : ℝ → Op E} {v : E} {x : ↥(GroupLaw.domain U)} {B c δ ε T a b k C : ℝ}

/-- A uniform cap on every return in the open lag window has this lower bound. -/
def Survival (U : ℝ → Op E) (v : E) (a b k B : ℝ) : Prop :=
  ∀ C : ℝ, 0 ≤ C →
    (∀ t : ℝ, a < |t| → |t| < b → ‖⟪v,U t v⟫_ℂ‖ ≤ C) →
    Real.exp (-(k*B)) ≤ C

omit [CompleteSpace E] in
theorem Survival.limit (hu : GroupLaw U) (hv : ‖v‖ = 1)
    {ι : Type*} {l : Filter ι} [l.NeBot] {w : ι → E} {m : ι → ℝ}
    (hw : Tendsto w l (𝓝 v)) (hm : Tendsto m l (𝓝 B))
    (h : ∀ᶠ i in l, ‖w i‖ = 1 ∧ Survival U (w i) a b k (m i)) :
    Survival U v a b k B := by
  intro C hC ht
  have hL := (hm.const_mul k).neg.rexp
  have hR := (tendsto_const_nhds (x := C)).add ((tendsto_const_nhds (x := (2:ℝ))).mul
    (hw.sub (tendsto_const_nhds (x := v))).norm)
  rw [sub_self,norm_zero,mul_zero,add_zero] at hR
  refine le_of_tendsto_of_tendsto hL hR ?_
  filter_upwards [h] with i hi
  exact hi.2 _ (by positivity) fun t ha hb =>
    (close_overlap hu hi.1 hv t).trans (add_le_add_right (ht t ha hb) _)

omit [CompleteSpace E] in
/-- The shifted energy origin only changes a phase on the unitary time axis. -/
theorem Estimate.analytic (he : Estimate a b k) (hu : GroupLaw U) (hl : Lower U c)
    (hx : ‖x.val‖ = 1) (hy : Extends U x.val) :
    Survival U x.val a b k ((⟪x.val,energy U x⟫_ℂ).re-c) := by
  obtain ⟨y,h0,hd,hs⟩ := hy
  have hn : ‖y 0‖ = 1 := h0 ▸ hx
  intro C hC ht
  refine he hC (compensated_diff c hd) (fun _ hz => hu.compensated_norm hl hd hs hn hz)
    (fun r hr => ?_) (fun t ha hb => ?_)
  · rw [← neg_mul]
    exact hu.compensated_lower c hd hs hn x h0 hr.le
  · rw [compensated_boundary c hs t,← h0]
    exact ht t ha hb

/-- First approximate a differentiable vector by normalized entire orbits. -/
theorem Estimate.domain (he : Estimate a b k) (hu : GroupLaw U) (hl : Lower U c)
    (hx : ‖x.val‖ = 1) :
    Survival U x.val a b k ((⟪x.val,energy U x⟫_ℂ).re-c) := by
  refine Survival.limit hu hx (hu.normalizedSmooth_tendsto hx)
    ((hu.normalizedSmooth_mean hx).sub (tendsto_const_nhds (x := c))) ?_
  filter_upwards [hu.normalizedSmooth_unit hx,self_mem_nhdsWithin] with σ hn hσ
  exact ⟨hn,he.analytic hu hl hn (extends_smooth hu x hσ)⟩

/-- A second approximation by normalized short-time averages requires just
a finite first moment. There is no bound on the norms of the generator images. -/
theorem Estimate.mean (he : Estimate a b k) (hk : 0 < k)
    (hu : GroupLaw U) (hl : Lower U c) (hv : ‖v‖ = 1) (hb : MeanBound U c v B) :
    Survival U v a b k B := by
  obtain ⟨m,_,hm,_,hlim⟩ := hb.limit hu hl
  have hden := (orbitAverage_tendsto U hu.joint hu.zero v).norm.pow 2
  rw [hv,one_pow] at hden
  have hnlim := hlim.div hden one_ne_zero
  rw [div_one] at hnlim
  have hs : Survival U v a b k m := by
    refine Survival.limit hu hv (normalized_limit hu hv) hnlim ?_
    filter_upwards [normalized_unit hu hv] with τ hn
    have hE := normalized_form hu v c τ
    rw [form,hn,one_pow,mul_one] at hE
    rw [Pi.div_apply,← hE]
    exact ⟨hn,he.domain hu hl hn⟩
  intro C hC ht
  exact (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hm hk.le))).trans
    (hs C hC ht)

#print axioms Survival.limit
#print axioms Estimate.analytic
#print axioms Estimate.domain
#print axioms Estimate.mean
end ADM.Slice.Confidence.Harmonic
