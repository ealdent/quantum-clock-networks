import SliceDirectBase

/-! # Differentiating an embedding section at a varying smooth normal -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Direct
open Family MeasureTheory Pair
open scoped BoundedContinuousFunction Classical

variable {b : Bundle} {S : Finset X} {T : ℝ → Surface → ℂ}
 {N M : X → ℝ} {B C : X → X} {a h : ℝ} {x : X} {A : Surface}

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {Y : P → Surface} {u : P → ℝ} {p : P}

theorem Bundle.point {b : Bundle} (ha : a ∈ b.K) (hn : Regular S ℝ N) (hb : Regular S X B) :
    Direction b.patch S (deform (b.F a) N B) := by
  have hu := Direction.deform (restrictFrame b.F b.opens b.compact ha) hn hb
  exact ⟨@hu.smooth,@hu.first⟩

/-- A varying lapse normal on each member of a joint smooth plot. -/
theorem Bundle.plot (hn : Regular S ℝ N) (hb : Regular S X B)
    (hy : Plot S Y p) (hg : Good b.patch S (Y p)) (hu : u p ∈ b.K)
    (hs : ∀ᶠ w in 𝓝 p, ContDiffAt ℝ ∞ u w) :
    Plot S (fun w => deform (b.F (u w)) N B (Y w)) p := by
  intro y h
  let D (r : P × X) := (u r.1, jet (Y r.1) r.2)
  have hF : Tendsto Prod.fst (𝓝 (p,y)) (𝓝 p) := continuousAt_fst
  have hS : Tendsto Prod.snd (𝓝 (p,y)) (𝓝 y) := continuousAt_snd
  have hd : ∀ᶠ r in 𝓝 (p,y), ContDiffAt ℝ ∞ D r := by
    filter_upwards [hy y h, hF.eventually hs] with r hr he
    exact (he.comp r contDiffAt_fst).prodMk (hr.prodMk (smooth_fderiv hr))
  have h₀ : D (p,y) ∈ Family.joint b.F := hg.mem h _ hu
  have hm := hd.self_of_nhds.continuousAt.eventually (b.opens.eventually_mem h₀)
  filter_upwards [hy y h,hd,hm,hS.eventually (hn y h),hS.eventually (hb y h)] with r hr he hdom hN hB
  exact ((hN.comp r contDiffAt_snd).smul
    ((b.smooth.contDiffAt (b.opens.mem_nhds hdom)).comp r he)).add
    ((smooth_fderiv hr).clm_apply (hB.comp r contDiffAt_snd))

/-- A derivative at fixed parameter, then joint smoothness again. -/
theorem Symbolic.joint_delta (ht : Symbolic b S T) (hn : Regular S ℝ N) (hb : Regular S X B)
    (hy : Plot S Y p) (hg : Good b.patch S (Y p)) (hu : u p ∈ b.K)
    (hs : ∀ᶠ w in 𝓝 p, ContDiffAt ℝ ∞ u w) :
    ContDiffAt ℝ ∞
      (fun w => delta b.patch S (deform (b.F (u w)) N B) (T (u w)) (Y w)) p := by
  let Z := fun w => deform (b.F (u w)) N B (Y w)
  have hz : Plot S Z p := Bundle.plot hn hb hy hg hu hs
  have hr : ContDiffAt ℝ ∞ (fun w => vary (T (u w)) (Y w) (Z w)) p := by
    apply smooth_deriv_param (Y:=fun w r => T (u w) (line (Y w) (Z w) r))
    refine ht.joint (u:=fun q : P × ℝ => u q.1) (hy.linePlot hz 0)
      (by simpa using hg) hu ?_
    have hf : Tendsto Prod.fst (𝓝 (p,(0:ℝ))) (𝓝 p) := continuousAt_fst
    exact (hf.eventually hs).mono fun w hw => hw.comp w contDiffAt_fst
  refine hr.congr_of_eventuallyEq ?_
  exact (hy.eventually_good hg).mono fun _ h => delta_at h _ _

theorem Symbolic.delta (ht : Symbolic b S T) (hn : Regular S ℝ N) (hb : Regular S X B) :
    Symbolic b S (fun a => ADM.Slice.delta b.patch S (deform (b.F a) N B) (T a)) where
  test a ha := (ht.test a ha).delta (Bundle.point ha hn hb)
  cont A := by
    by_cases hg : Good b.patch S A
    · intro a ha
      exact (ht.joint_delta hn hb (Plot.const a hg.regular) hg (u:=id) ha
        (Eventually.of_forall fun _ => contDiffAt_id)).continuousAt.continuousWithinAt
    simpa only [delta_off hg] using
      (continuousOn_const (c:=(0:ℂ)) (s:=b.K))
  joint hy hg hu hs := ht.joint_delta hn hb hy hg hu hs
#print axioms Bundle.point
#print axioms Bundle.plot
#print axioms Symbolic.joint_delta
#print axioms Symbolic.delta

end Direct

end ADM.Slice
