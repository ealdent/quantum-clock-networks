import TorusSpacetime

/-! # A uniform derivative test for averaged scalar readings on the torus -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Stripe
open TorusSpace Filter Set Finset
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1300000


def JointSmooth (w : ℝ → R) (r : ℝ) := ∀ x, ContDiffAt ℝ ∞
  (fun y : ℝ × Point => eval y.2 (w y.1)) (r,x)

private theorem recenter {f : ℝ → ℝ} {d t : ℝ} (h : HasDerivAt (fun s => f (t+s)) d 0) :
    HasDerivAt f d t := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at h ⊢
  simpa only [zero_add,add_zero] using h

open Classical in
def dt (w : ℝ → R) (r : ℝ) : R :=
  if h : ∃ f, Variation (fun t => w (r+t)) f then h.choose else 0

variable {w : ℝ → R} {r : ℝ}

theorem JointSmooth.variation (h : JointSmooth w r) :
    Variation (fun t => w (r+t)) (dt w r) := by
  have he : ∃ f, Variation (fun t => w (r+t)) f := by
    have hj : ∃ f, JetVariation (fun t => w (r+t)) f := by
      refine exists_jetVariation_of_contDiffAt _ fun x => ?_
      let l := fun y : ℝ × Point => (r+y.1,y.2)
      have hr : ContDiffAt ℝ ∞ (fun y : ℝ × Point => eval y.2 (w y.1)) (l (0,x)) := by
        simpa only [l,add_zero] using h x
      exact hr.comp (0,x) (show ContDiffAt ℝ ∞ l (0,x) by unfold l; fun_prop)
    exact ⟨hj.choose,hj.choose_spec.base⟩
  rw [dt,dif_pos he]; exact he.choose_spec

theorem JointSmooth.average (h : JointSmooth w r) :
    HasDerivAt (fun t => avg (w t)) (avg (dt w r)) r :=
  recenter h.variation.average

theorem JointSmooth.pointwise (h : JointSmooth w r) (x : Point) :
    HasDerivAt (fun t => eval x (w t)) (eval x (dt w r)) r :=
  recenter (h.variation.pointwise x)

theorem dt_continuous (h : ∀ᶠ r in 𝓝 (0 : ℝ), JointSmooth w r) (x : Point) :
    ContinuousAt (fun y : ℝ × Point => eval y.2 (dt w y.1)) (0,x) := by
  let f := fun y : ℝ × Point => fun t : ℝ => eval y.2 (w t)
  have hf : ContDiffAt ℝ ∞ (Function.uncurry f) ((0,x),0) :=
    (h.self_of_nhds x).comp (f := fun p : (ℝ × Point) × ℝ => (p.2,p.1.2))
      ((0,x),0) (by fun_prop)
  have hd : ContDiffAt ℝ 0 (fun y => fderiv ℝ (f y) y.1) (0,x) :=
    hf.fderiv (g:=Prod.fst) contDiffAt_fst (by simp)
  apply (hd.continuousAt.clm_apply (continuousAt_const (y := (1:ℝ)))).congr
  filter_upwards [continuousAt_fst.tendsto.eventually h] with y hy
  exact (hy.pointwise y.2).deriv

/-- A positive average of the first variation gives a genuinely monotone
reading on a two-sided interval. Spatial derivatives may change sign. -/
theorem mean_monotone (h : ∀ᶠ r in 𝓝 (0 : ℝ), JointSmooth w r)
    (hp : 0 < avg (dt w 0)) :
    ∃ ε > (0:ℝ), StrictMonoOn (fun r => avg (w r)) (Ioo (-ε) ε) := by
  let a := avg (dt w 0)
  have he : ∀ᶠ r in 𝓝 (0:ℝ), ∀ x, 0 < eval x (dt w r - dt w 0 + a • (1:R)) := by
    refine uniform_cell (fun r => dt w r - dt w 0 + a • (1:R)) (fun r => 0 < r) ?_
    intro x
    simp only [map_add,map_sub,map_smul,map_one,smul_eq_mul,mul_one]
    have hc := ((dt_continuous h x).sub (Variation.fixed (dt w 0) x)).add
      (continuousAt_const (y := a))
    exact hc.eventually (lt_mem_nhds (by simpa only [sub_self,zero_add] using hp))
  obtain ⟨ε,hε,hr⟩ := Metric.mem_nhds_iff.mp (h.and he)
  rw [Real.ball_eq_Ioo,zero_sub,zero_add] at hr
  refine ⟨ε,hε,strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    (fun t ht => (hr ht).1.average.continuousAt.continuousWithinAt) (fun t ht => ?_)⟩
  obtain ⟨ht₁,ht₂⟩ := hr (interior_subset ht)
  rw [ht₁.average.deriv]
  simpa only [map_add,map_sub,map_smul,avg_one,smul_eq_mul,mul_one,a,sub_add_cancel]
    using avg_pos _ ht₂

#print axioms mean_monotone

end ADM.Quantum.TorusAtlas.Stripe
