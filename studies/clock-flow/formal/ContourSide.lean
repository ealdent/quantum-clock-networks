import ClockFlow.Family

/-! Integrating along a side preserves analyticity in an external
parameter, including when the two endpoints are fixed boundary values. -/
noncomputable section
namespace ClockFlow.Tube
open Complex Filter Topology Set MeasureTheory Metric
variable {s : Set ℂ} {z w d : ℂ} {a b h x y : ℝ}


def reduce (a b : ℝ) := projIcc (min a b) (max a b) min_le_max

theorem integral_ok (f : C(↥(uIcc a b),ℂ)) :
    IntervalIntegrable (fun x => f (reduce a b x)) volume a b :=
  (f.continuous.comp continuous_projIcc).intervalIntegrable a b

local instance compactPath (a b : ℝ) : CompactSpace ↥(uIcc a b) :=
  isCompact_iff_compactSpace.mp isCompact_uIcc

def takeSide (a b : ℝ) : C(↥(uIcc a b),ℂ) →L[ℂ] ℂ :=
  let L : C(↥(uIcc a b),ℂ) →ₗ[ℂ] ℂ := {
    toFun := fun f => ∫ x in a..b, f (reduce a b x)
    map_add' := fun f g => intervalIntegral.integral_add (integral_ok f) (integral_ok g)
    map_smul' := fun r f => intervalIntegral.integral_smul r _ }
  L.mkContinuous |b-a| fun f => by
    rw [mul_comm]
    exact intervalIntegral.norm_integral_le_of_norm_le_const (f := fun x => f (reduce a b x)) (fun x _ => f.norm_coe_le_norm _)

theorem along (o : IsOpen s) (F : ℂ → ℝ → ℂ)
    (fc : ContinuousOn (Function.uncurry F) (s ×ˢ uIcc a b))
    (p : ∀ x ∈ uIcc a b, DifferentiableOn ℂ (fun z => F z x) s) :
    AnalyticOnNhd ℂ (fun z => ∫ x in a..b, F z x) s := by
  classical
  have ok (d : ℂ) (h : d ∈ s) : Continuous (fun t : ↥(uIcc a b) => F d t) :=
    fc.comp_continuous (continuous_const.prodMk continuous_subtype_val) fun t => ⟨h,t.prop⟩
  let G : ℂ → C(↥(uIcc a b),ℂ) := fun d =>
    if h : d ∈ s then ⟨_,ok d h⟩ else 0
  have e (d : ℂ) (h : d ∈ s) (x : ↥(uIcc a b)) : G d x = F d x := by
    simp [G,h]
  have c : ContinuousOn G s := by
    rw [continuousOn_iff_continuous_restrict]
    apply ContinuousMap.continuous_of_continuous_uncurry
    have t : Continuous (fun y : ↥s × ↥(uIcc a b) => F y.1 y.2) :=
      fc.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd)) fun y => ⟨y.1.prop,y.2.prop⟩
    exact t.congr fun y => (e _ y.1.prop y.2).symm
  have j := family o G c (fun x => (p x x.prop).congr fun d h => e d h x)
  intro d h
  apply ((takeSide a b).analyticAt _ |>.comp (j d h)).congr
  filter_upwards [o.mem_nhds h] with w hw
  change (∫ x in a..b, G w (reduce a b x)) = _
  apply intervalIntegral.integral_congr
  intro x hx
  change G w (reduce a b x)=F w x
  rw [e _ hw,reduce,projIcc_of_mem _ hx]

end ClockFlow.Tube
