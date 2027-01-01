import SliceLocalSlopeProbe

/-! # First-order cancellation with only continuous dependence on slope -/
noncomputable section
namespace ADM.Slice.Local.Slope
open Pair Filter
open LocalWeight (Dom Fixed oneGen pulseGen one_congr)
open Sample.Binary (weights site probe inclined inclined_jet inclined_good inclined_origin
  response pulse_slope coord)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1600000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {F : Bool → Frame} {i₀ : Bool} {R A : Surface} {h : ℝ} {Q B : Jet → Op E}
  {k : Fin 3} {K L : Module.End ℂ (Dom F i₀ E)}
  {m : V →L[ℝ] ℝ} {v : E} {Φ Ψ : Dom F i₀ E}

/-- A first-order zero times a continuous zero gives a vanishing derivative. -/
private theorem zero_deriv {f : ℝ → ℝ} {g : ℝ → E}
    (hf : DifferentiableAt ℝ f 0) (hg : ContinuousAt g 0)
    (hf0 : f 0 = 0) (hg0 : g 0 = 0) :
    HasDerivAt (fun t => f t • g t) 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have h := hf.hasDerivAt.tendsto_slope_zero.smul
    (hg.tendsto.mono_left nhdsWithin_le_nhds)
  simpa only [hf0,hg0,zero_add,zero_smul,sub_zero,smul_smul,smul_eq_mul,smul_zero] using h

/-- A test agreeing on both normals makes the first variation of the
variable-minus-frozen generator vanish in all directions fixing the event.
Only continuity along the slope fiber, on the single tested vector, is used. -/
theorem Acts.still (ha : Acts F i₀ h Q B k K L) (hg : Good (Multi.chart F i₀) site R)
    (hm : m ((F false).n (jet R 0)) = m ((F true).n (jet R 0))) (v : E)
    (hq : ContinuousAt (fun M : J => Q (R 0,M) v) (jet R 0).2) :
    let Φ := centered F i₀ R m v
    Still (K Φ - oneGen F i₀ (weights (Q (jet R 0))) h Φ) R := by
  intro Φ d hd h₀
  let Z := fun t : ℝ => jet (line R d t) 0
  have hz : Z 0 = jet R 0 := by simp [Z]
  have h0 : (0:X) ∈ site := by simp [site]
  have hz' : DifferentiableAt ℝ Z 0 :=
    (Deformation.jet_line_deriv ((hg.regular.smoothAt h0).differentiableAt (by simp))
      ((hd.smoothAt h0).differentiableAt (by simp))).differentiableAt
  let f : ℝ → ℝ := fun t => m ((F false).n (Z t)) - m ((F true).n (Z t))
  let g : ℝ → E := fun t => (-Complex.I * (h:ℂ)) • (Q (Z t) v - Q (jet R 0) v)
  have hn (i : Bool) : DifferentiableAt ℝ (fun t => m ((F i).n (Z t))) 0 := by
    have hmem : Z 0 ∈ (F i).dom := by rw [hz]; exact hg.mem h0 i
    exact m.differentiableAt.comp 0 ((((F i).smoothAt hmem).differentiableAt (by simp)).comp 0 hz')
  have hf : DifferentiableAt ℝ f 0 := (hn false).sub (hn true)
  have hs : ContinuousAt (fun M : J => Q (R 0,M) v) (Z 0).2 := by rw [hz]; exact hq
  have hcv : ContinuousAt (fun t => Q (Z t) v) 0 := by
    have he : ∀ t, (R 0,(Z t).2) = Z t := fun t =>
      Prod.ext (by simp [Z,jet,line_apply,h₀]) rfl
    simpa only [Function.comp_def,he] using hs.comp (f:=fun t => (Z t).2) hz'.continuousAt.snd
  have hc' : ContinuousAt g 0 := continuousAt_const.smul (hcv.sub continuousAt_const)
  have hder := zero_deriv hf hc' (by simp [f,hz,hm]) (by simp [g,hz])
  unfold vary
  apply HasDerivAt.deriv
  refine hder.congr_of_eventuallyEq ?_
  have hline := Plot.line hg.regular hd 0
  filter_upwards [hline.eventually_good (f:=Multi.chart F i₀) (by simpa using hg)] with t ht
  exact ha.difference (R:=R) ht (by simp [line_apply,h₀]) m v

#print axioms Acts.still
end ADM.Slice.Local.Slope
