import ShapeReading

/-! Actual moving-point derivatives and the metric-scalar evolution law
in coordinates. There is no assumed law for the resulting clock. -/
noncomputable section
namespace ADM.Quantum.ShapeTime
open TorusSpace Wheeler HJ
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
open Half (Positive)
open Filter
open scoped Topology


def vector (X : Vec R) (x : Point) : Point := fun i => eval x (X i)

theorem dir_fderiv (f : R) (X : Vec R) (x : Point) :
    fderiv ℝ (fun y => eval y f) x (vector X x) = eval x (chart.dir X f) := by
  have e : vector X x = ∑ i, (eval x (X i)) • axis i := by
    funext j
    simp [vector,Finset.sum_apply,axis]
  rw [e,Electric.Chart.dir,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,smul_eq_mul,map_mul,d_eval]

theorem moving_derivative {t : ℝ} {F : ℝ → R} {d : R} {X : Vec R} {x : ℝ → Point}
    (hf : Variation (fun s => F (t+s)) d) (hx : HasDerivAt x (-vector X (x t)) t) :
    HasDerivAt (fun s => eval (x s) (F s)) (eval (x t) d - eval (x t) (chart.dir X (F t))) t := by
  have hc : ContinuousAt (fun s => (s,x (t+s))) (0 : ℝ) := by
    have h : ContinuousAt x (t + 0) := by rw [add_zero]; exact hx.continuousAt
    exact continuousAt_id.prodMk (h.comp (f:=fun s => t+s) (continuousAt_const.add continuousAt_id))
  have hc' : ContinuousAt (fun p : ℝ × Point =>
      eval p.2 (secant (fun s => F (t+s)) d p.1)) (0,x (t+0)) := by
    rw [add_zero]
    exact hf _
  have hv := hc'.comp (f:=fun s => (s,x (t+s))) hc
  have ha := (((smooth (F t)).differentiable (by simp)) (x t)).hasFDerivAt.comp_hasDerivAt t hx
  rw [map_neg,dir_fderiv] at ha
  have hb := (hv.tendsto.mono_left (nhdsWithin_le_nhds (s:={0}ᶜ))).add ha.tendsto_slope_zero
  simp only [Function.comp_def,secant_zero,add_zero,← sub_eq_add_neg] at hb
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  refine hb.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  change s ≠ 0 at hs
  simp only [secant_eval _ _ _ hs,smul_eq_mul,add_zero]
  ring

/-- A path obeys the true smooth metric and scalar shift plus the volume-phase
drift. The equation requires the same regularity for every spatial jet.
Only the input coordinates enter this definition. -/
def MovingAt (Z : ℝ → Q) (c : ℝ) (N : R) (X : Vec R) (t : ℝ) : Prop :=
  ∀ j, JetVariation (fun s => (Z (t+s)).val j)
    (project region.flip (((tangent X).X (Z t)) + drift c N (Z t)) j)

theorem MovingAt.read {Z : ℝ → Q} {c : ℝ} {N : R} {X : Vec R} {t : ℝ}
    (h : MovingAt Z c N X t) (a : L) :
    Variation (fun s => region.read (Z (t+s)) a)
      (region.velocity (Z t) a ((tangent X).X (Z t)) + region.velocity (Z t) a (drift c N (Z t))) := by
  rw [← map_add,Region.velocity,LinearMap.comp_apply,Density.tangent_eq]
  have he := Density.variation (F:=fun s => (Z (t+s)).val) (v:=project region.flip
    (((tangent X).X (Z t)) + drift c N (Z t))) h (fun s => region.valid_expr a (Z (t+s)))
  simp only [Region.expr_eval,add_zero] at he
  exact he.base

#print axioms moving_derivative
#print axioms MovingAt.read
end ADM.Quantum.ShapeTime
