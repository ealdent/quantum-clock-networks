import SliceFluxNormalBracket

/-! # Lie transport of a lapse by moving marks -/
noncomputable section
namespace ADM.Slice.GraphFlux.ProperNormal
open Filter Set TorusSpace
open scoped Topology ContDiff Real
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 1200000
open Quantum

set_option synthInstance.maxSize 3600
set_option maxRecDepth 3900

variable {T : R}


def valueAt (X : Vec R) (x : Point) : Point := fun i => eval x (X i)

theorem adv_eval (X : Vec R) (f : R) (x : Point) :
    fderiv ℝ (fun y => eval y f) x (valueAt X x) = eval x (adv X f) := by
  have he : valueAt X x = ∑ i, eval x (X i) • axis i := by
    funext j
    simp [valueAt,Finset.sum_apply,axis,smul_eq_mul,mul_ite]
  rw [he]
  simp only [map_sum,map_smul,smul_eq_mul,adv,map_mul,d_eval]

variable {x : Point} {X : Vec R} {y : ℝ → Point} {F : ℝ → R} {f : R}

/-- A periodic function measured at a moving mark sees its explicit
first variation plus the ordinary directional derivative in space. -/
theorem material_deriv (hf : Variation F f) (hy : y 0 = x)
    (hd : HasDerivAt y (valueAt X x) 0) :
    HasDerivAt (fun s => eval (y s) (F s)) (eval x (f + adv X (F 0))) 0 := by
  have hb : HasDerivAt (fun s => eval (y s) (F 0)) (eval x (adv X (F 0))) 0 := by
    have hv := ((smooth (F 0)).differentiable (by simp) (y 0)).hasFDerivAt.comp_hasDerivAt 0 hd
    rw [hy,adv_eval] at hv
    exact hv
  have hp : ContinuousAt (fun s => (s,y s)) 0 := continuousAt_id.prodMk_nhds hd.continuousAt
  have hs : Tendsto (fun s => eval (y s) (secant F f s)) (𝓝 0) (𝓝 (eval x f)) := by
    have hu := (hf (y 0)).comp (f:=fun s => (s,y s)) hp
    simpa only [ContinuousAt,Function.comp_def,secant_zero,hy] using hu
  have he : HasDerivAt (fun s => eval (y s) (F s) - eval (y s) (F 0)) (eval x f) 0 := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    refine (tendsto_nhdsWithin_of_tendsto_nhds hs).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hn
    rw [zero_add,sub_self,sub_zero,secant_eval _ _ _ (show s ≠ 0 from hn)]
    simp only [smul_eq_mul,div_eq_inv_mul]
  simpa only [map_add,sub_add_cancel] using he.fun_add hb

/-- Only the first jet of the mark map is needed at the identity.
In particular any curve of diffeomorphisms with this jet gives the same answer. -/
structure Tracks (X : Vec R) (ψ : ℝ → Point → Point) : Prop where
  start : ∀ x, ψ 0 x = x
  tangent : ∀ x, HasDerivAt (fun s => ψ s x) (valueAt X x) 0

def trail (X : Vec R) (s : ℝ) (x : Point) := x + s • valueAt X x

theorem trail_tracks (X : Vec R) : Tracks X (trail X) := by
  constructor
  · intro x
    rw [trail,_root_.zero_smul,add_zero]
  intro x
  simpa only [one_smul] using
    ((hasDerivAt_id' (0:ℝ)).smul_const (valueAt X x)).const_add x

variable {ψ : ℝ → Point → Point} {W W' M N : R} {U A J : ℝ → R}

theorem fixed_iff (hq : Tracks X ψ) (hr : Regular J) (hj : J 0 = N) :
    (∀ x, HasDerivAt (fun s => eval (ψ s x) (J s)) 0 0) ↔
      JetVariation J (-(adv X N)) := by
  obtain ⟨g,hg⟩ := exists_jetVariation_of_contDiffAt J hr
  constructor
  · intro h
    have he : g + adv X N = 0 := by
      apply eval_ext
      intro x
      rw [map_zero,← hj]
      exact (material_deriv hg.base (hq.start x) (hq.tangent x)).unique (h x)
    rw [← eq_neg_of_add_eq_zero_left he]
    exact hg
  intro hk x
  simpa only [hj,neg_add_cancel,map_zero] using
    material_deriv hk.base (hq.start x) (hq.tangent x)

theorem Tangent.held (q : Tangent T W W' M N U A J) (hq : Tracks (v T W M) ψ)
    (x : Point) : HasDerivAt (fun s => eval (ψ s x) (J s)) 0 0 := by
  simpa only [q.lapse,neg_add_cancel,map_zero] using
    material_deriv q.lapseJet.base (hq.start x) (hq.tangent x)

theorem Tangent.time (q : Tangent T W W' M N U A J) (hq : Tracks (v T W M) ψ)
    (x : Point) :
    HasDerivAt (fun s => eval (ψ s x) (U s)) (eval x (marked T W M).1) 0 := by
  simpa only [q.graph,marked] using
    material_deriv q.graphJet.base (hq.start x) (hq.tangent x)

#print axioms material_deriv
#print axioms fixed_iff
#print axioms Tangent.held
#print axioms Tangent.time
end ADM.Slice.GraphFlux.ProperNormal
