import SplitOrbitSector

/-! # Strong continuity and the classical shift generator on the direct integral -/
noncomputable section
namespace ADM.Split.Finite.GNS.Orbit
open MeasureTheory Filter
open scoped Topology ENNReal InnerProductSpace
open Boost (coords)
open ADM.Gowdy
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 4200
set_option maxHeartbeats 1050000
set_option maxRecDepth 3000

open Moment (variance)

variable {ι : Type*} {l : Filter ι} {g : ι → TorusSpace.R} {f : TorusSpace.R}

theorem fiber_tendsto (s : ℝ) (h : Tendsto (fun i => variance ((ρ s).weight * (g i - f)))
    l (𝓝 0)) (x : K) : Tendsto (fun i => atFiber s (g i) x) l (𝓝 (atFiber s f x)) := by
  apply strong_of_variance (u := fun i => (coords (-s)).lapse (g i))
    (h := (coords (-s)).lapse f)
  refine h.congr fun i => ?_
  rw [←fiber_variance]
  simp only [Coordinates.lapse,map_sub,mul_sub]

/-- Pointwise weighted variance convergence suffices. The weights need no common bound. -/
theorem R_tendsto [l.IsCountablyGenerated]
    (h : ∀ᵐ s ∂(volume : Measure ℝ), Tendsto (fun i => variance ((ρ s).weight * (g i - f)))
      l (𝓝 0)) (v : H) : Tendsto (fun i => R (g i) v) l (𝓝 (R f v)) :=
  Fiber.act_tendsto_of_ae (W := fun i s => atFiber s (g i))
    (fun i => fiber_strong (g i)) (fiber_strong f) (h.mono fun s hs => fiber_tendsto s hs) v

theorem R_joint (p : ℝ → TorusSpace.R)
    (h : ∀ s r : ℝ, Tendsto (fun t => variance ((ρ s).weight * (p t - p r))) (𝓝 r) (𝓝 0)) :
    Continuous (fun y : ℝ × H => R (p y.1) y.2) := by
  apply Fiber.act_joint (fun t s => atFiber s (p t)) (fun t => fiber_strong (p t))
  intro s x
  rw [continuous_iff_continuousAt]
  exact fun r => fiber_tendsto s (h s r) x

theorem R_smul_joint (f : TorusSpace.R) :
    Continuous (fun y : ℝ × H => R (y.1 • f) y.2) := by
  refine R_joint (fun t => t • f) (fun s r => ?_)
  simp only [←sub_smul,mul_smul_comm,variance_smul]
  have h : Tendsto (fun t : ℝ => t) (𝓝 r) (𝓝 r) := tendsto_id
  simpa only [sub_self,zero_pow (by decide : 2 ≠ 0),zero_mul] using
    ((h.sub_const r).pow 2).mul_const (variance ((ρ s).weight * f))

private theorem joint_fixed {p : ℝ → TorusSpace.R}
    (h : Continuous (fun y : ℝ × H => R (p y.1) y.2)) (v : H) :
    Continuous (fun t => R (p t) v) := by
  have c : Continuous (fun t : ℝ => (t,v)) := continuous_id.prodMk continuous_const
  simpa only [Function.comp_def] using h.comp c

theorem R_smul (f : TorusSpace.R) (v : H) : Continuous (fun t : ℝ => R (t • f) v) :=
  joint_fixed (p := fun t => t • f) (R_smul_joint f) v

theorem R_lapse_joint (f : TorusSpace.R) :
    Continuous (fun y : ℝ × H => R ((coords y.1).lapse f) y.2) := by
  refine R_joint (fun t => (coords t).lapse f) (fun s r => ?_)
  simp only [mul_sub]
  exact Boost.variance_weighted (ρ s).weight f r

theorem R_lapse (f : TorusSpace.R) (v : H) :
    Continuous (fun t => R ((coords t).lapse f) v) :=
  joint_fixed (p := fun t => (coords t).lapse f) (R_lapse_joint f) v

/-- This is a limit of unitaries indexed by lapse difference quotients. -/
theorem R_rate (f : TorusSpace.R) (v : H) :
    Tendsto (fun t : ℝ => R (t⁻¹ • ((coords t).lapse f - f)) v)
      (𝓝[≠] (0 : ℝ)) (𝓝 (R (SplitADM.lapseRate Boost.X f) v)) :=
  R_tendsto (Eventually.of_forall fun s => Boost.variance_rate (ρ s).weight f) v

#print axioms fiber_tendsto
#print axioms R_tendsto
#print axioms R_joint
#print axioms R_smul_joint
#print axioms R_smul
#print axioms R_lapse_joint
#print axioms R_lapse
#print axioms R_rate

end ADM.Split.Finite.GNS.Orbit
