import TorusUniversalShear
import TorusSignalSecond
import TorusAtlasJets

/-! # A uniform convex neighborhood in all five shear momenta -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.Universal
open TorusSpace Wheeler Filter Set
open AntiWick.Infinite (AllMode law)
open scoped InnerProductSpace
open LatticeCharge (Site)
open TensorForm (Index)
open LatticeAtlas (Sequence envelope loss lighter site)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1200000

variable {s c a : ℝ} {d : State} {u : Atlas s c}
variable (b : ScaleTT.Frame) (ρ : TorusQuantum.Width)

open AntiWick.Infinite.Signal (second_of_limit)

def curvature (u : Atlas s c) (g : Fin 5) (d : State) :=
  fderiv ℝ (fderiv ℝ u.H) d (direction g) (direction g)

theorem line_deriv {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : State → F}
    (d v : State) (t : ℝ) (hf : DifferentiableAt ℝ f (d + t • v)) :
    HasDerivAt (fun x : ℝ => f (d + x • v)) (fderiv ℝ f (d + t • v) v) t := by
  have h : HasDerivAt (fun x : ℝ => d + x • v) v t := by
    simpa using ((hasDerivAt_id' t).smul_const v).const_add d
  exact hf.hasFDerivAt.comp_hasDerivAt t h

theorem force_deriv (u : Atlas s c) (g : Fin 5) (d : State) (t : ℝ)
    (h : Ball s u.t (d + t • direction g)) :
    HasDerivAt (fun x : ℝ => fderiv ℝ u.H (d + x • direction g) (direction g))
      (curvature u g (d + t • direction g)) t := by
  have hs : ContDiffAt ℝ 2 u.H (d + t • direction g) := (u.analytic_H h).contDiffAt
  have hd := (hs.fderiv_right (m:=1) le_rfl).differentiableAt le_rfl
  simpa [curvature] using (line_deriv _ _ _ hd).clm_apply (hasDerivAt_const t (direction g))

theorem center_value (u : Atlas s c) (g : Fin 5) :
    curvature u g (s,0,0) = 2 * Real.exp (-(3*s)) := by
  refine second_of_limit (g := fun x : ℝ => fderiv ℝ u.H ((s,0,0) + x • direction g)
    (direction g)) ?_ ?_ (kinetic u g)
  · have ht : Tendsto (fun t : ℝ => ((s,0,0) : State) + t • direction g) (𝓝 0) (𝓝 (s,0,0)) := by
      simpa using (show Continuous (fun t : ℝ => ((s,0,0) : State) + t • direction g)
        from by fun_prop).tendsto 0
    filter_upwards [ht.eventually u.near] with t h
    exact (line_deriv _ _ _ (u.analytic_H h).differentiableAt).sub_const _
  · have he := force_deriv u g (s,0,0) 0 (by simpa using u.near.self_of_nhds)
    simpa only [zero_smul,add_zero] using he

theorem positive (u : Atlas s c) :
    ∀ᶠ d in 𝓝 ((s,0,0) : State), ∀ g, 0 < curvature u g d := by
  refine eventually_all.mpr fun g => ?_
  have hs : ContDiffAt ℝ 2 u.H (s,0,0) := (u.analytic_H u.near.self_of_nhds).contDiffAt
  have hc : ContinuousAt (curvature u g) (s,0,0) :=
    (((hs.fderiv_right (m:=1) le_rfl).fderiv_right (m:=0) le_rfl).continuousAt.clm_apply
      continuousAt_const).clm_apply continuousAt_const
  exact hc.eventually (lt_mem_nhds (by rw [center_value]; positivity))

#print axioms positive
#print axioms center_value

end ADM.Quantum.TorusAtlas.Clip.Universal
