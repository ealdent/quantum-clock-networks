import TorusMotionFlowPath

/-! # Directional derivatives in the weak chart and exact wave cancellation -/
noncomputable section
namespace ADM.Quantum.Motion
open Filter Set
open scoped Topology ContDiff
open LatticeCharge (Site idx)
open TorusAtlas (Atlas Coord weaken shearUnit wave)
open TorusAtlas.Clip (Window Slots slots domain domain_iff compact compactSet mem_compactSet)
open TorusAtlas.Homogeneous (Trajectory)
open Osgood
open Real (exp sqrt)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {s c a T ε D B L C t E : ℝ} {u : Atlas s c} {w : Window u a}
  {d d₀ z v : TorusAtlas.State} {γ : ℝ → TorusAtlas.State}

/-- The finite-dimensional shear part of the differential. -/
def gapRate (d z v y : TorusAtlas.State) (j : Fin 5) :=
  2 * qGap d z j * qGap v y j + 2 * pGap d z j * pGap v y j

theorem shear_deriv {f g : ℝ → TorusAtlas.State} {y : TorusAtlas.State}
    (hf : HasDerivAt f v t) (hg : HasDerivAt g y t) :
    HasDerivAt (fun r => shearGap (f r) (g r)) (∑ j, gapRate (f t) (g t) v y j) t := by
  unfold shearGap
  apply HasDerivAt.fun_sum
  intro j _
  let Q := (ContinuousLinearMap.proj j).comp (TorusAtlas.hIn.comp TorusAtlas.xIn)
  let P := (ContinuousLinearMap.proj j).comp (TorusAtlas.hIn.comp TorusAtlas.pIn)
  have hq : HasDerivAt (fun r => qGap (f r) (g r) j) (qGap v y j) t :=
    (Q.hasFDerivAt.comp_hasDerivAt t hf).sub (Q.hasFDerivAt.comp_hasDerivAt t hg)
  have hp : HasDerivAt (fun r => pGap (f r) (g r) j) (pGap v y j) t :=
    (P.hasFDerivAt.comp_hasDerivAt t hf).sub (P.hasFDerivAt.comp_hasDerivAt t hg)
  simpa only [Nat.cast_ofNat,show 2-1=(1:ℕ) by decide,pow_one,gapRate] using
    (hq.fun_pow 2).add (hp.fun_pow 2)

theorem excess_deriv (w : Window u a) (hd : d ∈ domain s a) :
    fderiv ℝ (excess u) d =
      fderiv ℝ u.H d - (fderiv ℝ u.H (low d)).comp flowLow := by
  have h₁ := (u.analytic_H (w.inside _ hd)).differentiableAt.hasFDerivAt
  have h₂ := (u.analytic_H (w.inside _ (low_mem hd))).differentiableAt.hasFDerivAt
  exact (h₁.sub (h₂.comp d flowLow.hasFDerivAt)).fderiv

theorem excess_diff (w : Window u a) (hd : d ∈ domain s a) :
    DifferentiableAt ℝ (excess u) d :=
  (u.analytic_H (w.inside _ hd)).differentiableAt.sub
    ((u.analytic_H (w.inside _ (low_mem hd))).differentiableAt.comp d flowLow.differentiableAt)

theorem clock_diff_low (w : Window u a) (hd : d ∈ domain s a) (hv : low v = v) :
    clockJet u d v - clockJet u (low d) v = (-4/c)*fderiv ℝ (excess u) d v := by
  rw [excess_deriv w hd,ContinuousLinearMap.sub_apply,ContinuousLinearMap.comp_apply,
    flowLow_apply,hv,mul_sub]
  rfl

def shearQ (j : Fin 5) : TorusAtlas.State := (0,shearUnit j,0)
def shearP (j : Fin 5) : TorusAtlas.State := (0,0,shearUnit j)

theorem shearQ_norm (j : Fin 5) : ‖shearQ j‖ ≤ 1 := by
  simp [shearQ,shearUnit,Prod.norm_def,Pi.norm_single]
theorem shearP_norm (j : Fin 5) : ‖shearP j‖ ≤ 1 := by
  simp [shearP,shearUnit,Prod.norm_def,Pi.norm_single]

namespace Segment
variable (q : Segment u a T ε γ)
include q

theorem jet (w : Window u a) (hd : d ∈ domain s a) (v : TorusAtlas.State) :
    energyJet (energy u T ε γ) (weaken d) v =
      fderiv ℝ (excess u) d v +
        ∑ j, gapRate d (extendPath T ε γ (d.1-s)) v
          (v.1 • deriv (extendPath T ε γ) (d.1-s)) j := by
  let f := fun r : ℝ => d + r • v
  have hf : HasDerivAt f v 0 := chart_direction d v
  have hf₀ : f 0 = d := by simp [f]
  have he := ((q.energy_smooth w (mem_compactSet hd)).differentiableAt
    (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq 0
    (weaken.hasFDerivAt.comp_hasDerivAt 0 hf) (by simp [hf₀])
  have hx := (excess_diff w hd).hasFDerivAt.comp_hasDerivAt_of_eq 0 hf hf₀.symm
  have hr : HasDerivAt (fun r => (f r).1-s) v.1 0 :=
    (TorusAtlas.height.hasFDerivAt.comp_hasDerivAt 0 hf).sub_const s
  have hg := (q.extension.differentiable (by norm_num) (d.1-s)).hasDerivAt.scomp_of_eq 0 hr
    (by rw [hf₀])
  have hgap := shear_deriv hf hg
  have hdata : HasDerivAt (energy u T ε γ ∘ (weaken ∘ f))
      (fderiv ℝ (excess u) d v + ∑ j, gapRate d (extendPath T ε γ (d.1-s))
        v (v.1 • deriv (extendPath T ε γ) (d.1-s)) j) 0 := by
    simp only [Function.comp_apply,hf₀] at hgap
    exact (hx.add hgap).congr_of_eventuallyEq
      (Eventually.of_forall fun r => energy_eval u T ε γ (f r))
  exact he.unique hdata

/-- Erasing waves kills the low differential on this entire subspace.
The wave part of the error jet is precisely the Hamiltonian jet. -/
theorem wave_jet (w : Window u a) (hd : d ∈ domain s a) (hv : low v = 0) :
    energyJet (energy u T ε γ) (weaken d) v = fderiv ℝ u.H d v := by
  have ht : v.1 = 0 := congrArg Prod.fst hv
  have hq : v.2.1.1 = 0 := congrArg (fun x : TorusAtlas.State => x.2.1.1) hv
  have hp : v.2.2.1 = 0 := congrArg (fun x : TorusAtlas.State => x.2.2.1) hv
  rw [q.jet w hd,excess_deriv w hd,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.comp_apply,flowLow_apply,hv,map_zero,sub_zero]
  simp [gapRate,qGap,pGap,ht,hq,hp]

theorem shear_q (w : Window u a) (hd : d ∈ domain s a)
    (ht : |t| ≤ T) (hs : d.1 = s+t) (j : Fin 5) :
    energyJet (energy u T ε γ) (weaken d) (shearQ j) =
      fderiv ℝ (excess u) d (shearQ j) + 2*qGap d (γ t) j := by
  rw [q.jet w hd,hs,add_sub_cancel_left,(q.agrees ht).eq_of_nhds]
  simp [gapRate,qGap,pGap,shearQ,shearUnit,Pi.single_apply]

theorem shear_p (w : Window u a) (hd : d ∈ domain s a)
    (ht : |t| ≤ T) (hs : d.1 = s+t) (j : Fin 5) :
    energyJet (energy u T ε γ) (weaken d) (shearP j) =
      fderiv ℝ (excess u) d (shearP j) + 2*pGap d (γ t) j := by
  rw [q.jet w hd,hs,add_sub_cancel_left,(q.agrees ht).eq_of_nhds]
  simp [gapRate,qGap,pGap,shearP,shearUnit,Pi.single_apply]

#print axioms jet
#print axioms wave_jet
#print axioms shear_q
#print axioms shear_p
end Segment

end ADM.Quantum.Motion
