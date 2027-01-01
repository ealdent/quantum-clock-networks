import TensorCubicEdgeJoin

/-! # No correction depending only on the endpoint values and slopes suffices -/
noncomputable section
namespace ADM.Quantum.HJ.TensorCubic
open Filter Set Flow RadialTT
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

open Flow.DeSitter Flow.DeSitter.Torus ADM.Gowdy ADM.Gowdy.Operator.Spectrum
open scoped InnerProductSpace
variable {c k : ℝ}

open TorusSpace LatticeTT EinsteinVertex
open TensorForm (Ray Forward forward_ne)
open LocalHessian (sine phase sine_eval)

namespace Window
open scoped ContDiff
variable {s t : ℝ} {f : ℝ → ℂ}

namespace Edge
open Scan
variable {r : ℝ}

def demo (x : ℝ) : ℂ := (x:ℂ)^2*((x:ℂ)-1)^2

theorem demo_smooth : ContDiff ℝ ∞ demo := by
  have h : ContDiff ℝ ∞ (fun x : ℝ => (x:ℂ)) := Complex.ofRealCLM.contDiff
  exact (h.pow 2).mul ((h.sub contDiff_const).pow 2)

theorem demo_deriv :
    deriv demo = fun x : ℝ => 4*(x:ℂ)^3 - 6*(x:ℂ)^2 + 2*(x:ℂ) := by
  funext x
  have h : HasDerivAt (fun z : ℝ => (z:ℂ)) 1 x := by
    simpa using (hasDerivAt_id' x).ofReal_comp
  have d := ((h.pow 2).mul ((h.sub_const 1).pow 2)).deriv
  change deriv (fun z : ℝ => (z:ℂ)^2*((z:ℂ)-1)^2) x = _
  refine d.trans ?_
  simp only [Pi.pow_apply]
  push_cast
  ring

theorem demo_second : deriv (deriv demo) 0 = 2 := by
  have h : HasDerivAt (fun z : ℝ => (z:ℂ)) 1 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).ofReal_comp
  have d := ((((h.pow 3).const_mul 4).sub ((h.pow 2).const_mul 6)).add (h.const_mul 2)).deriv
  rw [demo_deriv]
  refine d.trans ?_
  norm_num

variable (e : Catalog) (u : ℝ)

theorem two_terms_fail (hc : c ≠ 0) :
    Tendsto (fun K => ‖cut e 0 1 c u demo 2 K‖) atTop atTop := by
  have hz : Silent demo 0 2 := by
    intro j hj
    interval_cases j
    · simp [demo]
    · rw [iteratedDeriv_succ,iteratedDeriv_zero,demo_deriv]
      norm_num
  have h2 : height c demo 2 3 0 ≠ 0 := by
    rw [height_ne hz demo_smooth hc,iteratedDeriv_succ,iteratedDeriv_succ,iteratedDeriv_zero,
      demo_second]
    norm_num
  simp_rw [cut_eq e u demo_smooth hc]
  exact Shell.diverges e c u _ (obstruct demo_smooth hc e zero_ne_one (by decide : 2 < 3)
    (Or.inr h2))

theorem no_first_jet_rule (hc : c ≠ 0)
    (B : ℂ → ℂ → ℂ → ℂ → Finset Site → fixed e) :
    ¬ ∀ p : ℝ → ℂ, ContDiff ℝ ∞ p → ∃ v : fixed e,
      Tendsto (fun K => finite e 0 1 c u p K -
        B (p 0) (deriv p 0) (p 1) (deriv p 1) K) atTop (𝓝 v) := by
  intro works
  obtain ⟨v,hv⟩ := works demo demo_smooth
  obtain ⟨w,hw⟩ := works 0 contDiff_const
  have fin0 (K : Finset Site) : finite e 0 1 c u 0 K = 0 := by
    simp [finite,integrand]
  have both := hv.sub hw
  simp only [demo_deriv,fin0,Pi.zero_apply,deriv_zero] at both
  have hm : ¬ clean demo 0 := by
    intro he
    exact (by norm_num : (2:ℂ) ≠ 0) (demo_second.symm.trans he.2.2)
  have lim : Tendsto (finite e 0 1 c u demo) atTop (𝓝 (v-w)) := by
    simpa [demo,show (4:ℂ)-6+2=0 by norm_num] using both
  exact hm (((physical_iff e u demo_smooth hc zero_ne_one tendsto_id (v-w)).mp lim).1.1)

#print axioms demo_second
#print axioms two_terms_fail
#print axioms no_first_jet_rule

end Edge

end Window

end ADM.Quantum.HJ.TensorCubic
