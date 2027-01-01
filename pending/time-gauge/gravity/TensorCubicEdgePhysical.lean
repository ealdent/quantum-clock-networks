import TensorCubicEdgeThreshold

/-! # The sharp criterion and three local corrections on physical vacuum vectors -/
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

def clean (f : ℝ → ℂ) (r : ℝ) := f r = 0 ∧ deriv f r = 0 ∧ deriv (deriv f) r = 0

variable (e : Catalog) (u : ℝ)

theorem physical_iff (hf : ContDiff ℝ ∞ f) (hc : c ≠ 0) (hst : s ≠ t)
    {X : Type} {L : Filter X} [L.NeBot] {K : X → Finset Site} (hK : Tendsto K L atTop)
    (v : fixed e) :
    Tendsto (fun i => finite e s t c u f (K i)) L (𝓝 v) ↔
      (clean f s ∧ clean f t) ∧ v = pulse e s t c u f := by
  simp_rw [continuous_sum e u hf.continuous hc]
  rw [Collinear.sum_limit_iff e c u hK,iff_jets hf hc e hst]
  rfl

theorem physical_escape (hf : ContDiff ℝ ∞ f) (hc : c ≠ 0) (hst : s ≠ t)
    (he : ¬ (clean f s ∧ clean f t)) :
    Tendsto (fun K => ‖finite e s t c u f K‖) atTop atTop := by
  simp_rw [continuous_sum e u hf.continuous hc]
  exact Shell.diverges e c u _ (fun h => he ((iff_jets hf hc e hst).mp h))

def dressing (e : Catalog) (c u : ℝ) (f : ℝ → ℂ) (n : ℕ) (r : ℝ) (K : Finset Site) :=
  ∑ g ∈ Collinear.cutoff e K, Burst.term e c u (fun v => localTerm c f n v.val r) g

def cut (e : Catalog) (s t c u : ℝ) (f : ℝ → ℂ) (n : ℕ) (K : Finset Site) :=
  finite e s t c u f K - (dressing e c u f n t K - dressing e c u f n s K)

def result (e : Catalog) (s t c u : ℝ) (f : ℝ → ℂ) :=
  Burst.synth e c u (terms e s t c f 3)

theorem cut_eq (hf : ContDiff ℝ ∞ f) (hc : c ≠ 0) (s t : ℝ) (n : ℕ) (K : Finset Site) :
    cut e s t c u f n K = ∑ g ∈ Collinear.cutoff e K, Burst.term e c u (terms e s t c f n) g := by
  rw [cut,continuous_sum e u hf.continuous hc,dressing,dressing,
    ← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro g _
  simp only [Burst.term,data,terms,← correct hf hc s t n,sub_smul]

theorem limit (hf : ContDiff ℝ ∞ f) (hc : c ≠ 0) (s t : ℝ) :
    Tendsto (cut e s t c u f 3) atTop (𝓝 (result e s t c u f)) := by
  rw [show cut e s t c u f 3 = _ from funext (cut_eq e u hf hc s t 3)]
  exact (Burst.hasSum e c u _ (summable hf hc e s t)).comp (Collinear.cutoff_tendsto e)

theorem agrees (hf : ContDiff ℝ ∞ f) (hc : c ≠ 0) (hs : clean f s) (ht : clean f t) :
    result e s t c u f = pulse e s t c u f := by
  have h : terms e s t c f 3 = data e s t c f := by
    funext g
    exact (unchanged hf hc (silent_three.mpr hs) (silent_three.mpr ht) g.val).symm
  rw [result,pulse,h]

#print axioms physical_iff
#print axioms physical_escape
#print axioms limit
#print axioms agrees

end Edge

end Window

end ADM.Quantum.HJ.TensorCubic
