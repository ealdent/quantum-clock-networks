import TensorCubicEdgePhysical

/-! # Additive composition at a shared slice and the obstruction to a bare history -/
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

variable (e : Catalog) (u : ℝ)

theorem finite_join (hf : Continuous f) (hc : c ≠ 0) (s r t : ℝ) (K : Finset Site) :
    finite e s r c u f K + finite e r t c u f K = finite e s t c u f K := by
  have h : Continuous (integrand e c u f K) := by
    simp_rw [show integrand e c u f K = _ from funext (integrand_eq e u c f K)]
    exact continuous_finset_sum _ fun g _ => part_continuous e u hf hc g
  exact intervalIntegral.integral_add_adjacent_intervals
    (h.intervalIntegrable s r) (h.intervalIntegrable r t)

theorem cut_join (hf : Continuous f) (hc : c ≠ 0)
    (s r t : ℝ) (n : ℕ) (K : Finset Site) :
    cut e s r c u f n K + cut e r t c u f n K = cut e s t c u f n K := by
  unfold cut
  rw [← finite_join e u hf hc s r t K]
  abel

theorem join (hf : ContDiff ℝ ∞ f) (hc : c ≠ 0) (s r t : ℝ) :
    result e s r c u f + result e r t c u f = result e s t c u f := by
  refine tendsto_nhds_unique ((limit e u hf hc s r).add (limit e u hf hc r t)) ?_
  exact (limit e u hf hc s t).congr' (Eventually.of_forall fun K =>
    (cut_join e u hf.continuous hc s r t 3 K).symm)

theorem transport (hf : ContDiff ℝ ∞ f) (hc : c ≠ 0) (v s t : ℝ) :
    evolution e c u v (result e s t c u f) = result e s t c v f :=
  Burst.evolves e c u v _ (summable hf hc e s t)

theorem cocycle (hf : ContDiff ℝ ∞ f) (hc : c ≠ 0) (s r t : ℝ) :
    evolution e c r t (result e s r c r f) + result e r t c t f = result e s t c t f := by
  rw [transport e r hf hc,join e t hf hc]

theorem no_split (hf : ContDiff ℝ ∞ f) (hc : c ≠ 0) (hr : r ∈ Ioo s t)
    (hn : ¬ clean f r) :
    Tendsto (fun K => ‖finite e s r c u f K‖) atTop atTop ∧
    Tendsto (fun K => ‖finite e r t c u f K‖) atTop atTop :=
  ⟨physical_escape e u hf hc hr.1.ne (fun h => hn h.2),
    physical_escape e u hf hc hr.2.ne (fun h => hn h.1)⟩

theorem no_bare_history (hf : ContDiff ℝ ∞ f) (hc : c ≠ 0)
    (ha : ∃ r ∈ Ioo s t, f r ≠ 0) :
    ¬ ∀ r ∈ Ioo s t, ∃ y, Tendsto (finite e s r c u f) atTop (𝓝 y) := by
  obtain ⟨r,hr,h⟩ := ha
  intro hlim
  obtain ⟨y,hy⟩ := hlim r hr
  exact h (((physical_iff e u hf hc hr.1.ne tendsto_id y).mp hy).1.2.1)

#print axioms finite_join
#print axioms cocycle
#print axioms no_split
#print axioms no_bare_history

end Edge

end Window

end ADM.Quantum.HJ.TensorCubic
