import SplitClockTest

/-! # Trace escape for moving targets and arbitrary entangled clocks -/
noncomputable section
namespace ADM.Split.Clock
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open SplitWick.Grid SplitWick.Recovery
open scoped InnerProductSpace ComplexConjugate
variable {β κ : Type} {B : ℕ → Op β κ} {V : ℝ}
open Escape Hermite
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {K : ℕ → Type} [∀ j, NormedAddCommGroup (K j)] [∀ j, InnerProductSpace ℂ (K j)]
    {J : Poly β κ → H} {T : ∀ j, H →ₗ[ℂ] K j}

theorem marginal (hJ : Realizes J) (h : GaussianMoments B V)
    (hs : Energy.Symmetric B) (hp : 0 < V) (ht : ∀ j, Slices (T j))
    (hw : Ward J B T) (w : H) :
    Tendsto (fun j => ‖T j w‖) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨u,hu⟩ := hJ.dense.exists_dist_lt w (half_pos hε)
  rw [dist_eq_norm] at hu
  filter_upwards [(polynomial hJ h hs hp ht hw u).eventually
    (gt_mem_nhds (half_pos hε))] with j hj
  rw [Real.dist_eq,sub_zero,abs_norm]
  have h1 := ((ht j).contraction (w - J u)).trans_lt hu
  rw [map_sub] at h1
  exact (norm_le_norm_sub_add _ _).trans_lt ((add_lt_add h1 hj).trans_eq (add_halves ε))

theorem moving_marginal (hJ : Realizes J) (h : GaussianMoments B V)
    (hs : Energy.Symmetric B) (hp : 0 < V) (ht : ∀ j, Slices (T j))
    (hw : Ward J B T) {w : ℕ → H} {v : H} (hv : Tendsto w atTop (𝓝 v)) :
    Tendsto (fun j => ‖T j (w j)‖) atTop (𝓝 0) := by
  have h1 := (tendsto_iff_norm_sub_tendsto_zero.mp hv).add (marginal hJ h hs hp ht hw v)
  rw [add_zero] at h1
  refine squeeze_zero (fun j => norm_nonneg _) (fun j => ?_) h1
  have hh := (ht j).contraction (w j - v)
  rw [map_sub] at hh
  exact (norm_le_norm_sub_add _ _).trans (add_le_add_right hh _)

#print axioms marginal
#print axioms moving_marginal

end ADM.Split.Clock
