import TensorCubicPulse

/-! # Convergence of individual amplitudes can force unbounded physical norm -/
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

variable (e : Catalog)

/-- The lower bound uses only the tested components. An orthogonal
contribution, including a scalar vacuum counterterm, cannot help. -/
theorem escape (u : ℝ) (hc : c ≠ 0) (hst : t ≠ s) {X : Type} {L : Filter X}
    (ψ : X → fixed e) (hl : ∀ g : Triad, Tendsto (fun n => ⟪g.excited e c u,ψ n⟫_ℂ)
      L (𝓝 (∫ r in s..t, sourceRate g e c r))) :
    Tendsto (fun n => ‖ψ n‖) L atTop := by
  let b (j : ℕ) := ‖∫ r in s..t, sourceRate (family j) e c r‖^2
  have hn : ¬ Summable b := by
    intro h
    apply different base hc lower_pos family_cost hst
    refine h.congr fun i => ?_
    unfold b
    rw [integrated e _ hc,family_freq]
  apply tendsto_atTop.mpr
  intro M
  have ex : ∃ A : Finset ℕ, M^2 < ∑ i ∈ A, b i := by
    by_contra! h
    exact hn (summable_of_sum_le (fun i => sq_nonneg _) h)
  obtain ⟨A,hA⟩ := ex
  have ht : Tendsto (fun n => ∑ i ∈ A, ‖⟪(family i).excited e c u,ψ n⟫_ℂ‖^2)
      L (𝓝 (∑ i ∈ A, b i)) :=
    tendsto_finset_sum A fun i _ => (hl (family i)).norm.pow 2
  filter_upwards [ht.eventually (lt_mem_nhds hA)] with n h
  have he := (Triad.orthonormal e c u family family_distinct).sum_inner_products_le
    (s:=A) (ψ n)
  exact le_of_sq_le_sq (h.le.trans he) (norm_nonneg _)

open MeasureTheory

theorem remove_edges {a : ℕ → ℝ → ℂ} (hst : s < t)
    (ha : ∀ n, Continuous (a n)) (hn : ∀ n r, ‖a n r‖ ≤ 1)
    (hl : ∀ r ∈ Ioo s t, Tendsto (fun n => a n r) atTop (𝓝 1)) (hf : Continuous f) :
    Tendsto (fun n => ∫ r in s..t, a n r * f r) atTop (𝓝 (∫ r in s..t, f r)) := by
  simp_rw [intervalIntegral.integral_of_le hst.le,← setIntegral_congr_set Ioo_ae_eq_Ioc]
  apply tendsto_integral_of_dominated_convergence (fun r => ‖f r‖)
  · exact fun n => ((ha n).mul hf).aestronglyMeasurable
  · exact (hf.norm.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  · intro n
    exact Eventually.of_forall fun r => by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hn n r)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    simpa only [one_mul] using (hl r hr).mul_const (f r)

theorem unbounded (u : ℝ) (hc : c ≠ 0) {a : ℕ → ℝ → ℂ} (hst : s < t)
    (ha : ∀ n, Bump s t (a n)) (hn : ∀ n r, ‖a n r‖ ≤ 1)
    (hl : ∀ r ∈ Ioo s t, Tendsto (fun n => a n r) atTop (𝓝 1)) :
    Tendsto (fun n => ‖pulse e s t c u (a n)‖) atTop atTop := by
  apply escape e u hc hst.ne'
  intro g
  simp_rw [fun n => Bump.read e u (ha n) hc g]
  exact remove_edges hst (fun n => (ha n).regular.continuous) hn hl (rate_continuous e g hc)

#print axioms escape
#print axioms unbounded

end Window

end ADM.Quantum.HJ.TensorCubic
