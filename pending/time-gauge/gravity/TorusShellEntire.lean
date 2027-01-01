import TorusShellRadial

/-! # Translation by the Bargmann exponential on compact disks -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Shell
open Filter MeasureTheory Set
open scoped Topology Real BigOperators ComplexConjugate InnerProductSpace ENNReal
open LatticeCharge (Site)
open TorusQuantum (Mode Occ)
open TorusSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1150000

variable {S : Finset Site}


open Polynomial

def displaced (P : Polynomial ℂ) (c z : ℂ) := Complex.exp (-conj c*z) * P.eval (z+c)

private def trunc (P : Polynomial ℂ) (c : ℂ) (n : ℕ) : Polynomial ℂ :=
  (∑ i ∈ Finset.range n, C ((i.factorial:ℂ)⁻¹) * (C (-conj c) * X)^i) * P.comp (X+C c)

private theorem trunc_eval (P : Polynomial ℂ) (c z : ℂ) (n : ℕ) :
    (trunc P c n).eval z =
      (∑ i ∈ Finset.range n, (-conj c*z)^i / (i.factorial:ℂ)) * P.eval (z+c) := by
  simp only [trunc,eval_mul,eval_finset_sum,eval_C,eval_pow,eval_X,eval_comp,eval_add,
    div_eq_mul_inv,mul_comm (_:ℂ)⁻¹]

private theorem trunc_bound (P : Polynomial ℂ) (c z : ℂ) (n : ℕ) :
    ‖(trunc P c n).eval z‖ ≤ Real.exp ‖-conj c*z‖ * ‖P.eval (z+c)‖ := by
  rw [trunc_eval,norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_div,norm_pow,Complex.norm_natCast]
  rw [Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div]
  exact (NormedSpace.expSeries_div_summable ℝ _).sum_le_tsum _ (by intros; positivity)

private theorem trunc_limit (P : Polynomial ℂ) (c z : ℂ) :
    Tendsto (fun n => (trunc P c n).eval z) atTop (𝓝 (displaced P c z)) := by
  simp_rw [trunc_eval]
  rw [displaced,Complex.exp_eq_exp_ℂ,NormedSpace.exp_eq_tsum_div]
  exact (NormedSpace.expSeries_div_summable ℂ _).hasSum.tendsto_sum_nat.mul_const _

private theorem trunc_mass (P : Polynomial ℂ) (c : ℂ) (r : ℝ) :
    Tendsto (fun n => mass (fun z => (trunc P c n).eval z) r) atTop
      (𝓝 (mass (displaced P c) r)) := by
  have hp : Continuous (fun z => P.eval (z+c)) := P.continuous.comp (continuous_id.add continuous_const)
  unfold mass
  refine tendsto_integral_of_dominated_convergence
    (fun z : ℂ => (Real.exp ‖-conj c*z‖ * ‖P.eval (z+c)‖)^2)
    (fun n => (((trunc P c n).continuous.norm.pow 2)).aestronglyMeasurable)
    (on_disk (by fun_prop) _) (fun n => ae_of_all _ fun z => ?_)
    (ae_of_all _ fun z => (trunc_limit P c z).norm.pow 2)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (trunc_bound P c z n) 2

theorem displaced_order (P : Polynomial ℂ) (c : ℂ)
    {r R : ℝ} (hr : 0 ≤ r) (hrR : r ≤ R) :
    mass (displaced P c) r * plane.real (disk R) ≤
    mass (displaced P c) R * plane.real (disk r) :=
  le_of_tendsto_of_tendsto ((trunc_mass P c r).mul_const _)
    ((trunc_mass P c R).mul_const _) (Eventually.of_forall fun n => poly_order (trunc P c n) hr hrR)

#print axioms displaced_order

end ADM.Quantum.AntiWick.Infinite.Shell
