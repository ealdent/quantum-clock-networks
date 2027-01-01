import DeSitterFlowFock

/-! # Strong continuity without a mode cutoff

The individual squeeze costs give a summable local majorant for the
vacuum deficits. The highly oscillatory rotation needs no bound on its
frequency in operator norm. -/
noncomputable section
namespace ADM.Quantum.HJ.Flow.DeSitter
open ADM.Gowdy.UV (Step)
open Real Filter
open scoped Topology
set_option maxHeartbeats 920000
set_option synthInstance.maxHeartbeats 220000

open ADM.Gowdy
variable (e : Enumeration) (c : ℝ)

theorem plane_continuous (i : ℕ) (x : Weyl.H) :
    Continuous (fun t => plane e c t i x) := by
  have h : Continuous (eta c) :=
    continuous_iff_continuousAt.mpr fun t => (eta_deriv c t).continuousAt
  have g : Continuous (u c (waveNumber e i)) :=
    continuous_iff_continuousAt.mpr fun t => (u_deriv c _ t).continuousAt
  apply continuous_iff_continuousAt.mpr
  intro t
  refine Weyl.U_tendsto (m := fun v => column e c v i) (fun v => column_det e c v i)
    (column_det e c t i) ?_ ?_ ?_ ?_ x
  all_goals
    apply Continuous.tendsto
    simp only [column,frame,comp,rot,shear]
    fun_prop

theorem cost_continuous : Continuous (cost c) := by
  have h : Continuous (size c) :=
    continuous_iff_continuousAt.mpr fun t => (size_deriv c t).continuousAt
  unfold cost scale
  fun_prop

theorem tail_bound (t : ℝ) :
    ∃ D : ℕ → ℝ, Summable D ∧
      ∀ᶠ v in 𝓝 t, ∀ i, Product.deficit Position.h (plane e c v) i ≤ D i := by
  have a := e.summable_iff.mpr fourth_sum
  refine ⟨_,a.mul_left ((cost c t + 1)^2 / 4),?_⟩
  filter_upwards [(cost_continuous c).continuousAt.eventually
    (gt_mem_nhds (by linarith : cost c t < cost c t + 1))] with v hv
  intro i
  rw [Product.deficit,Product.overlap,plane,Fock.overlap_eq,Complex.ofReal_re]
  refine (Weyl.weight_deficit _ (column_det e c v i)).trans ?_
  rw [column,frame_beta_corrected c v (number_pos e i)]
  have z : 0 ≤ cost c v := by unfold cost; positivity
  change cost c v < cost c t + 1 at hv
  change (cost c v / waveNumber e i ^ 2)^2 / 4 ≤
    (cost c t + 1)^2 / 4 * (1 / waveNumber e i ^ 4)
  rw [div_pow,← pow_mul,show 2*2=4 from rfl]
  calc
    _ = cost c v ^ 2 / 4 * (1 / waveNumber e i ^ 4) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ z hv.le _) (by norm_num)) (by positivity)

theorem prepare_continuous (x : Sector) : Continuous (fun t => prepare e c t x) :=
  Product.implement_continuous Position.h (plane e c) (allowed e c)
    (plane_continuous e c) (tail_bound e c) x

theorem vacuum_continuous : Continuous (vacuum e c) :=
  prepare_continuous e c Fock.vacuumKet

theorem evolution_continuous :
    Continuous (fun z : ℝ × ℝ × Sector => evolution e c z.1 z.2.1 z.2.2) :=
  Product.between_joint (prepare e c) (prepare_continuous e c)

#print axioms plane_continuous
#print axioms tail_bound
#print axioms prepare_continuous
#print axioms vacuum_continuous
#print axioms evolution_continuous

end ADM.Quantum.HJ.Flow.DeSitter
