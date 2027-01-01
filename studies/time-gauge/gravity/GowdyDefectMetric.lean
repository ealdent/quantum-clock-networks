import GowdyDefectLimit
import GowdyDefectRicci

/-! # Locally uniform convergence of the metrics and inverse metrics -/
noncomputable section
namespace ADM.Gowdy.Defect
open Filter Set
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 215000
set_option synthInstance.maxSize 2250
set_option maxHeartbeats 1250000
set_option maxRecDepth 2300


variable (A : ℝ) {z : Point}

theorem diagonal_limit (hz : 0 < z.1) (i : Four) :
    Tendsto (fun x : Sample => diagonalData (phi A x.1) (gamma A x.1) i x.2)
      (near z) (𝓝 (diagonalData (low A).q (effective A) i z)) := by
  have hp := phi_limit A hz
  have hg := gamma_limit A hz
  fin_cases i
  · exact (hg.sub hp).rexp.neg
  · exact (hg.sub hp).rexp
  · exact ((at_time z).pow 2).mul hp.neg.rexp
  exact hp.rexp

theorem diagonal_cont (hz : 0 < z.1) (i : Four) :
    ContinuousAt (diagonalData (low A).q (effective A) i) z := by
  have hp := ((low A).smooth z hz).1.continuousAt
  have hg := ((effective_smooth A).at_point z hz).continuousAt
  fin_cases i
  · exact (hg.sub hp).rexp.neg
  · exact (hg.sub hp).rexp
  · exact (continuousAt_fst.pow 2).mul hp.neg.rexp
  exact hp.rexp

theorem nondegenerate (hz : 0 < z.1) (i : Four) :
    diagonalData (low A).q (effective A) i z ≠ 0 := by
  fin_cases i <;> simp [diagonalData,base,fiberY,fiberZ,hz.ne']

theorem local_of_joint {f : ℕ → Field} {g : Field}
    (hg : ∀ z : Point, 0 < z.1 → ContinuousAt g z)
    (h : ∀ z : Point, 0 < z.1 → Tendsto (fun x : Sample => f x.1 x.2) (near z) (𝓝 (g z))) :
    TendstoLocallyUniformlyOn f g atTop halfPlane := by
  rw [halfPlane_open.tendstoLocallyUniformlyOn_iff_forall_tendsto]
  exact fun z hz => ((((hg z hz).tendsto.comp (at_point z)).prodMk_nhds
    (h z hz))).mono_right (nhds_le_uniformity _)

theorem phi_uniform :
    TendstoLocallyUniformlyOn (phi A) (low A).q atTop halfPlane :=
  local_of_joint (fun _ hz => ((low A).smooth _ hz).1.continuousAt) (fun _ => phi_limit A)

theorem gamma_uniform :
    TendstoLocallyUniformlyOn (gamma A) (effective A) atTop halfPlane :=
  local_of_joint (fun _ hz => ((effective_smooth A).at_point _ hz).continuousAt)
    (fun _ => gamma_limit A)

theorem metric_uniform (i j : Four) :
    TendstoLocallyUniformlyOn (fun n => metric (phi A n) (gamma A n) i j)
      (metric (low A).q (effective A) i j) atTop halfPlane := by
  by_cases he : i = j
  · simp only [metric,diagonal,he,if_true]
    exact local_of_joint (fun _ hz => diagonal_cont A hz _) (fun _ hz => diagonal_limit A hz _)
  simp only [metric,diagonal,if_neg he]
  exact local_of_joint (fun _ _ => continuousAt_const) (fun _ _ => tendsto_const_nhds)

theorem inverse_uniform (i j : Four) :
    TendstoLocallyUniformlyOn (fun n => inverse (phi A n) (gamma A n) i j)
      (inverse (low A).q (effective A) i j) atTop halfPlane := by
  by_cases he : i = j
  · simp only [inverse,diagonal,he,if_true]
    exact local_of_joint
      (fun _ hz => (diagonal_cont A hz j).inv₀ (nondegenerate A hz j))
      (fun _ hz => (diagonal_limit A hz j).inv₀ (nondegenerate A hz j))
  simp only [inverse,diagonal,if_neg he]
  exact local_of_joint (fun _ _ => continuousAt_const) (fun _ _ => tendsto_const_nhds)

theorem positive_ricci (ha : A ≠ 0) (hz : 0 < z.1) :
    0 < Ric (low A).q (effective A) 0 0 z := by
  rw [effective_ricci _ _ hz]
  simp only [beam,Matrix.cons_val_zero,mul_one,J]
  positivity

theorem not_vacuum (ha : A ≠ 0) : ¬ Vacuum (low A).q (effective A) := fun h =>
  (positive_ricci A ha (z:=(1,0)) zero_lt_one).ne' (h (1,0) zero_lt_one 0 0)

#print axioms metric_uniform
#print axioms inverse_uniform
#print axioms not_vacuum

end ADM.Gowdy.Defect
