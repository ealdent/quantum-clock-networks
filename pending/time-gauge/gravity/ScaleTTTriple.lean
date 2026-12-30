import ScaleTTTripleFrame
import ScaleTTTripleJets
import ScaleTTTripleKernel

/-! # A nonzero three-particle creation matrix element from the exact chart cubic -/
noncomputable section
namespace ADM.Quantum.ScaleTT
open LatticeCharge (Site)
open LatticeChart Bargmann
open scoped ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 970000

variable {S : Finset Site} {s c r : ℝ} (b : Frame) (u : LatticeChart.Chart S s c)

/-- The kinetic term is even in the momentum. In the complex combination
of the two directions its sign is reversed, yielding the sum of the two cubics. -/
theorem Triple.polarized_kernel (h : Inside s u.t ((r,0,0) : Input S))
    {v w : Phase (Mode S)} {x p : Coord S}
    (hv : b.decode S v = (0,x,0)) (hw : b.decode S w = (0,0,p)) :
    Triple.dir v w (Triple.dir v w (Triple.dir v w (kernel b u))) (origin r) =
      -6 * (↑(Real.exp r * (LatticeReduced.kineticCubic (field x)
        (LatticeReduced.dual r (field p)) + LatticeReduced.curvatureCubic (field x))) : ℂ) := by
  have hf : ContDiffAt ℝ 3 (kernel b u) (origin r) := by
    simpa using contDiffAt_infty.mp (kernel_origin_smooth b u h) 3
  have hplus : b.decode S (v + w) = (0,x,p) := by
    rw [map_add,hv,hw]
    simp [Prod.mk_add_mk]
  have hminus : b.decode S (v - w) = (0,x,-p) := by
    rw [map_sub,hv,hw]
    simp [Prod.mk_sub_mk]
  rw [Triple.polarize v w hf]
  unfold Triple.diagonal
  rw [kernel_third_ray b u h hv,kernel_third_ray b u h hplus,
    kernel_third_ray b u h hminus,kernel_third_ray b u h hw,
    field_zero,Triple.cubic_metric,Triple.cubic_momentum,Triple.cubic_neg,LatticeReduced.cubic]
  push_cast
  ring

/-- Exact weighted sum of all ordered vacuum-to-three-mode matrix elements,
including those with repeated modes. -/
theorem triple_matrix_contraction (h : Inside s u.t ((r,0,0) : Input S))
    (x p : Coord S) (hp : ∀ i j, p i j = b.width i.val ^ 2 * x i j) :
    Triple.contraction (b.metricDirection x) (fun μ => matrix b u r μ 0) =
      -(3/4 : ℂ) * ↑(Real.exp r * (LatticeReduced.kineticCubic (field x)
        (LatticeReduced.dual r (field p)) + LatticeReduced.curvatureCubic (field x))) := by
  have he := Triple.polarized_kernel b u h
    (b.decode_metricDirection x) (b.decode_I_metricDirection x p hp)
  rw [Triple.dir_cube_eq_contraction _ (kernel_origin_smooth b u h)] at he
  apply mul_left_cancel₀ (by norm_num : (8:ℂ) ≠ 0)
  unfold matrix
  rw [he]
  ring

/-- A nonzero signed cubic on any one metric direction detects a nonzero
normalized three-particle matrix element out of the vacuum. -/
theorem exists_triple_matrix_ne_zero (h : Inside s u.t ((r,0,0) : Input S))
    (x p : Coord S) (hp : ∀ i j, p i j = b.width i.val ^ 2 * x i j)
    (hc : LatticeReduced.kineticCubic (field x) (LatticeReduced.dual r (field p)) +
      LatticeReduced.curvatureCubic (field x) ≠ 0) :
    ∃ μ : Occ S, μ.card = 3 ∧ matrix b u r μ 0 ≠ 0 := by
  have hn : Triple.contraction (b.metricDirection x) (fun μ => matrix b u r μ 0) ≠ 0 := by
    rw [triple_matrix_contraction b u h x p hp]
    exact mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr (mul_ne_zero (Real.exp_pos r).ne' hc))
  unfold Triple.contraction at hn
  obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  obtain ⟨j,_,hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
  obtain ⟨k,_,hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
  exact ⟨↑[i,j,k],by simp,right_ne_zero_of_mul hk⟩

#print axioms Triple.polarized_kernel
#print axioms triple_matrix_contraction
#print axioms exists_triple_matrix_ne_zero
end ADM.Quantum.ScaleTT
