import Mathlib.LinearAlgebra.Matrix.PosDef

/-! # A dimension-free paired determinant estimate -/
noncomputable section
namespace ADM.MovingGauge
open Filter
open scoped Topology InnerProductSpace Matrix
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 180000
open Matrix Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Squared Hilbert-Schmidt norm, with the column index first. -/
def hs (A : Matrix ι ι ℝ) : ℝ := ∑ i, ∑ j, A j i ^ 2

omit [DecidableEq ι] in
theorem hs_trace (A : Matrix ι ι ℝ) : hs A = (Aᵀ * A).trace := by
  simp [hs,Matrix.trace,Matrix.mul_apply,sq]

private theorem hs_change (A U : Matrix ι ι ℝ) (hU : U * Uᵀ = 1) :
    hs (Uᵀ * A * U) = hs A := by
  rw [hs_trace,hs_trace,transpose_mul,transpose_mul,transpose_transpose]
  rw [trace_mul_comm]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc U Uᵀ,hU,Matrix.one_mul,← Matrix.mul_assoc A Aᵀ U,← Matrix.mul_assoc Uᵀ _ U,trace_mul_cycle,hU,
    Matrix.one_mul,trace_mul_comm]

omit [Fintype ι] in
private theorem prod_lb (a : ι → ℝ) (h0 : ∀ i, 0 ≤ a i) (h1 : ∀ i, a i ≤ 1)
    (s : Finset ι) : 1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi,prod_insert hi]
    have h := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (h1 i))
    have t := mul_nonneg (h0 i) (sum_nonneg (s:=s) (fun j _ => h0 j))
    linarith

private theorem det_lb (A : Matrix ι ι ℝ) (ha : hs A ≤ 1)
    (v : ι → ℝ) (hg : (1 - A*A)ᵀ * (1 - A*A) = diagonal v) :
    1 - hs A ≤ |(1 - A*A).det| := by
  let d (i : ι) := ∑ j, (A i j^2 + A j i^2)/2
  have d0 (i : ι) : 0 ≤ d i := sum_nonneg fun _ _ => by positivity
  have ds : ∑ i, d i = hs A := by
    unfold hs d
    simp_rw [← Finset.sum_div,Finset.sum_add_distrib]
    rw [Finset.sum_comm (f:=fun i j => A i j ^ 2)]
    ring
  have d1 (i : ι) : d i ≤ 1 :=
    (single_le_sum (f:=d) (fun j _ => d0 j) (mem_univ i)).trans (ds.le.trans ha)
  have hv (i : ι) : (1-d i)^2 ≤ v i := by
    have ht : 1-d i ≤ (1 - A*A) i i := by
      rw [Matrix.sub_apply,Matrix.one_apply,if_pos rfl,Matrix.mul_apply]
      exact sub_le_sub_left (sum_le_sum fun j _ => by nlinarith [sq_nonneg (A i j - A j i)]) 1
    have hc : ∑ j, (1 - A*A) j i ^ 2 = v i := by
      have he := congrArg (fun M : Matrix ι ι ℝ => M i i) hg
      dsimp only at he
      rw [Matrix.mul_apply, Matrix.diagonal_apply_eq] at he
      simpa only [Matrix.transpose_apply,sq] using he
    refine (pow_le_pow_left₀ (sub_nonneg.mpr (d1 i)) ht _).trans ?_
    rw [← hc]
    exact single_le_sum (f:=fun j => (1 - A*A) j i ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)
  have hd := prod_le_prod (s:=univ) (fun i _ => sq_nonneg (1-d i)) (fun i _ => hv i)
  rw [Finset.prod_pow,← (show (diagonal v).det = ∏ i, v i from Matrix.det_diagonal),← hg,Matrix.det_mul,Matrix.det_transpose,← sq] at hd
  rw [← ds]
  apply (prod_lb d d0 d1 univ).trans
  exact le_trans (le_abs_self _) (sq_le_sq.mp hd)

/-- No bound on the trace and no symmetry of A are required. -/
theorem paired_det (A : Matrix ι ι ℝ) :
    1 - hs A ≤ |(1+A).det| * |(1-A).det| := by
  by_cases ha : hs A ≤ 1
  swap
  · exact (sub_nonpos.mpr (le_of_not_ge ha)).trans (by positivity)
  let B := 1-A*A
  have hg : (Bᵀ * B).IsHermitian := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using isHermitian_transpose_mul_self B
  let U : Matrix ι ι ℝ := hg.eigenvectorUnitary
  have hu : Uᵀ * U = 1 := by
    simpa only [U,Matrix.star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial] using
      unitary.coe_star_mul_self hg.eigenvectorUnitary
  have hu' : U * Uᵀ = 1 := mul_eq_one_comm.mp hu
  have hx : 1 - (Uᵀ * A * U) * (Uᵀ * A * U) = Uᵀ * B * U := by
    unfold B
    rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,hu]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U Uᵀ,hu',Matrix.one_mul]
  have he : (1 - (Uᵀ * A * U) * (Uᵀ * A * U))ᵀ * (1 - (Uᵀ * A * U) * (Uᵀ * A * U)) =
      diagonal (RCLike.ofReal ∘ hg.eigenvalues : ι → ℝ) := by
    rw [hx,transpose_mul,transpose_mul,transpose_transpose,← hg.star_mul_self_mul_eq_diagonal,
      Matrix.star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial]
    change Uᵀ * (Bᵀ * U) * (Uᵀ * B * U) = Uᵀ * (Bᵀ * B) * U
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U Uᵀ,hu',Matrix.one_mul]
  have h := det_lb _ ((hs_change A U hu').le.trans ha) _ he
  rw [hs_change A U hu',hx,Matrix.det_mul,Matrix.det_mul,mul_comm _ U.det,← mul_assoc,
    ← Matrix.det_mul,hu',Matrix.det_one,one_mul] at h
  rw [← abs_mul,← Matrix.det_mul,show (1+A)*(1-A) = B by unfold B; noncomm_ring]
  exact h

#print axioms hs_trace
#print axioms paired_det
end ADM.MovingGauge
