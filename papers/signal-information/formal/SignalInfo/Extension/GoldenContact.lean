import SignalInfo.Extension.GoldenEquality
import SignalInfo.Extension.Tangent

noncomputable section
namespace SignalRead.Extension
open SignalRead.GMT Filter Topology
open SignalInfo Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {E : Type} [Fintype E] [DecidableEq E]

/-- Equality in the unweighted Gibbs bound. Work directly with the two
spectral resolutions. A nonzero change-of-basis coefficient forces the
corresponding eigenvalues to match after exponentiation. -/
theorem goldenContact {X H : CMat E} (x : X.PosSemidef) (t : X.trace = 1)
    (h : H.IsHermitian) (z : Z H = 1)
    (e : vNEntropy x.isHermitian + (X * H).trace.re = 0) : X = exp ℝ H := by
  let U := x.isHermitian.eigenvectorUnitary
  let V := h.eigenvectorUnitary
  let W : Frame E := star V * U
  let p := x.isHermitian.eigenvalues
  let k := h.eigenvalues
  let u (i j : E) := ‖W.val j i‖^2 * (p i * k j - p i * Real.log (p i))
  let v (i j : E) := ‖W.val j i‖^2 * (Real.exp (k j) - p i)
  have pu (i j : E) :
      p i * k j - p i * Real.log (p i) ≤ Real.exp (k j) - p i ∧
      (p i * k j - p i * Real.log (p i) = Real.exp (k j) - p i → p i = Real.exp (k j)) := by
    simpa [rel,p] using tangentTight (k := k j) (x.eigenvalues_nonneg i)
      (zero_le_one : (0:ℝ) ≤ 1) (by simp)
  have uv (i j : E) : u i j ≤ v i j := mul_le_mul_of_nonneg_left (pu i j).1 (sq_nonneg _)
  have su : ∑ i, ∑ j, u i j = 0 := by
    rw [tilt x.isHermitian h,vNEntropy] at e
    change -(∑ i, p i * Real.log (p i)) + (∑ j, row W.val p j * k j) = 0 at e
    simp only [u,mul_sub,sum_sub_distrib,columns W (fun i => p i * Real.log (p i))]
    rw [sum_comm]
    simp only [row,Finset.sum_mul,mul_assoc] at e
    linarith only [e]
  have sv : ∑ i, ∑ j, v i j = 0 := by
    have s : ∑ j, Real.exp (k j) = 1 := by
      rw [Z,show exp ℝ H = inBasis V (fun j => Real.exp (k j)) from exp_spec h,
        traceBasis,Complex.ofReal_re] at z
      exact z
    have b : ∑ i, p i = 1 := spectrum_sum _ t
    simp only [v,mul_sub,sum_sub_distrib,rows W (fun j => Real.exp (k j)),columns W p,s,b,sub_self]
  have m : W.val * D p = D (fun j => Real.exp (k j)) * W.val := by
    ext j i
    rw [D,D,mul_diagonal,diagonal_mul]
    by_cases zero : W.val j i = 0
    · simp [zero]
    have a := (sum_eq_sum_iff_of_le (s := univ) (fun i _ => sum_le_sum
      (fun j _ => uv i j))).mp (su.trans sv.symm) i (mem_univ i)
    have b := (sum_eq_sum_iff_of_le (fun j _ => uv i j)).mp a j (mem_univ j)
    rw [(pu i j).2 (mul_left_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr zero)) b),mul_comm]
  change V.valᴴ * U.val * D p = D _ * (V.valᴴ * U.val) at m
  have r := congrArg (fun A => V.val * A * U.valᴴ) m
  rw [spec x.isHermitian,exp_spec h]
  simpa only [U,V,p,k,Matrix.mul_assoc,← Matrix.mul_assoc V.val V.valᴴ,right,Matrix.one_mul,
    Matrix.mul_one] using r

end SignalRead.Extension
