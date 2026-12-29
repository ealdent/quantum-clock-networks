import SignalInfo.Extension.Squares

noncomputable section
namespace SignalRead.Extension
open SignalRead.GMT Filter Topology
open SignalInfo SignalLab Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {n : ℕ} {E : Type} [Fintype E] [DecidableEq E]

theorem measuredTight (U V : Frame E) {x y r : E → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, 0 ≤ y j)
    (s : ∀ j, y j = 0 → row U.val x j = 0)
    (p : ∀ k, 0 < r k)
    (ratio : ∀ k, row (V.valᴴ * U.val) x k = row V.valᴴ y k * r k)
    (eq : (∑ k, rel (row (V.valᴴ * U.val) x k) (row V.valᴴ y k)) =
      (∑ i, x i * Real.log (x i)) - ∑ j, row U.val x j * Real.log (y j)) :
    inBasis U x = D y * inBasis V r := by
  let W : Frame E := star V * U
  have e : V.val * W.val = U.val := by
    change V.val * (V.valᴴ * U.val) = U.val
    rw [← Matrix.mul_assoc,right,Matrix.one_mul]
  have rhs : (∑ a : E × E, ‖U.val a.2 a.1‖^2 * rel (x a.1) (y a.2)) =
      (∑ i, x i * Real.log (x i)) - ∑ j, row U.val x j * Real.log (y j) := by
    rw [Fintype.sum_prod_type]
    have a (i j : E) : ‖U.val j i‖^2 * rel (x i) (y j) =
        ‖U.val j i‖^2 * (x i * Real.log (x i)) -
        (‖U.val j i‖^2 * x i) * Real.log (y j) := by unfold rel; ring
    simp only [a,sum_sub_distrib,columns U (fun i => x i * Real.log (x i))]
    congr 1
    rw [sum_comm]
    simp only [row,Finset.sum_mul]
  have h := compareTight (fun r : E × E => x r.1) (fun r => y r.2)
    (fun r => ‖U.val r.2 r.1‖^2) (row W.val x) (row V.valᴴ y)
    (fun r => hx r.1) (fun r => hy r.2) (by
      rintro ⟨i,j⟩ hj
      by_cases a : x i = 0
      · simp [a]
      · simp [row_zero hx (s j hj) a])
    (row_ge _ hx) (row_ge _ hy) (support U V hx hy s)
    (by rw [Fintype.sum_prod_type,columns,row_total])
    (by rw [Fintype.sum_prod_type,rows];exact (row_total (star V) _).symm)
    (by
      intro t ht
      rw [Fintype.sum_prod_type,← e]
      exact quadratic V W hx hy t ht) (eq.trans rhs.symm)
  have d : D (fun i => r i - 1) = D r - 1 := by
    ext i j
    by_cases a : i = j <;> simp [D,a]
  have z : U.val * D x = D y * (V.val * D r * W.val) := by
    ext j i
    have a := tightQuadratic V W hx hy p ratio (by
      intro t ht
      rw [e]
      simpa only [Fintype.sum_prod_type] using h t ht) i j
    rw [e,probe,d,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,e,Matrix.sub_apply,
      Complex.ofReal_sub] at a
    rw [D,D,mul_diagonal,diagonal_mul]
    linear_combination a
  rw [inBasis,z,inBasis]
  change D y * (V.val * D r * (V.valᴴ * U.val)) * U.valᴴ = _
  simp only [Matrix.mul_assoc,right,Matrix.mul_one]

set_option maxHeartbeats 600000 in
/-- Equality in the weighted Gibbs inequality forces an operator identity,
including when some reference eigenvalues vanish. -/
theorem gibbsEquality {X T : CMat E} (ps : X.PosSemidef) (tr : X.trace = 1)
    (k : T.IsHermitian) (q : E → ℝ) (hq : ∀ j, 0 ≤ q j)
    (s : ∀ j, q j = 0 → X j j = 0)
    (bound : ∑ j, q j * (exp ℝ T j j).re ≤ 1)
    (eq : vNEntropy ps.isHermitian + (∑ j, (X j j).re * Real.log (q j)) +
      (X * T).trace.re = 0) : X = D q * exp ℝ T := by
  let U := ps.isHermitian.eigenvectorUnitary
  let V := k.eigenvectorUnitary
  let x := ps.isHermitian.eigenvalues
  have hx : ∀ i, 0 ≤ x i := ps.eigenvalues_nonneg
  have diag (j : E) : (X j j).re = row U.val x j := by
    conv_lhs => rw [spec ps.isHermitian,row_at,Complex.ofReal_re]
  have supp (j : E) (z : q j = 0) : row U.val x j = 0 := by rw [← diag j,s j z,Complex.zero_re]
  have cmp := measured U V hx hq supp
  let W : Frame E := star V * U
  have sum : ∑ i, row W.val x i = 1 := (row_total W x).trans (spectrum_sum _ tr)
  rw [emission k q] at bound
  have g := variational (row_ge W.val hx) (row_ge V.valᴴ hq) sum
    (support U V hx hq supp) k.eigenvalues zero_lt_one bound
  simp_rw [diag,tilt ps.isHermitian k] at eq
  unfold vNEntropy at eq
  change - (∑ i, x i * Real.log (x i)) + (∑ j, row U.val x j * Real.log (q j)) +
    (∑ i, row W.val x i * k.eigenvalues i) = 0 at eq
  change (∑ k, rel (row W.val x k) (row V.valᴴ q k)) ≤ _ at cmp
  rw [Real.log_one] at g
  have m : (∑ i, row W.val x i * k.eigenvalues i) =
      ∑ i, rel (row W.val x i) (row V.valᴴ q i) := by linarith only [eq,cmp,g]
  have r := scalarTight (row_ge W.val hx) (row_ge V.valᴴ hq) sum
    (support U V hx hq supp) bound m
  rw [exp_spec k]
  exact (spec ps.isHermitian).trans (measuredTight U V hx hq supp
    (fun i => Real.exp_pos _) r (by
      change (∑ i, rel (row W.val x i) (row V.valᴴ q i)) = _
      linarith only [eq,m]))

end SignalRead.Extension
