import SignalInfo.Sharp.Curve
import SignalInfo.Mixed.Strong

/-! A single rank-one test gives both entropy inequalities. The diagonal
reference is allowed to vanish on unused coordinates. -/
noncomputable section
namespace SignalRead.Sharp
open SignalRead.Extension SignalRead.GMT SignalInfo SignalLab Matrix Finset NormedSpace Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {n : ℕ} [NeZero n] {a b : ℝ}

variable {G P : RMat (Fin n)}

omit [NeZero n] in
theorem expProjection (ep : P * P = P) (t : ℝ) :
    exp ℝ (t • P) = 1 + (Real.exp t - 1) • P := by
  have a := (hasSum_nat_add_iff' 1).mpr (exp_series_hasSum_exp' (𝕂:=ℝ) (t • P))
  have b := ((hasSum_nat_add_iff' 1).mpr (exp_series_hasSum_exp' (𝕂:=ℝ) t)).smul_const P
  have e (i : ℕ) : P ^ (i+1) = P := IsIdempotentElem.pow_succ_eq i ep
  simp only [smul_pow,e,sum_range_one,Nat.factorial_zero,Nat.cast_one,inv_one,pow_zero,
    one_smul] at a b
  simp only [smul_eq_mul,← MulAction.mul_smul] at a b
  rw [Real.exp_eq_exp_ℝ,add_comm,← sub_eq_iff_eq_add]
  exact a.unique b

omit [NeZero n] in
theorem projectionLe (ps : G.PosSemidef) (tr : G.trace = 1)
    (k : P.IsHermitian) (ep : P * P = P) (tp : P.trace = 1) :
    (G * P).trace ≤ 1 := by
  have w := ((contraction_of_mass ps tr).conjTranspose_mul_mul_same P).trace_nonneg
  rw [k.eq,trace_mul_cycle,ep,trace_mul_comm,Matrix.sub_mul,
    Matrix.one_mul,trace_sub,tp] at w
  exact sub_nonneg.mp w

/-- Write z for the diagonal reference mass divided by n. The projection
has reference expectation z, while its state expectation is at least a. -/
theorem projectionEntropy (hn : 2 ≤ n) (ps : G.PosSemidef) (tr : G.trace = 1)
    (k : P.IsHermitian) (ep : P * P = P)
    (q : Fin n → ℝ) (hq : ∀ i, 0 ≤ q i) (support : ∀ i, q i = 0 → G i i = 0)
    {z : ℝ} (hz : 0 < z) (sq : ∑ i, q i = n * z) (eq : ∑ i, q i * P i i = z)
    (ha : a ∈ Set.Icc (1/(n:ℝ)) 1) (la : a ≤ (G * P).trace) :
    seriesEntropy G + (∑ i, G i i * Real.log (q i)) ≤ h n a + Real.log z := by
  let B := seriesEntropy G + ∑ i, G i i * Real.log (q i)
  have cont : IsClosed {x | B ≤ h n x + Real.log z} :=
    isClosed_le continuous_const ((curveContinuous n).add continuous_const)
  have interiorBound (x : ℝ) (lx : 1/(n:ℝ) ≤ x) (ux : x < 1) (le : x ≤ a) :
      B ≤ h n x + Real.log z := by
    let r := rest n x
    have m := sub_pos.mpr (size hn)
    have rm : ((n:ℝ)-1)*r = 1-x := mul_div_cancel₀ _ m.ne'
    have rp : 0 < r := div_pos (sub_pos.mpr ux) m
    have xp := (div_pos one_pos cardPos).trans_le lx
    have rx : r ≤ x := (div_le_iff₀ m).mpr (by linarith [(div_le_iff₀ cardPos).mp lx])
    let t := Real.log x - Real.log r
    have tp : 0 ≤ t := sub_nonneg.mpr (Real.log_le_log rp rx)
    have te : Real.exp t = x / r := by unfold t; rw [← Real.log_div xp.ne' rp.ne',Real.exp_log (by positivity)]
    have part : ∑ i, q i * (exp ℝ (toComplex (t • P)) i i).re ≤ z / r := by
      rw [← complexExp,expProjection ep,te]
      simp only [toComplex,Matrix.map_apply,Complex.ofReal_re,Matrix.add_apply,one_apply_eq,
        Matrix.smul_apply,smul_eq_mul,mul_add,mul_one,sum_add_distrib,sq]
      simp_rw [mul_left_comm (q _) (x/r-1),← Finset.mul_sum,eq]
      apply le_of_eq
      field_simp
      linear_combination rm
    have herm : (t • P).IsHermitian := by
      rw [IsHermitian,conjTranspose_smul,star_trivial,k.eq]
    have gt : (toComplex G).trace = 1 := by
      simpa [Matrix.trace,toComplex] using congrArg Complex.ofReal tr
    have w := gibbs (toComplex_posSemidef ps) gt (toComplex_isHermitian herm) q hq
      (fun i u => by simp [toComplex,support i u]) (div_pos hz rp) part
    have v : (toComplex G * toComplex (t • P)).trace.re = t * (G * P).trace := by
      simp only [Matrix.trace,diag_apply,Matrix.mul_apply,Complex.re_sum,toComplex,Matrix.map_apply,
        Matrix.smul_apply,smul_eq_mul,← Complex.ofReal_mul,Complex.ofReal_re,Finset.mul_sum]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_left_comm _ _ _
    rw [v,Real.log_div hz.ne' rp.ne',← seriesEntropy_eq_vNEntropy ps tr] at w
    change B + t * (G * P).trace ≤ _ at w
    have wt := (add_le_add_left (mul_le_mul_of_nonneg_left (le.trans la) tp) B).trans w
    change B ≤ -(x * Real.log x + ((n:ℝ)-1) * (r * Real.log r)) + Real.log z
    rw [← mul_assoc,rm]
    unfold t at wt
    linarith
  rcases ha.2.eq_or_lt with e|u
  · apply closure_minimal (s := Set.Ioo (1/(n:ℝ)) 1) _ cont
    · rw [closure_Ioo (leftLt hn).ne]
      exact ha
    intro x hx
    exact interiorBound x hx.1.le hx.2 (hx.2.le.trans_eq e.symm)
  exact interiorBound a ha.1 u le_rfl

end SignalRead.Sharp
