import SignalInfo.Extension.GoldenWalk

noncomputable section
namespace SignalRead.Extension
open SignalRead.GMT Filter Topology
open SignalInfo Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {E : Type} [Fintype E] [DecidableEq E]

open SignalInfo.BlockDomination SignalLab
variable {n : ℕ} {p : Fin n → ℝ} {c : Fin n → Fin n → ℝ}
  {K G : RMat (Fin n)} {R : Ensemble n E} {U : Blocks (Fin n) E}
  {q : Fin n → E → ℝ}

variable {M : RMat (Fin n)} {i j l : Fin n} {V W : CMat E}

theorem edgeBound (m : ∀ i j, 0 ≤ M i j) (u : EdgeData M U q) (i j : Fin n) :
    ‖coupled M U i j‖ ≤ M i j := by
  rw [coupled,of_apply,scale,abs_of_nonneg (m i j)]
  exact mul_le_of_le_one_right (m i j) (u.small _ _)

variable [Nonempty E]

theorem routeBound (m : ∀ i j, 0 ≤ M i j) (u : EdgeData M U q) (v : ‖V‖ ≤ 1)
    (a : E) (r : ℕ) (i j : Fin n) :
    ((V * (coupled M U ^ r) j i) a a).re ≤ (M^r) j i := by
  refine (Complex.re_le_norm _).trans ((entry _ a a).trans
    ((norm_mul_le V ((coupled M U ^ r) j i)).trans ?_))
  exact (mul_le_of_le_one_left (norm_nonneg _) v).trans (walks _ _ (edgeBound m u) _ _ _)

set_option maxHeartbeats 350000 in
/-- A vanishing sum of nonnegative deficits determines every return
coefficient, even for products of nonunitary contractions. -/
theorem Route.saturatedPowers (m : ∀ i j, 0 ≤ M i j) (u : EdgeData M U q) (a : E)
    (start : (exp ℝ (coupled M U) i i a a).re = exp ℝ M i i)
    (w : Route M U i j V) (r : ℕ) :
    ((V * (coupled M U ^ r) j i) a a).re = (M^r) j i := by
  let A := coupled M U
  change ((V * (A^r) j i) a a).re = _
  induction w generalizing r with
  | nil =>
    have d := (exp_entry M i i).sub (diagSeries A 1 i i a)
    have eq : (∑' l : ℕ, ((l.factorial : ℝ)⁻¹ • (M^l) i i -
        (l.factorial : ℝ)⁻¹ * (((1 : Frame E).val * (A^l) i i) a a).re)) = 0 := by
      rw [d.tsum_eq]
      simp [A,start]
    have h := d.summable.le_tsum r (fun l _ => sub_nonneg.mpr
      (mul_le_mul_of_nonneg_left (routeBound m u (V := 1) norm_one.le a l i i) (by positivity)))
    rw [eq,smul_eq_mul,sub_nonpos] at h
    exact le_antisymm (routeBound m u (V := 1) norm_one.le a r i i)
      (le_of_mul_le_mul_left h (by positivity))
  | @step j k V w p ih =>
    let term l := ((V * U j l * (A^r) l i) a a).re
    have b (l : Fin n) : term l ≤ (M^r) l i :=
      routeBound m u (V := V * U j l)
        ((norm_mul_le V (U j l)).trans
          (mul_le_one₀ (w.small u) (norm_nonneg _) (u.small j l))) a r i l
    have e : ∑ l, M j l * term l = ∑ l, M j l * (M^r) l i := by
      have q := ih (r+1)
      rw [pow_succ',pow_succ',Matrix.mul_apply (M := A),Matrix.mul_apply (M := M),Matrix.mul_sum,
        Matrix.sum_apply,Complex.re_sum] at q
      refine Eq.trans (sum_congr rfl fun l _ => ?_) q
      simp only [A,coupled,of_apply,Matrix.smul_mul,Matrix.mul_smul,
        Matrix.smul_apply,Complex.smul_re,smul_eq_mul,term,Matrix.mul_assoc]
    have f := (sum_eq_sum_iff_of_le (s := univ) (fun l _ =>
      mul_le_mul_of_nonneg_left (b l) (m j l))).mp e k (mem_univ _)
    exact mul_left_cancel₀ p.ne' f

/-- A positive closed walk fixes every vector in the initial support. -/
theorem Route.fixes (m : ∀ i j, 0 ≤ M i j) (u : EdgeData M U q)
    (d : exp ℝ (coupled M U) i i * D (q i) = exp ℝ M i i • D (q i))
    (w : Route M U i i V) (a : E) (z : q i a ≠ 0) (b : E) :
    V b a = (1 : CMat E) b a := by
  have f := congrArg (fun X => X a a) d
  simp only [D,mul_diagonal,Matrix.smul_apply,diagonal_apply_eq,Complex.real_smul] at f
  have t := mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr z) f
  have e := w.saturatedPowers m u a (by rw [t,Complex.ofReal_re]) 0
  have h : (V a a).re = 1 := by simpa using e
  simpa using columnRigid _ _ (w.small u) a h b

theorem Route.closed (m : ∀ i j, 0 ≤ M i j) (u : EdgeData M U q)
    (d : exp ℝ (coupled M U) i i * D (q i) = exp ℝ M i i • D (q i))
    (w : Route M U i i V) : V * D (q i) = D (q i) ∧
    V * liveProj (q i) = liveProj (q i) := by
  constructor
  · conv_rhs => rw [← Matrix.one_mul (D _)]
    ext b a
    rw [D,mul_diagonal,mul_diagonal]
    by_cases z : q i a = 0
    · simp [z]
    rw [w.fixes m u d a z b]
  · conv_rhs => rw [← Matrix.one_mul (liveProj _)]
    ext b a
    rw [liveProj,mul_diagonal,mul_diagonal]
    by_cases z : q i a = 0
    · simp [z]
    rw [w.fixes m u d a z b]

end SignalRead.Extension
