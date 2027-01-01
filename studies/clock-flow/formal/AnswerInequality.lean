import ClockFlow.AnswerSquare

/-! Sum the nonnegative squares for one common record. No
dimension or calibration hypothesis on its individual effects is needed. -/
noncomputable section
namespace ClockFlow.Answer
open Matrix Finset Conserving Tag
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I L : Type*} [Fintype I] [DecidableEq I] [Fintype L]
  {P F A B H R U W X Y Z : Operator I} {G : L → Operator I} {a b : L → Bool}

omit [DecidableEq I] in
theorem total_score (G : L → Operator I) (U W : Operator I)
    (a b : L → Bool) (x y : ℝ) :
    ∑ l, dot (G l) (mix U W x y (a l) (b l)) =
      x * dot U (read G a) + y * dot W (read G b) := by
  simp only [dot_mix,dot_read,sum_add_distrib,mul_sum]

theorem table_bound (g : parent G) (u : Symmetry U) (w : W.IsHermitian)
    (e : U*W= -(W*U)) (a b : L → Bool) (x y : ℝ) :
    0 ≤ (Fintype.card I:ℝ) - 2*(x * dot U (read G a) + y * dot W (read G b)) +
      (x^2 * Fintype.card I + y^2 * weight W) := by
  have s := sum_nonneg (s:=univ) fun l _ =>
    dot_square (g.1 l) (mix_herm u.herm w x y (a l) (b l))
  simp_rw [fun l => mix_square u e x y (a l) (b l)] at s
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,total_score,dot_sum,dot_sum,g.2,dot_one] at s
  have m : dot 1 (x^2 • (1:Operator I)+y^2 • (W*W))=
      x^2 * Fintype.card I + y^2 * weight W := by
    simp only [dot,Matrix.one_mul,trace_add,trace_smul,Complex.add_re,Complex.smul_re,
      smul_eq_mul,weight,w.eq,trace_one,Complex.natCast_re]
  rwa [m] at s

theorem tradeoff (n t r d : ℝ) (h : 0<n) (k : 0≤t) (z : t=0 → d=0)
    (p : ∀ x y : ℝ, 0 ≤ n - 2*(x*r+y*d) + (x^2*n+y^2*t)) :
    t*r^2 + n*d^2 ≤ n^2*t := by
  rcases k.eq_or_lt with e|e
  · simp [z e.symm,← e]
  have q := mul_nonneg (mul_pos h e).le (p (r/n) (d/t))
  field_simp at q
  linarith

theorem ellipse [Nonempty I] (g : parent G) (u : Symmetry U) (w : W.IsHermitian)
    (e : U*W= -(W*U)) (a b : L → Bool) :
    weight W * dot U (read G a)^2 + Fintype.card I * dot W (read G b)^2 ≤
      (Fintype.card I:ℝ)^2 * weight W := by
  refine tradeoff _ _ _ _ (by positivity) (weight_nonneg _) ?_ (table_bound g u w e a b)
  intro z
  simp [dot,weight_zero.mp z]

end ClockFlow.Answer
