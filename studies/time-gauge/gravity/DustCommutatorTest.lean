import MetricForm

/-!
# Norm and symmetry tests from a real commutator eigenvalue

Only the operators on the given linear domain are used. In particular
the norm test needs neither a scalar product nor symmetry.
-/

noncomputable section
namespace Wheeler.Positivity
open FieldTest
open scoped InnerProductSpace

variable {W K : Type} [AddCommGroup W] [Module ℂ W] [NormedAddCommGroup K]
  {A M : Module.End ℂ W}

section Norm
variable [NormedSpace ℂ K] {j : W →ₗ[ℂ] K}

/-- Whenever the eigenvalue exceeds twice the proposed product of norm
bounds, one of two explicit vectors violates the bound on M. -/
theorem large_on_pair {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : ∀ x, ‖j (A x)‖ ≤ a * ‖j x‖) {x : W} (hx : j x ≠ 0)
    (e : comm A M x = (r : ℂ) • x) (hr : 2*a*b < r) :
    b * ‖j x‖ < ‖j (M x)‖ ∨ b * ‖j (A x)‖ < ‖j (M (A x))‖ := by
  by_contra! small
  apply (mul_lt_mul_of_pos_right hr (norm_pos_iff.mpr hx)).not_ge
  calc
    r * ‖j x‖ ≤ ‖j (comm A M x)‖ := by
      rw [e, map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)
    _ ≤ ‖j (A (M x))‖ + ‖j (M (A x))‖ := by
      rw [comm_apply, map_sub]
      exact norm_sub_le _ _
    _ ≤ a * (b * ‖j x‖) + b * (a * ‖j x‖) :=
      add_le_add ((hA _).trans (mul_le_mul_of_nonneg_left small.1 ha))
        (small.2.trans (mul_le_mul_of_nonneg_left (hA x) hb))
    _ = 2*a*b * ‖j x‖ := by ring

end Norm

section Symmetry
variable [InnerProductSpace ℂ K] {j : W →ₗ[ℂ] K}

def defect (j : W →ₗ[ℂ] K) (M : Module.End ℂ W) (x y : W) : ℂ :=
  ⟪j (M x),j y⟫_ℂ - ⟪j x,j (M y)⟫_ℂ

theorem defect_zero (h : formSymmetric j M) (x y : W) : defect j M x y = 0 :=
  sub_eq_zero.mpr (h x y)

theorem defect_difference (h : formSymmetric j A) (x y : W) :
    defect j M x (A y) - defect j M (A x) y =
      ⟪j (comm A M x),j y⟫_ℂ + ⟪j x,j (comm A M y)⟫_ℂ := by
  rw [defect, defect, comm_apply, comm_apply, map_sub, map_sub, inner_sub_left,
    inner_sub_right, h (M x) y, h x (M y)]
  abel

/-- A real eigenvalue forces a discrepancy in a single matrix element. -/
theorem defect_eigen (h : formSymmetric j A) {x : W} {r : ℝ}
    (e : comm A M x = (r : ℂ) • x) :
    (defect j M x (A x)).re = r * ‖j x‖ ^ 2 := by
  have q := congrArg (fun z => ⟪j z,j x⟫_ℂ) e
  dsimp only at q
  rw [comm_apply, map_sub, inner_sub_left, h, map_smul, inner_smul_left, Complex.conj_ofReal] at q
  have qe := congrArg Complex.re q
  have s : (⟪j (M (A x)),j x⟫_ℂ).re = (⟪j x,j (M (A x))⟫_ℂ).re :=
    inner_re_symm (𝕜 := ℂ) _ _
  have nr : (⟪j x,j x⟫_ℂ).re = ‖j x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) (j x)
  rw [Complex.sub_re, s, Complex.mul_re, nr, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at qe
  exact qe

/-- Three errors test symmetry on v, Mv, M²v and their A-images. -/
theorem three_defects (h : formSymmetric j A) {v : W}
    (hv : comm A M v = 0) (hv₂ : comm A M (M (M v)) = (3/2 : ℂ) • M (M v)) :
    (3/2 : ℂ) * ⟪j (M v),j (M v)⟫_ℂ =
      (3/2 : ℂ) * defect j M v (M v) +
      (defect j M v (A (M (M v))) - defect j M (A v) (M (M v))) := by
  rw [defect_difference h, hv, map_zero, inner_zero_left, zero_add, hv₂, map_smul,
    inner_smul_right, defect]
  ring

theorem three_defects_bound (h : formSymmetric j A) {v : W}
    (hv : comm A M v = 0) (hv₂ : comm A M (M (M v)) = (3/2 : ℂ) • M (M v)) :
    (3/7 : ℝ) * ‖j (M v)‖ ^ 2 ≤
      max ‖defect j M v (M v)‖
        (max ‖defect j M v (A (M (M v)))‖ ‖defect j M (A v) (M (M v))‖) := by
  have e := three_defects h hv hv₂
  have q := (congrArg norm e).le.trans (norm_add_le _ _)
  have k : ‖(3/2 : ℂ)‖ = (3/2 : ℝ) := by norm_num
  rw [norm_mul, k, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg _), norm_mul, k] at q
  have u := q.trans (add_le_add (le_refl _) (norm_sub_le _ _))
  generalize ‖defect j M v (M v)‖ = a at u ⊢
  generalize ‖defect j M v (A (M (M v)))‖ = b at u ⊢
  generalize ‖defect j M (A v) (M (M v))‖ = c at u ⊢
  linarith [le_max_left a (max b c),
    (le_max_left b c).trans (le_max_right a _), (le_max_right b c).trans (le_max_right a _)]

end Symmetry
#print axioms large_on_pair
#print axioms defect_zero
#print axioms defect_difference
#print axioms defect_eigen
#print axioms three_defects
#print axioms three_defects_bound
end Wheeler.Positivity
