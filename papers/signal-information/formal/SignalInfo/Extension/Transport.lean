import SignalInfo.Extension.WalkEquality

noncomputable section
namespace SignalRead.Extension
open SignalRead.GMT Filter Topology SignalInfo.BlockDomination
open SignalInfo SignalLab Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {n : ℕ} {E : Type} [Fintype E] [DecidableEq E]

variable [Nonempty E]

omit [Nonempty E] in
theorem columnRigid (A : CMat E) (s : ℝ) (h : ‖A‖ ≤ s) (a : E) (t : (A a a).re = s)
    (b : E) : A b a = (s • (1 : CMat E)) b a := by
  have c : ‖column A a‖ ≤ s := by
    have u := A.l2_opNorm_mulVec (EuclideanSpace.single a 1)
    rw [EuclideanSpace.norm_single,norm_one,mul_one] at u
    have e : (EuclideanSpace.equiv E ℂ).symm (A *ᵥ EuclideanSpace.single a 1) = column A a := by
      ext i
      change (A *ᵥ EuclideanSpace.single a 1) i = A i a
      simp [mulVec,dotProduct,EuclideanSpace.single_apply]
    rw [e] at u
    exact u.trans h
  have f : ∑ i, ‖A i a‖^2 ≤ s^2 := by
    have w := pow_le_pow_left₀ (norm_nonneg _) c 2
    rw [EuclideanSpace.norm_sq_eq] at w
    exact w
  have d (i : E) : (if i = a then s^2 else 0) ≤ ‖A i a‖^2 := by
    by_cases ia : i = a
    · subst i
      rw [if_pos rfl,Complex.sq_norm,Complex.normSq_apply,t]
      nlinarith
    rw [if_neg ia]
    positivity
  have e := (sum_eq_sum_iff_of_le (s := univ) (fun i _ => d i)).mp
    (le_antisymm (sum_le_sum fun i _ => d i) (by simpa using f)) b (mem_univ b)
  by_cases ba : b = a
  · subst b
    rw [if_pos rfl,Complex.sq_norm,Complex.normSq_apply,t] at e
    have z : (A a a).im = 0 := by nlinarith
    exact Complex.ext (by simp [t]) (by simp [z])
  rw [if_neg ba] at e
  simp [ba,norm_eq_zero.mp (sq_eq_zero_iff.mp e.symm)]

variable {M : RMat (Fin n)} {U : Blocks (Fin n) E} {i j : Fin n} {V : Frame E}

/-- The heat kernel agrees with each walk on the supported columns.
No full-rank hypothesis on the reference is needed. -/
theorem heatOnSupport (m : ∀ i j, 0 ≤ M i j) (u : Connection U)
    (q : E → ℝ) (w : Walk M U i j V)
    (d : exp ℝ (coupled M U) i i * D q = exp ℝ M i i • D q) :
    exp ℝ (coupled M U) j i * D q = exp ℝ M j i • (V.valᴴ * D q) := by
  let A := exp ℝ (coupled M U)
  have h : ‖V.val * A j i‖ ≤ exp ℝ M j i := by
    apply (norm_mul_le V.val (A j i)).trans
    rw [frame_norm,one_mul]
    exact domination _ _ (coupledBound m u) _ _
  have e : V.val * A j i * D q = exp ℝ M j i • D q := by
    ext b a
    by_cases z : q a = 0
    · by_cases ab : b = a <;> simp [D,ab,z]
    have f := congrArg (fun X => X a a) d
    simp only [D,mul_diagonal,Matrix.smul_apply,diagonal_apply_eq,Complex.real_smul] at f
    have t := mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr z) f
    have g := w.saturated m u a (by rw [t,Complex.ofReal_re])
    rw [D,mul_diagonal,columnRigid _ _ h a g b]
    by_cases ab : b = a <;> simp [ab]
  have r := congrArg (fun X => V.valᴴ * X) e
  simpa only [← Matrix.mul_assoc,left,Matrix.one_mul,Matrix.mul_smul] using r

end SignalRead.Extension
