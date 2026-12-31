import SignalInfo.Extension.Paths

noncomputable section
namespace SignalRead.Extension
open SignalRead.GMT Filter Topology SignalInfo.BlockDomination

open SignalInfo SignalLab Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {n : ℕ} {E : Type} [Fintype E] [DecidableEq E]

variable {M : RMat (Fin n)} {U : Blocks (Fin n) E} {i j : Fin n} {V : Frame E}

theorem diagSeries (A : Blocks (Fin n) E) (W : Frame E) (i j : Fin n) (a : E) :
    HasSum (fun r : ℕ => (r.factorial : ℝ)⁻¹ * ((W.val * (A^r) j i) a a).re)
      ((W.val * (exp ℝ A j i)) a a).re := by
  have cont : Continuous (Matrix.entryLinearMap ℝ ℂ a a : CMat E → ℂ) :=
    (continuous_apply a).comp (continuous_apply a)
  have h := (((exp_entry A j i).mul_left W.val).map
    (Matrix.entryLinearMap ℝ ℂ a a) cont).map Complex.reCLM Complex.continuous_re
  simpa only [Function.comp_def,entryLinearMap_apply,Complex.reCLM_apply,Matrix.mul_smul,
    Matrix.smul_apply,Complex.smul_re,smul_eq_mul] using h

variable [Nonempty E]

theorem coupledBound (m : ∀ i j, 0 ≤ M i j) (u : Connection U) (i j : Fin n) :
    ‖coupled M U i j‖ ≤ M i j := by
  rw [coupled,of_apply,scale,abs_of_nonneg (m i j),frame_norm ⟨_,u.unit i j⟩,mul_one]

theorem walkBound (m : ∀ i j, 0 ≤ M i j) (u : Connection U) (V : Frame E) (a : E)
    (r : ℕ) (i j : Fin n) :
    ((V.val * (coupled M U ^ r) j i) a a).re ≤ (M ^ r) j i := by
  refine (Complex.re_le_norm _).trans ((entry _ a a).trans ((norm_mul_le V.val ((coupled M U ^ r) j i)).trans ?_))
  rw [frame_norm,one_mul]
  exact walks _ _ (coupledBound m u) _ _ _

set_option maxHeartbeats 350000 in
/-- A saturated diagonal at i determines every positive transport out of i. -/
theorem Walk.saturated (m : ∀ i j, 0 ≤ M i j) (u : Connection U) (a : E)
    (start : (exp ℝ (coupled M U) i i a a).re = exp ℝ M i i)
    (w : Walk M U i j V) :
    ((V.val * exp ℝ (coupled M U) j i) a a).re = exp ℝ M j i := by
  let A := coupled M U
  have powers (r : ℕ) : ((V.val * (A^r) j i) a a).re = (M^r) j i := by
    induction w generalizing r with
    | nil =>
      have d := (exp_entry M i i).sub (diagSeries A 1 i i a)
      have eq : (∑' l : ℕ, ((l.factorial : ℝ)⁻¹ • (M^l) i i -
          (l.factorial : ℝ)⁻¹ * (((1 : Frame E).val * (A^l) i i) a a).re)) = 0 := by
        rw [d.tsum_eq]
        simp [A,start]
      have h := d.summable.le_tsum r (fun l _ => sub_nonneg.mpr
        (mul_le_mul_of_nonneg_left (walkBound m u 1 a l i i) (by positivity)))
      rw [eq,smul_eq_mul,sub_nonpos] at h
      exact le_antisymm (walkBound m u 1 a r i i)
        (le_of_mul_le_mul_left h (by positivity))
    | @step j k V W _ p v ih =>
      let term l := ((V.val * U j l * (A^r) l i) a a).re
      have b (l : Fin n) : term l ≤ (M^r) l i :=
        walkBound m u (V * (⟨U j l,u.unit j l⟩ : Frame E)) a r i l
      have e : ∑ l, M j l * term l = ∑ l, M j l * (M^r) l i := by
        have q := ih (r+1)
        rw [pow_succ',pow_succ',Matrix.mul_apply (M := A),Matrix.mul_apply (M := M),Matrix.mul_sum,
          Matrix.sum_apply,Complex.re_sum] at q
        refine Eq.trans (sum_congr rfl fun l _ => ?_) q
        simp only [A,coupled,of_apply,Matrix.smul_mul,Matrix.mul_smul,
          Matrix.smul_apply,Complex.smul_re,smul_eq_mul,term,Matrix.mul_assoc]
      have f := (sum_eq_sum_iff_of_le (s := univ) (fun l _ =>
        mul_le_mul_of_nonneg_left (b l) (m j l))).mp e k (mem_univ _)
      change ((V.val * W.val * (A^r) k i) a a).re = _
      rw [v]
      exact mul_left_cancel₀ p.ne' f
  apply (diagSeries A V i j a).unique
  simp only [powers]
  exact exp_entry M j i

end SignalRead.Extension
