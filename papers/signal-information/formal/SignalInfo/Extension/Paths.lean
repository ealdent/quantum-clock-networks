import SignalInfo.GMT.Equivalence

noncomputable section
namespace SignalRead.Extension
open SignalRead.GMT Filter Topology SignalInfo.BlockDomination
open scoped Matrix.Norms.Operator
open SignalInfo SignalLab Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {n : ℕ} {E : Type} [Fintype E] [DecidableEq E]

variable {M : RMat (Fin n)} {U : Blocks (Fin n) E}
  {i j l : Fin n} {V W : Frame E}

/-- A positive walk from i to j transports the fibre at j back to i. -/
inductive Walk (M : RMat (Fin n)) (U : Blocks (Fin n) E) (i : Fin n) :
    Fin n → Frame E → Prop
  | nil : Walk M U i i 1
  | step {j k : Fin n} {V W : Frame E} :
      Walk M U i j V → 0 < M j k → W.val = U j k → Walk M U i k (V * W)

theorem Walk.join (a : Walk M U i j V) (b : Walk M U j l W) :
    Walk M U i l (V * W) := by
  induction b with
  | nil => simpa using a
  | step _ p e ih => rw [← mul_assoc]; exact .step ih p e

theorem Walk.back (k : M.IsHermitian) (u : Connection U) (a : Walk M U i j V) :
    Walk M U j i (star V) := by
  induction a with
  | nil => simpa using (Walk.nil (M := M) (U := U) (i := i))
  | @step j l V W _ p e ih =>
    have s : M l j = M j l := by simpa using k.apply j l
    have h : Walk M U l j (star W) := by
      simpa only [one_mul] using (Walk.step (Walk.nil (M := M) (U := U) (i := l))
        (show 0 < M l j by rwa [s]) (show (star W).val = U l j by rw [u.adj,← e]; rfl))
    rw [StarMul.star_mul]
    exact h.join ih

theorem powNonneg (m : ∀ i j, 0 ≤ M i j) (r : ℕ) (i j : Fin n) : 0 ≤ (M^r) i j := by
  induction r generalizing i with
  | zero => simp [Matrix.one_apply]; split <;> simp
  | succ r ih =>
    rw [pow_succ',Matrix.mul_apply]
    exact sum_nonneg fun l _ => mul_nonneg (m i l) (ih l)

theorem Walk.positive (m : ∀ i j, 0 ≤ M i j) (a : Walk M U i j V) :
    0 < exp ℝ M i j := by
  have t : ∃ r : ℕ, 0 < (M^r) i j := by
    induction a with
    | nil => exact ⟨0,by simp⟩
    | @step j l V W _ p _ ih =>
      obtain ⟨r,h⟩ := ih
      refine ⟨r+1,?_⟩
      rw [pow_succ,Matrix.mul_apply]
      exact sum_pos' (fun k _ => mul_nonneg (powNonneg m _ _ _) (m _ _))
        ⟨j,mem_univ _,mul_pos h p⟩
  obtain ⟨r,b⟩ := t
  have e := exp_entry M i j
  exact (mul_pos (by positivity : 0 < (r.factorial : ℝ)⁻¹) b).trans_le
    ((e.summable.le_tsum r fun l _ => mul_nonneg (by positivity)
      (powNonneg m l i j)).trans_eq e.tsum_eq)

theorem existsWalk (m : ∀ i j, 0 ≤ M i j) (u : Connection U) (h : exp ℝ M i j ≠ 0) :
    ∃ V, Walk M U i j V := by
  have t (r : ℕ) (j : Fin n) (e : (M^r) i j ≠ 0) : ∃ V, Walk M U i j V := by
    induction r generalizing j with
    | zero =>
      by_cases z : i = j
      · subst j; exact ⟨1,.nil⟩
      simp [z] at e
    | succ r ih =>
      rw [pow_succ,Matrix.mul_apply] at e
      obtain ⟨l,_,a⟩ := exists_ne_zero_of_sum_ne_zero e
      obtain ⟨b,c⟩ := mul_ne_zero_iff.mp a
      obtain ⟨V,w⟩ := ih l b
      exact ⟨_,w.step ((m l j).lt_of_ne c.symm) (W := ⟨_,u.unit l j⟩) rfl⟩
  by_contra bad
  apply h
  apply (exp_entry M i j).unique
  have z (r : ℕ) : (M^r) i j = 0 := by_contra fun e => bad (t r j e)
  simpa only [z,smul_zero] using (hasSum_zero (α := ℝ) (β := ℕ))

end SignalRead.Extension
