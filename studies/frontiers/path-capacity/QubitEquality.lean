import Frontiers.path_capacity.extensions.QubitAttain

/-! Resolve both degeneracies in the equality case of the scalar bound:
no separation and zero determinants. -/
namespace PathQubit
open Real Matrix SignalInfo SignalRead Finset
open scoped MatrixOrder ComplexOrder RealInnerProductSpace
noncomputable section

variable {A B : Q}

theorem lift_injective (h : A.PosSemidef) (k : B.PosSemidef) (t : A.trace = 1)
    (v : B.trace = 1) (e : lift A = lift B) : A = B := by
  have d := congrArg Complex.re (t.trans v.symm)
  simp only [trace,diag_apply,Fin.sum_univ_two,Complex.add_re] at d
  have g (i : Fin 4) := congrArg (fun w : Space => w i) e
  have r := g 0
  have u := g 1
  have z := g 2
  simp [lift] at r u z
  have off : A 0 1 = B 0 1 := Complex.ext (by linarith) (by linarith)
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j
  · exact Complex.ext (by dsimp;linarith) ((im_diag h _).trans (im_diag k _).symm)
  · exact off
  · exact (h.isHermitian.apply 1 0).symm.trans
      ((congrArg star off).trans (k.isHermitian.apply 1 0))
  · exact Complex.ext (by dsimp;linarith) ((im_diag h _).trans (im_diag k _).symm)

variable {n : ℕ} (R : Ensemble n (Fin 2)) {p : Fin n → ℝ}

theorem coincident (i j : Fin n) (e : root (R.state i) (R.state j)^2 = 1) :
    R.state i = R.state j := by
  apply lift_injective (R.ps i) (R.ps j) (R.tr i) (R.tr j)
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  have d := norm_sub_sq_real (lift (R.state i)) (lift (R.state j))
  rw [unit_lift (R.ps i) (R.tr i),unit_lift (R.ps j) (R.tr j),← doubled,
    Real.cos_two_mul,PathCode.cosine_angle,e] at d
  nlinarith

theorem arc_zero_iff (i j : Fin n) : PathCode.angle R i j = 0 ↔ R.state i = R.state j := by
  constructor
  · intro h
    apply coincident
    rw [← PathCode.cosine_angle,h,Real.cos_zero,one_pow]
  · intro h
    rw [PathCode.angle,h,same,Real.arccos_one]

theorem average_one (hp : ∀ i, 0 < p i) (sp : ∑ i, p i = 1) {f : Fin n → ℝ}
    (m : ∀ i, f i ≤ 1) (e : 1 ≤ ∑ i, p i * f i) (i : Fin n) : f i = 1 := by
  by_contra h
  have u := sum_lt_sum (s:=univ) (f:=fun i => p i * f i) (g:=p)
    (fun j _ => mul_le_of_le_one_right (hp j).le (m j))
    ⟨i,mem_univ i,mul_lt_of_lt_one_right (hp i) (lt_of_le_of_ne (m i) h)⟩
  exact u.not_ge (sp.le.trans e)

variable (hp : ∀ i, 0 < p i) (sp : ∑ i, p i = 1)
include hp sp

theorem identical : meanFidelity R p = 1 ↔ ∀ i j, R.state i = R.state j := by
  have h (i j : Fin n) : root (R.state i) (R.state j)^2 ≤ 1 :=
    (pow_le_pow_left₀ (root_ge _ _) (root_le (R.ps i) (R.ps j) (R.tr i) (R.tr j)) 2).trans
      (one_pow _).le
  constructor
  · intro e i j
    have u (i : Fin n) : (∑ j, p j * root (R.state i) (R.state j)^2) ≤ 1 :=
      (sum_le_sum fun j _ => mul_le_of_le_one_right (hp j).le (h i j)).trans sp.le
    exact coincident R i j (average_one hp sp (h i) (average_one hp sp u e.ge i).ge j)
  · intro e
    have r (i j : Fin n) : root (R.state i) (R.state j) = 1 := by rw [e i j,same]
    simp only [meanFidelity,pairs,r,one_pow,mul_one,sp]

theorem constant_zero (e : ∀ i j, R.state i = R.state j) : R.chi hp = 0 := by
  obtain ⟨i⟩ : Nonempty (Fin n) := by
    by_contra! u
    simp at sp
  have w : R.mix p = R.state i := by
    unfold Ensemble.mix
    simp only [fun j => e j i,← Finset.sum_smul,← Complex.ofReal_sum,sp,Complex.ofReal_one,one_smul]
  have h (j : Fin n) : vNEntropy (R.ps j).isHermitian = vNEntropy (R.ps i).isHermitian :=
    SignalLab.congr_entropy (e j i) _ _
  rw [Ensemble.chi,SignalLab.congr_entropy w _ (R.ps i).isHermitian]
  simp only [h,← Finset.sum_mul,sp,one_mul,sub_self]

theorem sharp_iff : R.chi hp = ent (2 * (1 - meanFidelity R p)) ↔
    (∀ i j, R.state i = R.state j) ∨ ∀ i, (R.state i).det = 0 := by
  rcases (mean_range R hp sp).2.eq_or_lt with e|e
  · have h := (identical R hp sp).mp e
    rw [constant_zero R hp sp h,e,sub_self,mul_zero,ent_zero]
    exact iff_of_true rfl (.inl h)
  · rw [equality R hp sp e,← identical R hp sp,or_iff_right e.ne]

end
end PathQubit
