import SignalInfo.GMT.Gibbs
import SignalInfo.GMT.Unitary

noncomputable section
namespace SignalRead.GMT
open SignalInfo SignalLab Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {n : ℕ} {E : Type} [Fintype E] [DecidableEq E]

variable {p : Fin n → ℝ} (R : Ensemble n E) (hp : ∀ i, 0 < p i)

include hp in
/-- Pull the maximizing polar unitary back into the two local eigenbases. -/
theorem align (i j : Fin n) :
    ∃ B : Frame E, (blk (R.density p) i j * B.val).trace.re =
      Real.sqrt (p i*p j) * fidelities R i j := by
  let X := CFC.sqrt (R.state i) * CFC.sqrt (R.state j)
  obtain ⟨W,w⟩ := unitaryPolar X
  have t : (X * W.valᴴ).trace.re = nuclear X := by
    have e : W.valᴴ * X = CFC.sqrt (Xᴴ * X) := by
      calc
        _ = W.valᴴ * (W.val * CFC.sqrt (Xᴴ * X)) := congrArg _ w
        _ = _ := by rw [← Matrix.mul_assoc,left,Matrix.one_mul]
    rw [trace_mul_comm,e,nuclear]
  have f : (R.amp i)ᴴ * R.amp j = (R.basis i).valᴴ * X * (R.basis j).val := by
    simp only [Ensemble.amp,X,conjTranspose_mul,R.adj,Matrix.mul_assoc]
  refine ⟨star (R.basis j) * star W * R.basis i,?_⟩
  change (blk _ i j * ((R.basis j).valᴴ * W.valᴴ * (R.basis i).val)).trace.re = _
  rw [R.inter hp,f,Matrix.smul_mul,trace_smul,Complex.smul_re,smul_eq_mul,return_trace,t]
  rfl

variable [Nonempty E]

include hp in
theorem transports :
    ∃ U : Blocks (Fin n) E, Connection U ∧
      ∀ i j, i ≠ j → Real.sqrt (p i*p j) * fidelities R i j ≤
        (blk (R.density p) i j * U j i).trace.re := by
  choose B e using align R hp
  let U : Blocks (Fin n) E :=
    Matrix.of fun i j => if i = j then 1 else if j < i then (B j i).val else (B i j).valᴴ
  have z (i j : Fin n) (l : i < j) :
      U j i = (B i j).val ∧ U i j = (B i j).valᴴ := by
    simp [U,l.ne,l.ne',l,l.not_gt]
  refine ⟨U,⟨by intro i; simp [U],?_,?_⟩,?_⟩
  · intro i j
    rcases lt_trichotomy i j with a | a | a
    · rw [(z i j a).1,(z i j a).2,conjTranspose_conjTranspose]
    · simp [a,U]
    · rw [(z j i a).2,(z j i a).1]
  · intro i j
    rcases lt_trichotomy i j with a | a | a
    · rw [(z i j a).2]
      exact (star (B i j)).property
    · simp [U,a]
    · rw [(z j i a).1]
      exact (B j i).property
  · intro i j ne
    rcases ne.lt_or_gt with a|a
    · rw [(z i j a).1,e]
    · rw [(z j i a).2,reverse_trace (R.density_pos _),e,mul_comm (p i)]
      exact le_of_eq (congrArg _ (root_symm _ _))

/-- A positive reference distribution with log-loss at most r, even for
zero eigenvalues. Total added mass is exp r - 1. -/
theorem smooth (q : E → ℝ) (h : ∀ i, 0 ≤ q i) (m : ∑ i, q i = 1)
    (r : ℝ) (hr : 0 < r) :
    ∃ b : E → ℝ, Z (D b) = 1 ∧
      (∑ i, q i * Real.log (q i)) ≤ (∑ i, q i * b i) + r := by
  let d : ℝ := Fintype.card E
  have hd : 0 < d := by unfold d; positivity
  let ε := (Real.exp r - 1) / d
  have he : 0 < ε := div_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr hr)) hd
  have pos i := add_pos_of_nonneg_of_pos (h i) he
  refine ⟨fun i => Real.log (q i + ε) - r,?_,?_⟩
  · rw [Z,exponential,D,trace_diagonal,Complex.re_sum]
    simp only [Complex.ofReal_re,Real.exp_sub,Real.exp_log (pos _),← sum_div,
      sum_add_distrib,m,sum_const,card_univ,nsmul_eq_mul]
    change (1 + d * ε) / _ = _
    rw [show d * ε = Real.exp r - 1 from mul_div_cancel₀ _ hd.ne',
      add_sub_cancel,div_self (Real.exp_pos _).ne']
  · simp only [mul_sub,sum_sub_distrib,← sum_mul,m,one_mul,sub_add_cancel]
    refine sum_le_sum fun i _ => ?_
    rcases (h i).eq_or_lt with a | a
    · simp [← a]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log a (le_add_of_nonneg_right he.le)) a.le


include hp in
theorem siteApprox (sp : ∑ i, p i = 1) (r : ℝ) (hr : 0 < r) :
    ∃ B : Fin n → CMat E, (∀ i, (B i).IsHermitian) ∧ (∀ i, Z (B i) = 1) ∧
      R.chi hp ≤ vNEntropy (R.density_pos p).isHermitian +
        (R.density p * site B).trace.re + r := by
  choose b z a using fun i => smooth (R.weights i) (R.wt i) (R.normalized i) r hr
  refine ⟨fun i => D (b i),fun _ => ds _,z,?_⟩
  have e (i : Fin n) : (blk (R.density p) i i * D (b i)).trace.re =
      p i * ∑ j, R.weights i j * b i j := by
    rw [R.inter hp,R.inside,Real.sqrt_mul_self (hp i).le,Matrix.smul_mul,trace_smul,
      Complex.smul_re,smul_eq_mul,D,D,diagonal_mul_diagonal,trace_diagonal,Complex.re_sum]
    simp
  rw [traceSite,R.split hp,add_assoc]
  simp only [e]
  apply add_le_add le_rfl
  have t := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (a i) (hp i).le
  simpa only [mul_add,sum_add_distrib,← Finset.sum_mul,sp,one_mul] using t

theorem normalizedToEntropy (hyp : Normalized) : EntropyBound := by
  intro n _ E _ _ _ R p hp sp K k off
  obtain ⟨U,u,b⟩ := transports R hp
  have d (i : Fin n) : (blk (R.density p) i i).trace.re = p i := by
    simp only [Matrix.trace,Matrix.diag_apply,blk,of_apply,Complex.re_sum,R.diagonal hp,
      Complex.ofReal_re,← Finset.mul_sum,R.normalized,mul_one]
  have t := payment d k off u.one b
  apply le_of_forall_pos_le_add
  intro r hr
  obtain ⟨B,h,z,a⟩ := siteApprox R hp sp r hr
  have hH := (coupled_hermitian k u.adj).add (siteHermitian h)
  have g := (upperGibbs (R.density_pos p) (R.mass hp sp) hH).trans
    (Real.log_le_log (Zpos hH) (hyp k off u h z))
  rw [Matrix.mul_add,trace_add,Complex.add_re] at g
  unfold cert
  linarith

end SignalRead.GMT
