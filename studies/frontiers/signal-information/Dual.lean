import Frontiers.signal_information.extensions.Ensemble

/-! Exact primal-dual certificates. They apply to any real
nonnegative overlap thresholds satisfying the displayed hypotheses
and do not require a prescribed choice of dimension for competitors. -/
namespace SignalLab
open SignalInfo Matrix Finset NormedSpace
open scoped ComplexOrder
noncomputable section

variable {n : ℕ} {p : Fin n → ℝ} {c : Fin n → Fin n → ℝ}

def price (p : Fin n → ℝ) (c : Fin n → Fin n → ℝ) (K : RMat (Fin n)) :=
  (∑ i, p i * K i i) +
    ∑ i, ∑ j, if i ≠ j then K i j * (Real.sqrt (p i * p j) * c i j) else 0

def cert (p : Fin n → ℝ) (c : Fin n → Fin n → ℝ) (K : RMat (Fin n)) :=
  Real.log (exp ℝ K).trace - price p c K

theorem tr_one (sp : ∑ i, p i = 1)
    {G : RMat (Fin n)} (h : G ∈ Feasible p c) : G.trace = 1 := by
  simp only [Matrix.trace,diag_apply,h.2.1,sp]

theorem log_trace {G : RMat (Fin n)} (h : G.IsHermitian) :
    (G * matLog h).trace = -vNEntropy (toComplex_isHermitian h) := by
  let U : RMat (Fin n) := h.eigenvectorUnitary
  have u : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp h.eigenvectorUnitary.property
  have e : G = U * diagonal h.eigenvalues * Uᴴ := by
    simpa [U, Matrix.star_eq_conjTranspose] using h.spectral_theorem
  have m : G * matLog h = U * diagonal (fun i => h.eigenvalues i * Real.log (h.eigenvalues i)) * Uᴴ := by
    conv_lhs => lhs; rw [e]
    unfold matLog
    change (U * _ * Uᴴ) * (U * _ * Uᴴ) = _
    rw [Matrix.mul_assoc,← Matrix.mul_assoc Uᴴ, ← Matrix.mul_assoc Uᴴ,u, Matrix.one_mul,
      Matrix.mul_assoc U, ← Matrix.mul_assoc (diagonal _), diagonal_mul_diagonal,
      ← Matrix.mul_assoc]
  rw [m,trace_mul_cycle,u,Matrix.one_mul,trace_diagonal,vNEntropy_toComplex_eq,neg_neg]

theorem priced {G K : RMat (Fin n)} (a : ∀ i, G i i = p i) (s : K.IsHermitian)
    (tight : ∀ i j, i ≠ j → K i j * (G i j - Real.sqrt (p i * p j) * c i j) = 0) :
    (G * K).trace = price p c K := by
  rw [price,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [diag_apply, Matrix.mul_apply]
  conv_rhs =>
    lhs
    rw [← Fintype.sum_ite_eq i (fun j => p i * K i j)]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  by_cases h : i = j
  · subst j; simp [a]
  · have e : K j i = K i j := by simpa using s.apply i j
    rw [e,if_neg h,if_pos h,zero_add]
    linarith [tight i j h]

theorem exact_price {G : RMat (Fin n)} (h : G ∈ Feasible p c)
    (sp : ∑ i, p i = 1) (pos : ∀ i, 0 < h.1.isHermitian.eigenvalues i)
    (tight : ∀ i j, i ≠ j → matLog h.1.isHermitian i j *
      (G i j - Real.sqrt (p i * p j) * c i j) = 0) :
    cert p c (matLog h.1.isHermitian) = seriesEntropy G := by
  have t := tr_one sp h
  rw [cert, exp_matLog _ pos,t,Real.log_one,← priced h.2.1 (matLog_isHermitian _) tight,
    log_trace,zero_sub,neg_neg,seriesEntropy_eq_vNEntropy h.1 t]

variable [NeZero n]

theorem pure_bound {K : RMat (Fin n)} (h : K.IsHermitian)
    (off : ∀ i j, i ≠ j → 0 ≤ K i j)
    (hp : ∀ i, 0 < p i) (sp : ∑ i, p i = 1)
    {d : ℕ} (x : Vectors n d) (unit : Units x)
    (bounds : ∀ i j, i ≠ j → c i j ≤ ‖overlap x i j‖) :
    info hp x ≤ cert p c K := by
  have tr : (gram p x).trace = 1 := by simp [Matrix.trace,diag hp x unit, ← Complex.ofReal_sum,sp]
  have w := dual_certificate (gram_pos p x) tr K h off
    (fun i j => Real.sqrt (p i * p j) * c i j) (by
      intro i j ne
      rw [gram_norm hp]
      exact mul_le_mul_of_nonneg_left (bounds i j ne) (Real.sqrt_nonneg _))
  rw [gram_info hp,cert,price,← sub_sub]
  simpa only [diag hp x unit,Complex.ofReal_re] using w

/-- A maximizing matrix supplies an exact certificate for the
prescribed edge bounds. -/
theorem certificate (hp : ∀ i, 0 < p i) (sp : ∑ i, p i = 1)
    (sym : ∀ i j, c i j = c j i) (lt : ∀ i j, i ≠ j → c i j < 1) :
    ∃ G ∈ Feasible p c, ∃ K : RMat (Fin n), K.IsHermitian ∧
      (∀ i j, i ≠ j → 0 ≤ K i j) ∧ cert p c K = seriesEntropy G ∧
      (∀ H ∈ Feasible p c, seriesEntropy H ≤ seriesEntropy G) := by
  obtain ⟨A,a,_⟩ := feasible_strict_point hp lt
  obtain ⟨G,h,b⟩ := (feasible_isCompact (c := c) hp sp).exists_isMaxOn ⟨A,a⟩
    (seriesEntropy_continuousOn sp)
  have z : ∀ H ∈ Feasible p c, seriesEntropy H ≤ seriesEntropy G := fun _ m => b m
  obtain ⟨pos,off,tight,_⟩ := maximizer_kkt hp sp sym lt h z
  exact ⟨G,h,_,matLog_isHermitian _,off,exact_price h sp pos tight,z⟩

end
end SignalLab
