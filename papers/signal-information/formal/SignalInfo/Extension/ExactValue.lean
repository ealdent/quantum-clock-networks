import SignalInfo.Extension.LogOptimum

noncomputable section
namespace SignalRead.Extension
open SignalRead.GMT Filter Topology SignalInfo.BlockDomination
open SignalInfo SignalLab Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {n d : ℕ} {p : Fin n → ℝ} {c : Fin n → Fin n → ℝ}
  {G : RMat (Fin n)} {M : CMat (Fin n)}

/-- Realize a complex Gram matrix, including singular matrices. -/
theorem complexRealize (hp : ∀ i, 0 < p i) (a : M.PosSemidef) (e : ∀ i, M i i = p i) :
    ∃ y : Vectors n n, SignalLab.Units y ∧ gram p y = M ∧
        info hp y = vNEntropy a.isHermitian := by
  obtain ⟨A,hA⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp a.nonneg
  let y : Vectors n n := fun i b => A b i / (Real.sqrt (p i):ℂ)
  have w : weighted p y = A := by
    ext b i
    have h : (Real.sqrt (p i):ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (hp i)).ne'
    exact mul_div_cancel₀ _ h
  have g : gram p y = M := by rw [SignalLab.gram,w]; exact hA.symm
  refine ⟨y,?_,g,(gram_info hp y).trans (congr_entropy g _ _)⟩
  intro i
  have j := (congrArg (fun B => B i i) g).trans (e i)
  change gram p y i i = _ at j
  rw [entries hp,overlap_self,Real.sqrt_mul_self (hp i).le,← Complex.ofReal_mul] at j
  exact mul_left_cancel₀ (hp i).ne' ((Complex.ofReal_inj.mp j).trans (mul_one _).symm)

theorem optimalFidelity (nn : ∀ i j, 0 ≤ G i j)
    {R : Ensemble n (Fin d)} (k : Copies R p G) (i j : Fin n) :
    Real.sqrt (p i*p j) * root (R.state i) (R.state j) = G i j := by
  obtain ⟨A,q,f,r,s,_,a⟩ := k
  have z : (D (q j)).PosSemidef := Matrix.PosSemidef.diagonal fun b =>
    Complex.le_def.mpr ⟨r j b,rfl⟩
  have l : nuclear (D (q j)) = 1 := by
    rw [nuclear,z.isHermitian.eq,CFC.sqrt_unique rfl z.nonneg,D,trace_diagonal,
      ← Complex.ofReal_sum,s,Complex.ofReal_one,Complex.one_re]
  rw [← f,← f,← crossNorm (1 : CMat (Fin d)) (by simp),← normScale (Real.sqrt_nonneg _),
    a,normScale (nn i j),l,mul_one]

theorem entropyTrace (a : M.PosSemidef) :
    vNEntropy a.isHermitian = -(cfc (fun x : ℝ => x * Real.log x) M).trace.re := by
  rw [a.isHermitian.cfc_eq]
  change _ = -(inBasis _ _).trace.re
  rw [traceBasis,Complex.ofReal_re]; rfl

theorem continuousInfo [NeZero n] (hp : ∀ i, 0 < p i) :
    Continuous (fun x : Vectors n d => info hp x) := by
  apply continuous_iff_seqContinuous.mpr
  intro v x h
  have a : Continuous (fun u : Vectors n d => gram p u) := by
    have c' : Continuous (fun u : Vectors n d => weighted p u) := by
      apply continuous_matrix
      intro i j
      simp only [weighted,of_apply]
      fun_prop
    exact c'.matrix_conjTranspose.matrix_mul c'
  have e (u : Vectors n d) := (gram_info hp u).trans (entropyTrace (gram_pos p u))
  simp only [e]
  exact (limTrace (limFun ((a.tendsto x).comp h) (gram_pos p x)
    (fun i => gram_pos p (v i)) _ Real.continuous_mul_log)).neg

def prescribed (c : Fin n → Fin n → ℝ) (J : Fin n → Fin n → Prop) (x : Vectors n d) :=
  SignalLab.Units x ∧ (∀ i j, i ≠ j → c i j ≤ closeness x i j) ∧
    ∀ i j, i ≠ j → J i j → closeness x i j = c i j

theorem compactPlans (c : Fin n → Fin n → ℝ) (J : Fin n → Fin n → Prop) :
    IsCompact {x : Vectors n d | prescribed c J x} := by
  have co (i j : Fin n) : Continuous (fun x : Vectors n d => closeness x i j) := by
    unfold closeness overlap; fun_prop
  apply (isCompact_closedBall (0 : Vectors n d) 1).of_isClosed_subset
  · simp only [prescribed,SignalLab.Units,Set.setOf_and,Set.setOf_forall]
    refine IsClosed.inter (isClosed_iInter fun i => isClosed_eq (by fun_prop) continuous_const)
      (IsClosed.inter ?_ ?_)
    · exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
        isClosed_le continuous_const (co i j)
    · exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
        isClosed_iInter fun _ => isClosed_eq (co i j) continuous_const
  intro x h
  rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro j
  have l := (single_le_sum (f := fun k => ‖x i k‖^2) (fun k _ => sq_nonneg _) (mem_univ j)).trans_eq
    (h.1 i)
  nlinarith

variable {J : Fin n → Fin n → Prop}

def planValues (hp : ∀ i, 0 < p i) (c : Fin n → Fin n → ℝ) (J : Fin n → Fin n → Prop) :=
  {s | ∃ d : ℕ, ∃ x : Vectors n d, prescribed c J x ∧ info hp x = s}

theorem planReduce (hp : ∀ i, 0 < p i) {s : ℝ} (y : s ∈ planValues hp c J) :
    ∃ x : Vectors n n, prescribed c J x ∧ info hp x = s := by
  obtain ⟨d,z,h,rfl⟩ := y
  obtain ⟨x,u,g,t⟩ := complexRealize hp (gram_pos p z) (SignalLab.diag hp z h.1)
  have e (i j : Fin n) : closeness x i j = closeness z i j := by
    apply mul_left_cancel₀ (Real.sqrt_pos.mpr (mul_pos (hp i) (hp j))).ne'
    rw [closeness,closeness,← gram_norm hp,← gram_norm hp,g]
  exact ⟨x,⟨u,fun i j k => (h.2.1 i j k).trans_eq (e i j).symm,
    fun i j k l => (e i j).trans (h.2.2 i j k l)⟩,t.trans (gram_info hp z).symm⟩

theorem planMax [NeZero n] (hp : ∀ i, 0 < p i) (h : (planValues hp c J).Nonempty) :
    IsGreatest (planValues hp c J) (sSup (planValues hp c J)) := by
  obtain ⟨_,b⟩ := h
  obtain ⟨x,y,_⟩ := planReduce hp b
  obtain ⟨z,u,r⟩ := (compactPlans c J).exists_isMaxOn ⟨x,y⟩ (continuousInfo hp).continuousOn
  have t : IsGreatest (planValues hp c J) (info hp z) := by
    refine ⟨⟨_,z,u,rfl⟩,?_⟩
    intro s m
    obtain ⟨w,a,rfl⟩ := planReduce hp m
    exact r a
  rw [t.csSup_eq]
  exact t

end SignalRead.Extension
