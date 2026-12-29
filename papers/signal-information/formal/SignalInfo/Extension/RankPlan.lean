import SignalInfo.Extension.PathOpt

noncomputable section
namespace SignalRead.Extension
open SignalRead.GMT Filter Topology SignalInfo.BlockDomination
open SignalInfo SignalLab Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {n d : ℕ} {p : Fin n → ℝ} {c : Fin n → Fin n → ℝ}
  {G : RMat (Fin n)} {M : CMat (Fin n)}

theorem thinGram (a : M.PosSemidef) (r : M.rank ≤ d) :
    ∃ A : Matrix (Fin d) (Fin n) ℂ, Aᴴ * A = M := by
  classical
  let q := a.isHermitian.eigenvalues
  let S := {i // q i ≠ 0}
  have u : Fintype.card S ≤ Fintype.card (Fin d) := by
    rw [Fintype.card_fin]
    rwa [a.isHermitian.rank_eq_card_non_zero_eigs] at r
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le u
  let J : Matrix (Fin d) S ℂ := Matrix.of fun i j => if i = e j then 1 else 0
  have j : Jᴴ * J = 1 := by
    ext i k
    simp [J,Matrix.mul_apply,one_apply,eq_comm]
  let P := includeQ q
  have z : (D q).PosSemidef := Matrix.PosSemidef.diagonal
    fun i => Complex.le_def.mpr ⟨a.eigenvalues_nonneg i,rfl⟩
  have t : D q = P * (Pᴴ * D q * P) * Pᴴ := supported z q (by simp [D])
  obtain ⟨A,hA⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp
    (z.conjTranspose_mul_mul_same P).nonneg
  let U := a.isHermitian.eigenvectorUnitary.val
  refine ⟨J * A * Pᴴ * Uᴴ,?_⟩
  conv_rhs => rw [spec a.isHermitian]
  change _ = U * D q * Uᴴ
  rw [t,hA,conjTranspose_mul,conjTranspose_mul,conjTranspose_mul,
    conjTranspose_conjTranspose,conjTranspose_conjTranspose,Matrix.star_eq_conjTranspose]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Jᴴ J,j,Matrix.one_mul]

def rankPlans (p : Fin n → ℝ) (c : Fin n → Fin n → ℝ) (d : ℕ) :=
  {M : CMat (Fin n) | M.PosSemidef ∧ (∀ i, M i i = p i) ∧
    (∀ i j, i ≠ j → Real.sqrt (p i*p j)*c i j ≤ ‖M i j‖) ∧ M.rank ≤ d}

/-- Section 7. Exact feasible set, with no restriction on complex phases. -/
theorem rankIff (hp : ∀ i, 0 < p i) :
    M ∈ rankPlans p c d ↔ ∃ x : Vectors n d,
      prescribed c (fun _ _ => False) x ∧ gram p x = M := by
  constructor
  · rintro ⟨a,e,b,r⟩
    obtain ⟨A,hA⟩ := thinGram a r
    let y : Vectors n d := fun i k => A k i / (Real.sqrt (p i):ℂ)
    have w : weighted p y = A := by
      ext k i
      exact mul_div_cancel₀ _ (by exact_mod_cast (Real.sqrt_pos.mpr (hp i)).ne')
    have g : gram p y = M := by rw [SignalLab.gram,w,hA]
    refine ⟨y,⟨?_,?_,by simp⟩,g⟩
    · intro i
      have j : gram p y i i = p i := by rw [g,e]
      rw [entries hp,overlap_self,Real.sqrt_mul_self (hp i).le,← Complex.ofReal_mul] at j
      exact mul_left_cancel₀ (hp i).ne' ((Complex.ofReal_inj.mp j).trans (mul_one _).symm)
    intro i j l
    apply le_of_mul_le_mul_left _ (Real.sqrt_pos.mpr (mul_pos (hp i) (hp j)))
    rw [closeness,← gram_norm hp,g]; exact b i j l
  rintro ⟨x,h,rfl⟩
  refine ⟨gram_pos _ _,SignalLab.diag hp x h.1,?_,?_⟩
  · intro i j l
    rw [gram_norm hp]
    exact mul_le_mul_of_nonneg_left (h.2.1 i j l) (Real.sqrt_nonneg _)
  rw [SignalLab.gram,rank_conjTranspose_mul_self]
  simpa using rank_le_card_height (weighted p x)

theorem rankMaximum [NeZero n] (hp : ∀ i, 0 < p i) (h : (rankPlans p c d).Nonempty) :
    ∃ x : Vectors n d, prescribed c (fun _ _ => False) x ∧
      IsGreatest {s | ∃ A, ∃ a : A ∈ rankPlans p c d,
        vNEntropy a.1.isHermitian = s} (info hp x) := by
  obtain ⟨M,m⟩ := h
  obtain ⟨y,r,_⟩ := (rankIff hp).mp m
  obtain ⟨x,u,b⟩ := (compactPlans _ _).exists_isMaxOn ⟨y,r⟩ (continuousInfo hp).continuousOn
  refine ⟨x,u,⟨⟨_,(rankIff hp).mpr ⟨x,u,rfl⟩,(gram_info hp x).symm⟩,?_⟩⟩
  rintro _ ⟨A,a,rfl⟩
  obtain ⟨z,t,rfl⟩ := (rankIff hp).mp a
  exact (gram_info hp z).symm.le.trans (b t)

end SignalRead.Extension
