import SignalInfo.Extension.GoldenGauge
import SignalInfo.Extension.Copies

noncomputable section
namespace SignalRead.Extension
open SignalRead.GMT Filter Topology
open SignalInfo Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {E : Type} [Fintype E] [DecidableEq E]

open SignalInfo.BlockDomination SignalLab
variable {n : ℕ} {p : Fin n → ℝ} {c : Fin n → Fin n → ℝ}
  {K G : RMat (Fin n)} {R : Ensemble n E} {U : Blocks (Fin n) E}
  {q : Fin n → E → ℝ}

variable {M : RMat (Fin n)} {i j l : Fin n} {V W : CMat E}

variable [Nonempty E]

/-- Shift both kernels by the same scalar, use closed returns to
identify the transported blocks, then cancel the shift. -/
theorem goldenAlignment (hp : ∀ i, 0 < p i) (k : K.IsHermitian)
    (off : Off K) (e : exp ℝ K = G) (diag : ∀ i, G i i = p i)
    (u : EdgeData K U R.weights)
    (h : ∀ i j, blk (R.density p) i j = exp ℝ (coupled K U) i j * D (R.weights j)) :
    ∃ (r : Fin n → Fin n) (V : Fin n → CMat E),
      RootGauge K U R.weights r V ∧
      (∀ i j, G i j ≠ 0 → r i = r j) ∧
      ∀ i j, (V i)ᴴ * blk (R.density p) i j * V j = G i j • D (R.weights (r j)) := by
  obtain ⟨s,f⟩ := shifted K
  let M := K + s • (1 : RMat (Fin n))
  have m (i j) : 0 ≤ M i j := f i j (or_iff_not_imp_right.mpr (off i j))
  have sym : M.IsHermitian := k.add (by simp [IsHermitian])
  have em : exp ℝ M = Real.exp s • G := by rw [translated,e]
  have lift : exp ℝ (coupled M U) = Real.exp s • exp ℝ (coupled K U) := by
    have t : coupled M U = coupled K U + s • 1 := by
      ext i j : 1
      by_cases ij : i = j
      · subst j; simp [M,coupled,u.one,add_smul]
      simp [M,coupled,ij]
    rw [t,shiftBlock]
  let X := Real.exp s • R.density p
  have d (i j) : blk X i j = Real.exp s • blk (R.density p) i j := rfl
  have a (i j) : blk X i j = exp ℝ (coupled M U) i j * D (R.weights j) := by
    rw [d,h,lift,Matrix.smul_apply,Matrix.smul_mul]
  have b (i) : blk X i i = exp ℝ M i i • D (R.weights i) := by
    rw [d,R.inter hp,R.inside,Real.sqrt_mul_self (hp i).le,em,Matrix.smul_apply,
      diag,smul_eq_mul,smul_smul]
  have nz (i j) (l : i ≠ j) : M i j = K i j := by simp [M,l]
  have t : EdgeData M U R.weights := by
    refine ⟨u.one,u.adj,u.small,?_⟩
    intro i j p
    by_cases l : i = j
    · subst j; simp [u.one]
    exact u.move i j (by rwa [nz _ _ l] at p)
  obtain ⟨r,V,v,c,w⟩ := goldenGauge m sym t (fun i => (a i i).symm.trans (b i))
  refine ⟨r,V,⟨v.out,v.inward,v.transport,?_,?_⟩,?_,?_⟩
  · intro i j l p
    exact v.edge i j l (by rwa [nz _ _ l])
  · intro i j l p
    exact v.onEdge i j l (by rwa [nz _ _ l])
  · intro i j ne
    apply c
    rw [em,Matrix.smul_apply,smul_eq_mul]
    exact mul_ne_zero (Real.exp_pos s).ne' ne
  intro i j
  have g := w i j
  rw [← a,d,Matrix.mul_smul,Matrix.smul_mul,em,Matrix.smul_apply,smul_eq_mul,← smul_smul] at g
  exact smul_right_injective (CMat E) (Real.exp_pos s).ne' g

/-- The projected edge system of *any* saturated polar choice inherits
intertwining from Golden--Thompson equality. -/
theorem goldenFrames [NeZero n] (hp : ∀ i, 0 < p i) (sp : ∑ i, p i = 1)
    (k : K.IsHermitian) (off : Off K) (tr : (exp ℝ K).trace = 1)
    (ob : obeys R c) (eq : R.chi hp = cert p c K) (u : PolarEdges R p U)
    (e : exp ℝ K = G) (diag : ∀ i, G i i = p i) :
    ∃ (r : Fin n → Fin n) (V : Fin n → CMat E),
      RootGauge K (cutEdges R.weights U) R.weights r V ∧
      (∀ i j, G i j ≠ 0 → r i = r j) ∧
      ∀ i j, (V i)ᴴ * blk (R.density p) i j * V j = G i j • D (R.weights (r j)) := by
  obtain ⟨_,_,_,comm,h⟩ := goldenOptimal hp sp k off tr ob eq u
  refine goldenAlignment hp k off e diag
    ⟨cutOne _ _,cutAdj _ u.adj,?_,fun i j p => goldenEdges comm i j p.ne'⟩ (goldenBlocks h)
  intro i j
  by_cases l : i = j
  · subst j; rw [cutOne,norm_one]
  exact cutSmall _ u.small i j l

/-- The support-to-support polar maps are unitary on every active
edge. The identities here are the two support projections in padded
coordinates, with no assumption on the remaining polar directions. -/
theorem goldenActive [NeZero n] (hp : ∀ i, 0 < p i) (sp : ∑ i, p i = 1)
    (sym : ∀ i j, c i j = c j i) (lt : ∀ i j, i ≠ j → c i j < 1)
    (g : G ∈ Feasible p c) (best : ∀ H ∈ Feasible p c, seriesEntropy H ≤ seriesEntropy G)
    (ob : obeys R c) (eq : R.chi hp = seriesEntropy G) (u : PolarEdges R p U)
    (i j : Fin n) (ne : i ≠ j) (active : 0 < matLog g.1.isHermitian i j) :
    let W := liveProj (R.weights i) * U i j * liveProj (R.weights j)
    W * Wᴴ = liveProj (R.weights i) ∧ Wᴴ * W = liveProj (R.weights j) ∧
      Wᴴ * D (R.weights i) * W = D (R.weights j) := by
  intro W
  obtain ⟨pos,off,tight,_⟩ := maximizer_kkt hp sp sym lt g best
  have e := exp_matLog _ pos
  obtain ⟨_,_,v,_,_⟩ := goldenFrames hp sp (matLog_isHermitian _) off
    (by rw [e,tr_one sp g]) ob (eq.trans (exact_price g sp pos tight).symm) u e g.2.1
  obtain ⟨a,b,d⟩ := v.onEdge i j ne active
  have l : cutEdges R.weights U i j = W := if_neg ne
  rw [l] at a b d
  have f : Wᴴ * liveProj (R.weights i) = Wᴴ := by
    simp only [W,conjTranspose_mul,(liveHerm _).eq,Matrix.mul_assoc,liveIdem]
  have r : W * liveProj (R.weights j) = W := by unfold W; rw [Matrix.mul_assoc _ (liveProj _),liveIdem]
  rw [Matrix.mul_assoc,f] at a
  rw [Matrix.mul_assoc,r] at b
  exact ⟨a,b,d⟩

end SignalRead.Extension
