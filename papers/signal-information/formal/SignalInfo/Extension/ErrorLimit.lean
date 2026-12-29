import SignalInfo.Extension.LogTail

noncomputable section
namespace SignalRead.Extension
open SignalRead.GMT Filter Topology SignalInfo.BlockDomination
open SignalInfo SignalLab Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {n : ℕ} {E : Type} [Fintype E] [DecidableEq E]

open scoped InnerProductSpace
open ContinuousLinearMap
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable {b : HilbertBasis ℕ ℂ H} {A : H →L[ℂ] H}

theorem liftTrace (b : HilbertBasis ℕ ℂ H) {m : ℕ} (M : CMat (Fin m)) :
    diagTrace b (liftHom b m M) = M.trace.re := by
  have iden : cornerOp b (1 : H →L[ℂ] H) m = 1 := by
    ext i j
    simp [cornerOp,sectionOf,Matrix.one_apply,orthonormal_iff_ite.mp b.orthonormal,Fin.val_inj]
  simpa only [iden,mul_one,one_mul] using liftPair b M (1 : H →L[ℂ] H)

theorem liftPos (b : HilbertBasis ℕ ℂ H) (a : 0 ≤ A) (m : ℕ) :
    0 ≤ liftHom b m (cornerOp b A m) := by
  rw [liftCorner]
  obtain ⟨X,e⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp a
  rw [e]
  simpa only [StarMul.star_mul,projStar,mul_assoc] using star_mul_self_nonneg (X * projOp b m)

theorem liftBound (b : HilbertBasis ℕ ℂ H) (a : 0 ≤ A) (m i : ℕ) :
    (⟪b i,liftHom b m (cornerOp b A m) (b i)⟫_ℂ).re ≤ (⟪b i,A (b i)⟫_ℂ).re := by
  have e : adjoint (projOp b m) = projOp b m := projStar b m
  rw [liftCorner,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
    ← adjoint_inner_left (projOp b m),e,projBasis]
  split
  · exact le_rfl
  · simpa using evalPos a (b i)

theorem errorLimit (a : 0 ≤ A) (t : HS b (CFC.sqrt A))
    (s : Summable (fun i => (⟪b i,A (b i)⟫_ℂ).re)) {r : ℝ} (h : 0 < r) :
    Tendsto (fun m => r * (cfc (resolventLog r) (cornerOp b A m)).trace.re)
      atTop (𝓝 (diagTrace b (errorOp A r))) := by
  let M := fun m => liftHom b m (cornerOp b A m)
  have l : Tendsto (fun m => errorOp (M m) r) atTop (𝓝 (errorOp A r)) := by
    have u := (cfcLimit a t (resolventCont h) (resolventZero r)).const_smul r
    refine u.congr' (Eventually.of_forall fun m => ?_)
    rw [liftCfc b (show (cornerOp b A m).PosSemidef from sectionPos a _) (resolventCont h)
      (resolventZero r)]
    rfl
  have e := dominatedTrace s l (Eventually.of_forall fun m i =>
    ⟨evalPos (errorOrder (liftPos b a m) h).1 _,
      (evalMono (errorOrder (liftPos b a m) h).2 _).trans (liftBound b a m i)⟩)
  refine e.congr' (Eventually.of_forall fun m => ?_)
  rw [errorOp,← liftCfc b (show (cornerOp b A m).PosSemidef from sectionPos a _)
     (resolventCont h) (resolventZero r)]
  simp only [diagTrace,ContinuousLinearMap.smul_apply,← Complex.coe_smul,
    inner_smul_right,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,tsum_mul_left]
  exact congrArg (r * ·) (liftTrace b _)

end SignalRead.Extension
