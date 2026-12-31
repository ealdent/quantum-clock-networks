import SignalInfo.Extension.Lindblad

noncomputable section
namespace SignalRead.Extension
open SignalRead.GMT Filter Topology SignalInfo.BlockDomination
open SignalInfo SignalLab Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {n : ℕ} {E : Type} [Fintype E] [DecidableEq E]

open scoped InnerProductSpace
open ContinuousLinearMap
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def proj (x : H) : H →L[ℂ] H := (innerSL ℂ x).smulRight x

omit [CompleteSpace H] in
theorem projAt (x y : H) : proj x y = ⟪x,y⟫_ℂ • x := rfl

theorem projPos (x : H) : 0 ≤ proj x := by
  rw [nonneg_iff_isPositive,ContinuousLinearMap.isPositive_iff_complex]
  intro v
  rw [projAt,inner_smul_left,← Complex.normSq_eq_conj_mul_self]
  change ((Complex.normSq _ : ℂ).re : ℂ) = _ ∧ 0 ≤ (Complex.normSq _ : ℂ).re
  simp [Complex.normSq_nonneg]

omit [CompleteSpace H] in
theorem projId {x : H} (u : ⟪x,x⟫_ℂ = 1) : proj x * proj x = proj x := by
  ext y
  rw [ContinuousLinearMap.mul_apply,projAt,projAt,inner_smul_right,u,mul_one]

theorem projModulus {x y : H} (u : ⟪x,x⟫_ℂ = 1) (v : ⟪y,y⟫_ℂ = 1) :
    modulus (CFC.sqrt (proj x) * CFC.sqrt (proj y)) = ‖⟪x,y⟫_ℂ‖ • proj y := by
  rw [show CFC.sqrt (proj x) = proj x from CFC.sqrt_unique (projId u) (projPos x),
    show CFC.sqrt (proj y) = proj y from CFC.sqrt_unique (projId v) (projPos y)]
  apply CFC.sqrt_unique _ (smul_nonneg (norm_nonneg _) (projPos _))
  rw [StarMul.star_mul,((nonneg_iff_isPositive _).mp (projPos y)).isSelfAdjoint.star_eq,
    ((nonneg_iff_isPositive _).mp (projPos x)).isSelfAdjoint.star_eq,← mul_assoc,
    mul_assoc (proj y),projId u,smul_mul_assoc,mul_smul_comm,projId v,smul_smul,← sq]
  ext w
  rw [ContinuousLinearMap.smul_apply,← Complex.coe_smul,Complex.sq_norm,
    Complex.normSq_eq_conj_mul_self,inner_conj_symm,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.mul_apply,projAt,projAt,projAt,inner_smul_right,inner_smul_right,
    smul_smul]
  congr 1
  ring

variable (b : HilbertBasis ℕ ℂ H) {x : Vectors n n}

def embedVec (x : Vectors n n) (i : Fin n) : H := ∑ j, x i j • b j

omit [CompleteSpace H] in
theorem embedOverlap (x : Vectors n n) (i j : Fin n) :
    ⟪embedVec b x i,embedVec b x j⟫_ℂ = overlap x i j := by
  exact (b.orthonormal.comp (fun a : Fin n => a.val) Fin.val_injective).inner_sum
    (x i) (x j) univ

omit [CompleteSpace H] in
theorem embedUnit (u : SignalLab.Units x) (i : Fin n) :
    ⟪embedVec b x i,embedVec b x i⟫_ℂ = 1 := by
  rw [embedOverlap,overlap_self,u,Complex.ofReal_one]

def embedPure (u : SignalLab.Units x) (i : Fin n) : State b where
  op := proj (embedVec b x i)
  pos := projPos _
  mass := by
    have h := Complex.hasSum_re (b.hasSum_inner_mul_inner (embedVec b x i) (embedVec b x i))
    rw [embedUnit b u i,Complex.one_re] at h
    simpa only [projAt,inner_smul_right] using h

theorem embedRoot (u : SignalLab.Units x) (i j : Fin n) :
    traceRoot (embedPure b u i) (embedPure b u j) = fidelities (pureSignals u) i j := by
  unfold traceRoot
  rw [show (embedPure b u i).op = proj (embedVec b x i) from rfl,
    show (embedPure b u j).op = proj (embedVec b x j) from rfl,
    projModulus (embedUnit b u i) (embedUnit b u j),embedOverlap,fidelities,pure_root]
  have t := ((embedPure b u j).mass.mul_left ‖overlap x i j‖).tsum_eq
  simpa [diagTrace,ContinuousLinearMap.smul_apply,← Complex.coe_smul,inner_smul_right,
    embedPure,closeness] using t

end SignalRead.Extension
