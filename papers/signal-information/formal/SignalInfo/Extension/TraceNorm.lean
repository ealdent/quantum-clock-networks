import SignalInfo.Extension.States

noncomputable section
namespace SignalRead.Extension
open SignalRead.GMT Filter Topology SignalInfo.BlockDomination
open SignalInfo SignalLab Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {n : ℕ} {E : Type} [Fintype E] [DecidableEq E]

open scoped InnerProductSpace
open ContinuousLinearMap
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable {b : HilbertBasis ℕ ℂ H}

/-- The value is Tr |sqrt X sqrt Y|. Convergence and a maximizing
joint purification kernel are proved below. -/
def traceRoot (X Y : State b) :=
  diagTrace b (modulus (CFC.sqrt X.op * CFC.sqrt Y.op))

theorem saRoot (A : H →L[ℂ] H) : adjoint (CFC.sqrt A) = CFC.sqrt A :=
  ((nonneg_iff_isPositive _).mp (CFC.sqrt_nonneg A)).isSelfAdjoint

theorem overlapTrace (X Y : State b) (C : H →L[ℂ] H) :
    HasSum (fun i => (⟪C (CFC.sqrt X.op (b i)),CFC.sqrt Y.op (b i)⟫_ℂ).re)
      (diagTrace b (C * (CFC.sqrt X.op * CFC.sqrt Y.op))) := by
  rw [← mul_assoc]
  apply (traceSwap Y.hs (X.hs.left C)).congr_fun
  intro i
  rw [ContinuousLinearMap.mul_apply,← adjoint_inner_left (CFC.sqrt Y.op),saRoot,
    ← inner_conj_symm (𝕜 := ℂ),Complex.conj_re]

theorem traceRootWitness (X Y : State b) :
    ∃ C : H →L[ℂ] H, ‖C‖ ≤ 1 ∧
    HasSum (fun i => (⟪C (CFC.sqrt X.op (b i)),CFC.sqrt Y.op (b i)⟫_ℂ).re) (traceRoot X Y) := by
  obtain ⟨C,c,h⟩ := polarFactor (CFC.sqrt X.op * CFC.sqrt Y.op)
  have e : C * (CFC.sqrt X.op * CFC.sqrt Y.op) = modulus (CFC.sqrt X.op * CFC.sqrt Y.op) :=
    ContinuousLinearMap.ext h
  exact ⟨C,c,by simpa only [e,traceRoot] using overlapTrace X Y C⟩

theorem traceRootSeries (X Y : State b) :
    HasSum (fun i => (⟪b i,modulus (CFC.sqrt X.op * CFC.sqrt Y.op) (b i)⟫_ℂ).re)
      (traceRoot X Y) := by
  let A := CFC.sqrt X.op
  let B := CFC.sqrt Y.op
  obtain ⟨C,c,h⟩ := polarFactor (A * B)
  have e : C * A * B = modulus (A * B) := by
    rw [mul_assoc]; exact ContinuousLinearMap.ext h
  have s := (traceSwap (X.hs.left C) Y.hs).summable
  unfold traceRoot diagTrace
  apply Summable.hasSum
  exact s.congr (fun i => by rw [← show C * A * B = modulus
    (CFC.sqrt X.op * CFC.sqrt Y.op) from e,ContinuousLinearMap.mul_apply]; rfl)

theorem traceKernel (X Y : State b) :
    ∃ w, Joint (coordinates X) (coordinates Y) w ∧
      HasSum (fun i => (w i i).re) (traceRoot X Y) := by
  obtain ⟨C,c,e⟩ := traceRootWitness X Y
  exact ⟨_,jointContraction X Y c,e⟩

end SignalRead.Extension
