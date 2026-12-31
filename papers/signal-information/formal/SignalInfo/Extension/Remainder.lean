import SignalInfo.Extension.Extension

noncomputable section
namespace SignalRead.Extension
open SignalRead.GMT Filter Topology SignalInfo.BlockDomination
open SignalInfo SignalLab Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {n : ℕ} {E : Type} [Fintype E] [DecidableEq E]

/-- Gibbs state of the Hamiltonian on the actual support. -/
def omegaState (H : CMat E) := exp ℝ (H + (-Real.log (Z H)) • 1)

theorem omegaFormula {H : CMat E} (h : H.IsHermitian) [Nonempty E] :
    omegaState H = (Z H)⁻¹ • exp ℝ H := by
  rw [omegaState,translated,Real.exp_neg,Real.exp_log (Zpos h)]

theorem omegaPD {H : CMat E} (h : H.IsHermitian) : (omegaState H).PosDef :=
  expDef (h.add (by simp [IsHermitian]))

theorem omegaTr [Nonempty E] {H : CMat E} (h : H.IsHermitian) :
    (omegaState H).trace = 1 := by
  have a : (exp ℝ H).trace = (Z H : ℂ) :=
    Complex.ext rfl (Complex.pos_iff.mp (expDef h).trace_pos).2.symm
  rw [omegaFormula h,trace_smul,a,Complex.real_smul,← Complex.ofReal_mul,
    inv_mul_cancel₀ (Zpos h).ne',Complex.ofReal_one]

theorem gibbsRemainder [Nonempty E] {X H : CMat E} (x : X.PosSemidef) (tr : X.trace = 1)
    (h : H.IsHermitian) :
    let d := relative x (omegaPD h).posSemidef
    0 ≤ d ∧ d = Real.log (Z H) - vNEntropy x.isHermitian - (X * H).trace.re := by
  have l : logSupport (omegaPD h).posSemidef = H + (-Real.log (Z H)) • 1 :=
    logExp (h.add (by simp [IsHermitian]))
  dsimp only [relative]
  rw [l,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_one,trace_add,trace_smul,tr,omegaTr h,
    Complex.add_re,Complex.smul_re,smul_eq_mul,Complex.one_re]
  constructor
  · linarith [upperGibbs x tr h]
  · ring

def includeQ (q : E → ℝ) : Matrix E {i : E // q i ≠ 0} ℂ :=
  Matrix.of fun a b => if a = b.val then 1 else 0

theorem includeIso (q : E → ℝ) : (includeQ q)ᴴ * includeQ q = 1 := by
  ext i j
  simp [includeQ,Matrix.mul_apply,one_apply,Subtype.val_inj,eq_comm]

theorem supported {X : CMat E} (x : X.PosSemidef) (q : E → ℝ)
    (z : ∀ i, q i = 0 → X i i = 0) :
    X = includeQ q * ((includeQ q)ᴴ * X * includeQ q) * (includeQ q)ᴴ := by
  let J := includeQ q
  have col (i : E) (h : q i = 0) (j : E) : X j i = 0 := by
    let v : E → ℂ := Pi.single i 1
    have e : star v = v := by ext a; simp [v,Pi.single_apply]
    have d : star v ⬝ᵥ X *ᵥ v = 0 := by simp [e,v,z i h]
    simpa [v] using congrFun ((x.dotProduct_mulVec_zero_iff v).mp d) j
  have f : X * J * Jᴴ = X := by
    ext a b
    by_cases h : q b = 0
    · have t (i : {i // q i ≠ 0}) : b ≠ i.val := fun e => i.property (e ▸ h)
      simp [Matrix.mul_apply,J,includeQ,t,col b h]
    have t (i : {i // q i ≠ 0}) : b = i.val ↔ (⟨b,h⟩ : {i // q i ≠ 0}) = i :=
      ⟨fun e => Subtype.ext e,fun e => congrArg Subtype.val e⟩
    simp [Matrix.mul_apply,J,includeQ,t]
  have g := congrArg Matrix.conjTranspose f
  rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,x.isHermitian.eq] at g
  change X = J * (Jᴴ * X * J) * Jᴴ
  rw [← Matrix.mul_assoc, g,f]

end SignalRead.Extension
