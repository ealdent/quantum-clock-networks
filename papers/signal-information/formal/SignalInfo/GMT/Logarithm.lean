import SignalInfo.GMT.Gibbs

noncomputable section
namespace SignalRead.GMT
open SignalInfo SignalLab Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {n : ℕ} {E : Type} [Fintype E] [DecidableEq E]

/-- Switching eigenbases preserves spectral functions, also at degeneracies. -/
theorem spectralCongr (V W : Frame E) (x y : E → ℝ)
    (e : inBasis V x = inBasis W y) (f : ℝ → ℝ) :
    inBasis V (f ∘ x) = inBasis W (f ∘ y) := by
  let P := V.valᴴ * W.val
  have a : D x * P = P * D y := by
    have t := congrArg (fun M => V.valᴴ * M * W.val) e
    dsimp only [inBasis] at t
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,left,Matrix.one_mul,Matrix.mul_assoc,
      Matrix.mul_assoc _ _ W.val,Matrix.mul_assoc _ W.valᴴ W.val,left,Matrix.mul_one,
      ← Matrix.mul_assoc V.valᴴ W.val] at t
    exact t
  have b : D (f ∘ x) * P = P * D (f ∘ y) := by
    ext i j
    have t := congrArg (fun M => M i j) a
    simp only [D,diagonal_mul,mul_diagonal,Function.comp_apply] at t ⊢
    by_cases h : P i j = 0
    · simp [h]
    rw [mul_comm (P i j)] at t
    rw [Complex.ofReal_inj.mp (mul_right_cancel₀ h t),mul_comm]
  have t := congrArg (fun M => V.val * M * W.valᴴ) b
  dsimp only [P] at t
  simp only [← Matrix.mul_assoc,right,Matrix.one_mul] at t
  rw [Matrix.mul_assoc _ W.val W.valᴴ,right,Matrix.mul_one] at t
  exact t

def logState {ρ : CMat E} (h : ρ.PosDef) : CMat E :=
  inBasis h.isHermitian.eigenvectorUnitary (Real.log ∘ h.isHermitian.eigenvalues)

theorem expLog {ρ : CMat E} (h : ρ.PosDef) : exp ℝ (logState h) = ρ := by
  let V := h.isHermitian.eigenvectorUnitary
  let u : (CMat E)ˣ := ⟨V.val,V.valᴴ,right V,left V⟩
  have a := exp_units_conj ℝ u (D (Real.log ∘ h.isHermitian.eigenvalues))
  rw [exponential] at a
  simp only [Function.comp_apply,Real.exp_log (h.eigenvalues_pos _)] at a
  exact a.trans (spec h.isHermitian).symm

theorem logExp {H : CMat E} (k : H.IsHermitian) : logState (expDef k) = H := by
  have h := (expDef k).isHermitian
  have t := spectralCongr h.eigenvectorUnitary k.eigenvectorUnitary h.eigenvalues
    (fun i => Real.exp (k.eigenvalues i)) ((spec h).symm.trans (exp_spec k)) Real.log
  have e : Real.log ∘ (fun i => Real.exp (k.eigenvalues i)) = k.eigenvalues := by
    funext i
    exact Real.log_exp _
  rw [e] at t
  exact t.trans (spec k).symm

def StateBound : Prop :=
  ∀ {n : ℕ} [NeZero n] {E : Type} [Fintype E] [DecidableEq E] [Nonempty E]
    {K : RMat (Fin n)} {U : Blocks (Fin n) E} (σ : Fin n → CMat E),
    K.IsHermitian → Off K → Connection U → ∀ a : ∀ i, (σ i).PosDef,
    (∀ i, (σ i).trace = 1) →
    Z (flat (coupled K U) + site (fun i => logState (a i))) ≤ (exp ℝ K).trace

theorem stateCoordinates : StateBound ↔ Normalized := by
  constructor
  · intro hyp n _ E _ _ _ K U B k off u b z
    have tr (i : Fin n) : (exp ℝ (B i)).trace = 1 :=
      Complex.ext (z i) (Complex.pos_iff.mp (expDef (b i)).trace_pos).2.symm
    have q := hyp _ k off u (fun i => expDef (b i)) tr
    have eq : (fun i => logState (expDef (b i))) = B := funext fun i => logExp (b i)
    rwa [eq] at q
  · intro hyp n _ E _ _ _ K U σ k off u a tr
    apply hyp k off u
    · intro i
      exact inBasis_star _ _
    intro i
    rw [Z,expLog,tr,Complex.one_re]

end SignalRead.GMT
