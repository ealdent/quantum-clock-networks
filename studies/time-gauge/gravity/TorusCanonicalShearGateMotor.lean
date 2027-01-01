import TorusCanonicalShearGateCircuit

/-! # Physical synthesis of a Jordan coupling with a resettable qubit -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate.Synthesis
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
open ADM.Slice (kick kick_unitary kick_norm)
open ADM.Slice.GroupLaw (kick_zero kick_add phase_deriv kick_bound)
open ADM.Slice.Pair (Op)
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3300
set_option maxHeartbeats 1200000
set_option maxRecDepth 3200
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {S T : Op E} {H M t : ℝ}
open ADM.Slice.Block (join join_sq)
open ADM.Slice.Pointer (Gate Ports coin coin_norm hadamard parallel)
variable {z : ℂ}

variable {P Q : Op E}


def lever (Q : Op E) (l : ℝ) : Op (Ports E) := (l/2) • flip (-Complex.I) Q

theorem lever_sa (Q : Op E) (l : ℝ) : IsSelfAdjoint (lever Q l) := by
  unfold lever
  change star _ = _
  rw [star_smul,(flip_sa _ _).star_eq,star_trivial]

theorem lever_norm (Q : Op E) (l : ℝ) :
    ‖lever Q l‖ ≤ |l|/2 * ‖Q‖ := by
  rw [lever,norm_smul,Real.norm_eq_abs,abs_div,abs_of_pos (show (0:ℝ) < 2 by norm_num)]
  exact mul_le_mul_of_nonneg_left (flip_norm (by simp) Q) (by positivity)

theorem lever_apply (hQ : IsSelfAdjoint Q) (l : ℝ) (x y : E) :
    lever Q l (join x y) = join ((l/2) • Complex.I • Q y)
      ((l/2) • (-Complex.I) • Q x) := by
  rw [lever,ContinuousLinearMap.smul_apply,flip_apply hQ,map_neg,Complex.conj_I,neg_neg]
  rfl

def hinge (P Q : Op E) : Op E := (1/2:ℂ) • (P*Q + Q*P)

theorem motor (hP : IsSelfAdjoint P) (hQ : IsSelfAdjoint Q) (l : ℝ) (x : E) :
    bracket (flip 1 P) (lever Q l) (ADM.Slice.Block.J E E x) = ADM.Slice.Block.J E E ((l • hinge P Q) x) := by
  have e₁ (v y : E) : flip 1 P (join v y) = join (P y) (P v) := by
    rw [flip_apply hP,map_one,one_smul,one_smul]
  rw [bracket,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,ADM.Slice.Block.J_apply,
    lever_apply hQ,e₁,e₁,lever_apply hQ,ADM.Slice.Block.J_apply]
  have he (x : E) : P ((l/2) • (-Complex.I) • x) = (l/2) • (-Complex.I) • P x := by
    rw [← Complex.coe_smul,← Complex.coe_smul (l/2) ((-Complex.I) • P x),map_smul,map_smul]
  simp only [he,map_zero,smul_zero]
  change join (Complex.I • ((l/2) • (-Complex.I) • P (Q x) -
      (l/2) • Complex.I • Q (P x))) (Complex.I • ((0:E)-0)) = _
  rw [sub_zero,smul_zero,hinge,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,smul_sub,
    smul_comm Complex.I (l/2),smul_comm Complex.I (l/2),
    smul_smul Complex.I,smul_smul Complex.I,mul_neg,Complex.I_mul_I,neg_neg,one_smul,
    neg_one_smul,smul_neg,sub_neg_eq_add,← smul_add,← Complex.coe_smul,
    ← Complex.coe_smul,smul_smul,Complex.ofReal_div,Complex.ofReal_ofNat]
  ring_nf

theorem exact_motor (hP : IsSelfAdjoint P) (hQ : IsSelfAdjoint Q) (l : ℝ) (x : E) :
    kick 1 (bracket (flip 1 P) (lever Q l)) (ADM.Slice.Block.J E E x) = ADM.Slice.Block.J E E (kick l (hinge P Q) x) := by
  rw [exact_kick (bracket_sa (flip_sa _ _) (lever_sa _ _)) (ADM.Slice.Block.J E E) (motor hP hQ l),
    kick_scale,one_mul]

#print axioms motor
#print axioms exact_motor
end Synthesis
end ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
