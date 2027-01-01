import LieCompressEvolution

/-! # A temporary high block above the first n coordinates -/
noncomputable section
namespace ADM.Quantum.LieCompress
open Matrix
open scoped BigOperators Matrix ComplexConjugate
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 2500

open scoped InnerProductSpace Matrix.Norms.L2Operator Topology
open Filter
open ContinuousLinearMap (adjoint adjoint_inner_right adjoint_inner_left)
open NormedSpace (exp)

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  {I : Type} [Fintype I] [DecidableEq I] {ι : Type}

variable {H : Type} [Fintype H] {n : ℕ}

def slots (n : ℕ) (H : Type) [Fintype H] : (Fin n ⊕ H) ↪ ℕ where
  toFun := Sum.elim Fin.val (fun j => n + (Fintype.equivFin H j).val)
  inj' := by
    rintro (i|i) (j|j) h
    · exact congrArg Sum.inl (Fin.ext h)
    · change i.val = n + _ at h
      omega
    · change n + _ = j.val at h
      omega
    · exact congrArg Sum.inr ((Fintype.equivFin H).injective
        (Fin.ext (Nat.add_left_cancel (show n + _ = n + _ from h))))

omit [Fintype I] [DecidableEq I] in
theorem low_entry {E : Type} [Fintype E] [DecidableEq E]
    (A : Mat (E ⊕ H)) (i j : E) :
    compress (low E H) A i j = A (.inl i) (.inl j) := by
  simp [compress,low,stack,Matrix.mul_apply,Fintype.sum_sum_type,Matrix.one_apply]

def injectLow (H : Type) (x : Vec I) : Vec (I ⊕ H) := Matrix.toEuclideanLin (low I H) x

omit [CompleteSpace X] in
theorem synthesis_low (b : HilbertBasis ℕ ℂ X) (x : Vec (Fin n)) :
    synthesis b (slots n H) (injectLow H x) = synthesis b (first n) x := by
  rw [synthesis_apply,synthesis_apply,Fintype.sum_sum_type]
  have hl (i : Fin n) : injectLow H x (.inl i) = x i := by
    change ((low (Fin n) H) *ᵥ (WithLp.ofLp x)) (.inl i) = _
    simp [low,stack,mulVec,dotProduct,Matrix.one_apply]
  have hh (i : H) : injectLow H x (.inr i) = 0 := by
    change ((low (Fin n) H) *ᵥ (WithLp.ofLp x)) (.inr i) = _
    simp [low,stack,mulVec,dotProduct]
  simp only [hl,hh,zero_smul,Finset.sum_const_zero,add_zero]
  rfl

theorem low_error [DecidableEq H] (A : Mat (I ⊕ H)) (B : Mat I) (x : Vec I) :
    ‖act _ A (injectLow H x) - injectLow H (act _ B x)‖ ≤
      ‖A * low I H - low I H * B‖ * ‖x‖ := by
  have hh : act _ A (injectLow H x) - injectLow H (act _ B x) =
      Matrix.toEuclideanLin (A * low I H - low I H * B) x := by
    apply WithLp.ofLp_injective 2
    change A *ᵥ ((low I H) *ᵥ WithLp.ofLp x) - low I H *ᵥ (B *ᵥ WithLp.ofLp x) =
      (A * low I H - low I H * B) *ᵥ WithLp.ofLp x
    rw [mulVec_mulVec,mulVec_mulVec,sub_mulVec]
  rw [hh]
  exact l2_opNorm_mulVec _ _

theorem low_pulses [DecidableEq H] (b : HilbertBasis ℕ ℂ X)
    {B : ι → Mat (Fin n)} {R : ι → Mat (Fin n ⊕ H)}
    {e : ℝ} (h : ∀ a, ‖drive R a * low (Fin n) H - low (Fin n) H * drive B a‖ ≤ 2*e) (a : List (ι × ℝ)) (x : Vec (Fin n)) :
    ‖pulses (fun i => place b (slots n H) (R i)) a (synthesis b (first n) x) -
      pulses (fun i => place b (first n) (B i)) a (synthesis b (first n) x)‖ ≤ 2*e*‖x‖ := by
  rw [place_drive,← synthesis_low (H:=H) b x,place_drive,
    ← synthesis_low (H:=H) b (act _ _ x),← map_sub,synthesis_norm]
  exact (low_error _ _ _).trans (mul_le_mul_of_nonneg_right (h a) (norm_nonneg _))

#print axioms slots
#print axioms low_entry
#print axioms injectLow
#print axioms synthesis_low
#print axioms low_error
#print axioms low_pulses
end ADM.Quantum.LieCompress
