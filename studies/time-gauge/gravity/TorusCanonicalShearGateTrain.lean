import TorusCanonicalShearGateFour

/-! # Error after finitely many commutator pulses -/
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


omit [CompleteSpace E] in
theorem power_error {U V : Op E} (hu : ‖U‖ ≤ 1) (hv : ‖V‖ ≤ 1) (n : ℕ) :
    ‖U^n - V^n‖ ≤ n*‖U-V‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hV : ‖V^n‖ ≤ 1 := by
      clear ih
      induction n with
      | zero =>
        rw [pow_zero]
        exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one
          fun x => by rw [ContinuousLinearMap.one_apply,one_mul]
      | succ k hk =>
        rw [pow_succ]
        exact mul_contract hk hv
    have h₁ : ‖U*(U^n-V^n)‖ ≤ n*‖U-V‖ := (norm_mul_le _ _).trans
      ((mul_le_mul hu ih (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
    have h₂ : ‖(U-V)*V^n‖ ≤ ‖U-V‖ := (norm_mul_le _ _).trans
      ((mul_le_mul_of_nonneg_left hV (norm_nonneg _)).trans_eq (mul_one _))
    rw [pow_succ',pow_succ',show U*U^n - V*V^n = U*(U^n-V^n)+(U-V)*V^n by
      rw [mul_sub,sub_mul];abel,Nat.cast_succ,add_mul,one_mul]
    exact (norm_add_le _ _).trans (add_le_add h₁ h₂)

theorem kick_pow (S : Op E) (t : ℝ) (n : ℕ) :
    (kick t S)^n = kick (n*t) S := by
  induction n with
  | zero => rw [Nat.cast_zero,zero_mul,kick_zero,pow_zero]
  | succ n ih => rw [Nat.cast_succ,add_mul,one_mul,pow_succ,ih,kick_add]

def train (S T : Op E) (n : ℕ) : Op E := (four S T (n:ℝ)⁻¹)^(n^2)

theorem train_unit (hs : IsSelfAdjoint S) (ht : IsSelfAdjoint T) (n : ℕ) :
    train S T n ∈ unitary (Op E) := pow_mem (four_unit hs ht _) _

theorem train_error (hs : IsSelfAdjoint S) (ht : IsSelfAdjoint T)
    (hS : ‖S‖ ≤ H) (hT : ‖T‖ ≤ H) {n : ℕ} (hn : 1 ≤ n) :
    ‖train S T n - kick 1 (bracket S T)‖ ≤ price H / n := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith
  let d := (n:ℝ)⁻¹
  have h : ‖four S T d‖ ≤ 1 := mul_contract
    (mul_contract (kick_bound hs _) (kick_bound ht _))
    (mul_contract (kick_bound hs _) (kick_bound ht _))
  have hx := power_error h (kick_bound (bracket_sa hs ht) (d^2)) (n^2)
  have hq := four_error hs ht hS hT (show 0 ≤ d by unfold d; positivity)
    (inv_le_one_of_one_le₀ hn')
  have hd : ((n^2:ℕ):ℝ) * d^2 = 1 := by
    rw [Nat.cast_pow,← mul_pow];unfold d;rw [mul_inv_cancel₀ hp.ne',one_pow]
  rw [kick_pow,hd] at hx
  refine hx.trans ((mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg _)).trans_eq ?_)
  rw [Nat.cast_pow]
  unfold d
  field_simp

#print axioms train_unit
#print axioms train_error
end ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate.Synthesis
