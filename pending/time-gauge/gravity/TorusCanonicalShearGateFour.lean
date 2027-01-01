import TorusCanonicalShearGateBracketPulse

/-! # A four-pulse commutator simulation with a dimension-independent remainder -/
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


def four (S T : Op E) (t : ℝ) :=
  (kick t S * kick t T) * (kick (-t) S * kick (-t) T)

theorem four_unit (hs : IsSelfAdjoint S) (ht : IsSelfAdjoint T) (t : ℝ) :
    four S T t ∈ unitary (Op E) :=
  (unitary (Op E)).mul_mem ((unitary (Op E)).mul_mem (kick_unitary t hs) (kick_unitary t ht))
    ((unitary (Op E)).mul_mem (kick_unitary _ hs) (kick_unitary _ ht))

omit [CompleteSpace E] in
theorem mul_contract {A B : Op E} (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ 1) : ‖A*B‖ ≤ 1 :=
  (norm_mul_le _ _).trans ((mul_le_mul ha hb (norm_nonneg _) zero_le_one).trans_eq (one_mul _))

theorem two_error (hs : IsSelfAdjoint S) (ht : IsSelfAdjoint T)
    (hS : ‖S‖ ≤ H) (hT : ‖T‖ ≤ H) (hp : 0 ≤ t) :
    ‖kick (-t) S * kick (-t) T - 1‖ ≤ 2*(t*H) := by
  have h : ‖kick (-t) S-1‖ ≤ t*H := by
    refine (displacement hs _).trans ?_
    rw [abs_neg,abs_of_nonneg hp]
    exact mul_le_mul_of_nonneg_left hS hp
  have k : ‖kick (-t) T-1‖ ≤ t*H := by
    refine (displacement ht _).trans ?_
    rw [abs_neg,abs_of_nonneg hp]
    exact mul_le_mul_of_nonneg_left hT hp
  rw [show kick (-t) S * kick (-t) T - 1 =
    kick (-t) S * (kick (-t) T - 1) + (kick (-t) S - 1) by noncomm_ring,two_mul]
  exact (norm_add_le _ _).trans (add_le_add ((norm_mul_le _ _).trans
    ((mul_le_mul (kick_bound hs _) k (norm_nonneg _) zero_le_one).trans_eq (one_mul _))) h)

def price (H : ℝ) : ℝ := 8*H^3+4*H^4

theorem four_error (hs : IsSelfAdjoint S) (ht : IsSelfAdjoint T)
    (hS : ‖S‖ ≤ H) (hT : ‖T‖ ≤ H) (hp : 0 ≤ t) (hu : t ≤ 1) :
    ‖four S T t - kick (t^2) (bracket S T)‖ ≤ price H * t^3 := by
  let L := kick t S * kick t T
  let R := kick t T * kick t S
  let Q := kick (-t) S * kick (-t) T
  let Z := term (t^2) (bracket S T)
  let B := kick (t^2) (bracket S T)
  have hq : R*Q = 1 := by
    unfold R Q
    rw [← mul_assoc,mul_assoc (kick t T),← kick_add,add_neg_cancel,kick_zero,
      mul_one,← kick_add,add_neg_cancel,kick_zero]
  have hid : four S T t - B = (L-R-Z)*Q + Z*(Q-1) - (B-1-Z) := by
    change L*Q-B = _
    rw [sub_mul,sub_mul,hq,mul_sub,mul_one]
    abel
  have hq' : ‖Q‖ ≤ 1 := mul_contract (kick_bound hs _) (kick_bound ht _)
  have ha : ‖(L-R-Z)*Q‖ ≤ 4*(t*H)^3 :=
    (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left hq' (norm_nonneg _)).trans
      (by rw [mul_one]; exact commutator hs ht hS hT hp))
  have hz : ‖Z‖ ≤ t^2 * (2*H^2) := by
    unfold Z
    rw [term_size,abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left (bracket_norm hS hT) (sq_nonneg _)
  have hb : ‖Z*(Q-1)‖ ≤ (t^2*(2*H^2)) * (2*(t*H)) :=
    (norm_mul_le _ _).trans (mul_le_mul hz (two_error hs ht hS hT hp)
      (norm_nonneg _) (by positivity))
  have hc : ‖B-1-Z‖ ≤ (t^2)^2*(2*H^2)^2 :=
    (step (bracket_sa hs ht) (sq_nonneg _)).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (bracket_norm hS hT) _) (sq_nonneg _))
  rw [hid]
  refine (norm_sub_le _ _).trans (le_trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add ha hb)) hc) ?_)
  unfold price
  have he : t^4 ≤ t^3 := pow_le_pow_of_le_one hp hu (by decide)
  nlinarith only [mul_le_mul_of_nonneg_right he (show 0 ≤ H^4 by positivity)]

#print axioms four_error
#print axioms four_unit
end ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate.Synthesis
