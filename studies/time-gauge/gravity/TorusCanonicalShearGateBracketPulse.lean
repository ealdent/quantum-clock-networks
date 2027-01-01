import TorusCanonicalShearGateStep

/-! # The mixed quadratic term in two finite pulses -/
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


def bracket (S T : Op E) : Op E := Complex.I • (S*T-T*S)

theorem bracket_sa (hs : IsSelfAdjoint S) (ht : IsSelfAdjoint T) :
    IsSelfAdjoint (bracket S T) := by
  change star _ = _
  rw [bracket,star_smul,star_sub,star_mul S T,star_mul T S,hs.star_eq,ht.star_eq]
  simp [neg_smul,smul_sub]
  abel

omit [CompleteSpace E] in
theorem bracket_norm (hS : ‖S‖ ≤ H) (hT : ‖T‖ ≤ H) : ‖bracket S T‖ ≤ 2*H^2 := by
  rw [bracket,norm_smul,Complex.norm_I,one_mul,two_mul,sq]
  have hh := (norm_nonneg _).trans hS
  exact (norm_sub_le _ _).trans (add_le_add
    ((norm_mul_le _ _).trans (mul_le_mul hS hT (norm_nonneg _) hh))
    ((norm_mul_le _ _).trans (mul_le_mul hT hS (norm_nonneg _) hh)))

omit [CompleteSpace E] in
theorem term_bracket (t : ℝ) (S T : Op E) :
    term (t^2) (bracket S T) = term t S * term t T - term t T * term t S := by
  simp only [term,bracket,mul_smul_comm,smul_mul_assoc,smul_sub]
  rw [smul_comm Complex.I t,smul_comm Complex.I t]
  simp only [smul_smul,sq]

theorem mixed (hs : IsSelfAdjoint S) (ht : IsSelfAdjoint T)
    (hS : ‖S‖ ≤ H) (hT : ‖T‖ ≤ H) (hp : 0 ≤ t) :
    ‖(kick t S-1)*(kick t T-1) - term t S * term t T‖ ≤ 2*(t*H)^3 := by
  have hh := (norm_nonneg _).trans hS
  have h₁ : ‖kick t S-1 - term t S‖ ≤ (t*H)^2 := by
    rw [mul_pow]
    exact (step hs hp).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hS 2) (sq_nonneg _))
  have h₂ : ‖kick t T-1 - term t T‖ ≤ (t*H)^2 := by
    rw [mul_pow]
    exact (step ht hp).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hT 2) (sq_nonneg _))
  have h₃ : ‖kick t T-1‖ ≤ t*H := by
    refine (displacement ht t).trans ?_
    rw [abs_of_nonneg hp]
    exact mul_le_mul_of_nonneg_left hT hp
  have h₄ : ‖term t S‖ ≤ t*H := by
    rw [term_size,abs_of_nonneg hp]; exact mul_le_mul_of_nonneg_left hS hp
  rw [show (kick t S-1)*(kick t T-1) - term t S * term t T =
    (kick t S-1-term t S)*(kick t T-1) + term t S*(kick t T-1-term t T) by
      noncomm_ring]
  refine (norm_add_le _ _).trans ((add_le_add
    ((norm_mul_le _ _).trans (mul_le_mul h₁ h₃ (norm_nonneg _) (by positivity)))
    ((norm_mul_le _ _).trans (mul_le_mul h₄ h₂ (norm_nonneg _) (by positivity)))).trans_eq ?_)
  ring

theorem commutator (hs : IsSelfAdjoint S) (ht : IsSelfAdjoint T)
    (hS : ‖S‖ ≤ H) (hT : ‖T‖ ≤ H) (hp : 0 ≤ t) :
    ‖kick t S * kick t T - kick t T * kick t S - term (t^2) (bracket S T)‖ ≤
      4*(t*H)^3 := by
  have hid (A B C D : Op E) :
      A*B - B*A - (C*D-D*C) =
        ((A-1)*(B-1) - C*D) - ((B-1)*(A-1) - D*C) := by noncomm_ring
  rw [term_bracket,hid]
  exact (norm_sub_le _ _).trans ((add_le_add (mixed hs ht hS hT hp)
    (mixed ht hs hT hS hp)).trans_eq (by ring))

#print axioms commutator
#print axioms bracket_sa
end ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate.Synthesis
