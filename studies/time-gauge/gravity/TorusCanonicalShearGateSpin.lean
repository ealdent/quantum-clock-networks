import TorusCanonicalShearGateTrain
import SliceBlockOperator
import SlicePointerQubit
import TorusCanonicalKickBase

/-! # An ordinary interferometer qubit. No geometry is stored in this qubit. -/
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


theorem exact_kick {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {B : Op F} (hb : IsSelfAdjoint B) (J : E →ₗᵢ[ℂ] F) (h : ∀ x, B (J x) = J (S x))
    (t : ℝ) (x : E) : kick t B (J x) = J (kick t S x) := by
  have e := Kick.bound S hb J x (ε:=0) (le_refl |t|) (fun r _ => by rw [h,sub_self,norm_zero])
  rw [zero_mul] at e
  exact sub_eq_zero.mp (norm_le_zero_iff.mp e)

def flip (z : ℂ) (S : Op E) : Op (Ports E) := ADM.Slice.Block.A 0 (z • S)

theorem flip_sa (z : ℂ) (S : Op E) : IsSelfAdjoint (flip z S) :=
  ADM.Slice.Block.self (show IsSelfAdjoint (0:Op E) from star_zero _) _

theorem flip_norm (hz : ‖z‖ = 1) (S : Op E) : ‖flip z S‖ ≤ ‖S‖ := by
  exact (ADM.Slice.Block.bound_sharp 0 (z • S)).trans_eq
    (by rw [norm_zero,zero_add,norm_smul,hz,one_mul])

theorem flip_apply (h : IsSelfAdjoint S) (z : ℂ) (x y : E) :
    flip z S (join x y) = join ((conj z) • S y) (z • S x) := by
  rw [flip,ADM.Slice.Block.A_apply,← ContinuousLinearMap.star_eq_adjoint,star_smul,
    h.star_eq,ContinuousLinearMap.zero_apply,zero_add]
  rfl

def rail (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (hz : ‖z‖ = 1) : E →ₗᵢ[ℂ] Ports E where
  toFun x := join (coin • x) (z • coin • x)
  map_add' x y := by
    rw [smul_add,smul_add]; rfl
  map_smul' b x := by
    change join (coin • b • x) (z • coin • b • x) =
      join (b • coin • x) (b • z • coin • x)
    rw [smul_comm coin b,smul_comm z b]
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖join (coin • x) (z • coin • x)‖^2 = _
    rw [join_sq,norm_smul z,hz,one_mul,norm_smul,mul_pow,coin_norm]
    ring

theorem phase_product (hz : ‖z‖ = 1) : conj z*z = 1 := by
  rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,hz]
  simp

theorem conjugated (h : IsSelfAdjoint S) (hz : ‖z‖ = 1) (x : E) :
    flip z S (rail E hz x) = rail E hz (S x) := by
  change flip z S (join (coin • x) (z • coin • x)) = join (coin • S x) (z • coin • S x)
  rw [flip_apply h,map_smul,map_smul,smul_smul (conj z),phase_product hz,one_smul]

theorem conjugated_neg (h : IsSelfAdjoint S) (hx : ‖-z‖ = 1) (x : E) :
    flip z S (rail E hx x) = rail E hx ((-S) x) := by
  have he := conjugated h hx x
  rw [show flip (-z) S = -flip z S by
    apply ContinuousLinearMap.ext
    intro u
    change flip (-z) S (join u.ofLp.1 u.ofLp.2) = -(flip z S (join u.ofLp.1 u.ofLp.2))
    rw [flip_apply h,flip_apply h,map_neg,neg_smul,neg_smul]; rfl,
    ContinuousLinearMap.neg_apply] at he
  rw [ContinuousLinearMap.neg_apply,map_neg,← he,neg_neg]

#print axioms exact_kick
#print axioms conjugated_neg
end ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate.Synthesis
