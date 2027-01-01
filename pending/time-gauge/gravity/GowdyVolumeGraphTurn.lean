import GowdyVolumeGraphModel
import TorusUnitarySplit

/-! # Covariance holds before projection to the fixed subspace -/
noncomputable section
namespace ADM.Gowdy.VolumeGraph
open History Filter Set MeasureTheory
open ADM.Quantum.TorusUnitary
open VolumeProp
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1000000
set_option maxRecDepth 2800

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

variable {N : ℕ} [NeZero N] (A : Lattice N E)

private theorem scale_turn (r : ℝ) (x : E) : A.turn (r • x) = r • A.turn x := by
  rw [← Complex.coe_smul,map_smul,Complex.coe_smul]

theorem diff_turn (F : ZMod N → E →L[ℂ] E)
    (hF : ∀ i x, A.turn (F i x) = F (i+1) (A.turn x)) (i : ZMod N) (x : E) :
    A.turn (diff F i x) = diff F (i+1) (A.turn x) := by
  simp only [diff,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,scale_turn,
    map_sub,hF]

theorem square_turn {B D : E →L[ℂ] E}
    (he : ∀ x, A.turn (B x) = D (A.turn x)) (x : E) :
    A.turn (square B x) = square D (A.turn x) := by
  apply ext_inner_right ℂ
  intro y
  obtain ⟨z,rfl⟩ := A.turn.surjective y
  rw [LinearIsometryEquiv.inner_map_map,square,square,ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.adjoint_inner_left,ContinuousLinearMap.adjoint_inner_left,← he,← he,
    LinearIsometryEquiv.inner_map_map]

theorem static_turn (i : ZMod N) (x : E) :
    A.turn (staticPart A i x) = staticPart A (i+1) (A.turn x) := by
  rw [staticPart,staticPart,ContinuousLinearMap.add_apply,ContinuousLinearMap.add_apply,map_add,
    square_turn A (A.p_turn i)]
  congr 1
  apply square_turn
  intro y
  rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,A.up_turn,
    diff_turn A A.ψ A.ψ_turn]

theorem moving_turn (i : ZMod N) (x : E) :
    A.turn (movingPart A i x) = movingPart A (i+1) (A.turn x) := by
  rw [movingPart,movingPart,ContinuousLinearMap.add_apply,ContinuousLinearMap.add_apply,map_add,
    square_turn A (diff_turn A A.q A.q_turn i)]
  congr 1
  apply square_turn
  intro y
  rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,A.down_turn,A.M_turn]

theorem cell_turn (b : ℝ) (i : ZMod N) (x : E) :
    A.turn (cell A b i x) = cell A b (i+1) (A.turn x) := by
  simp only [cell,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,map_add,
    scale_turn,static_turn,moving_turn]

private theorem sum_turn (F : ZMod N → E →L[ℂ] E)
    (hF : ∀ i x, A.turn (F i x) = F (i+1) (A.turn x)) (x : E) :
    A.turn ((∑ i, F i) x) = (∑ i, F i) (A.turn x) := by
  simp only [ContinuousLinearMap.sum_apply,map_sum,hF]
  exact Equiv.sum_comp (Equiv.addRight (1:ZMod N)) (fun i => F i (A.turn x))

theorem P_turn (x : E) : A.turn (P A x) = P A (A.turn x) := by
  rw [P,ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,scale_turn,
    sum_turn A A.p A.p_turn]

theorem C_turn (b : ℝ) (x : E) : A.turn (C A b x) = C A b (A.turn x) := by
  rw [C,ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,scale_turn,
    sum_turn A (cell A b) (cell_turn A b)]

theorem ham_turn (k t : ℝ) (x : E) :
    A.turn (ham (model A) k t x) = ham (model A) k t (A.turn x) := by
  simp only [ham,model,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    map_add,scale_turn,P_turn,C_turn]

theorem U_turn (k a b : ℝ) (x : E) :
    A.turn (U (model A) k a b x) = U (model A) k a b (A.turn x) :=
  Path.map_evolve (A := path (model A) k⁻¹) (D := path (model A) k⁻¹)
    A.turn.toLinearIsometry.toContinuousLinearMap (ham_turn A k) 1 a b x

#print axioms diff_turn
#print axioms square_turn
#print axioms static_turn
#print axioms moving_turn
#print axioms cell_turn
#print axioms P_turn
#print axioms C_turn
#print axioms ham_turn
#print axioms U_turn

end ADM.Gowdy.VolumeGraph
