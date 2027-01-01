import TorusCanonicalAutonomousConstraint
import Mathlib.Analysis.InnerProductSpace.ProdL2
/-! # A reversible two-register instruction for every propagation link -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Autonomous
open Filter Set Successive Trigger
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick.Infinite (neutral End)
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 750000

open ContinuousLinearMap (adjoint)
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

abbrev Two (E F : Type) := WithLp 2 (E × F)
def both (x : E) (y : F) : Two E F := WithLp.toLp 2 (x,y)

variable (W : E →ₗᵢ[ℂ] F)

def reverse : F →L[ℂ] E := adjoint W.toContinuousLinearMap

theorem reverse_step (x : E) : reverse W (W x) = x := by
  have h := W.toContinuousLinearMap.norm_map_iff_adjoint_comp_self.mp W.norm_map
  exact DFunLike.congr_fun h x

private def gate (p : Two E F) : Two E F :=
  both (reverse W p.ofLp.2)
    (W p.ofLp.1 + W (reverse W p.ofLp.2) - p.ofLp.2)

private theorem turn_twice (p : Two E F) : gate W (gate W p) = p := by
  let x := p.ofLp.1
  let y := p.ofLp.2
  change both (reverse W (W x + W (reverse W y) - y))
    (W (reverse W y) + W (reverse W (W x + W (reverse W y) - y)) -
      (W x + W (reverse W y) - y)) = both x y
  rw [map_sub,map_add,reverse_step,reverse_step,add_sub_cancel_right]
  congr 1
  abel

private theorem gate_symm (p z : Two E F) : ⟪gate W p,z⟫_ℂ = ⟪p,gate W z⟫_ℂ := by
  change ⟪reverse W p.ofLp.2,z.ofLp.1⟫_ℂ +
    ⟪W p.ofLp.1 + W (reverse W p.ofLp.2) - p.ofLp.2,z.ofLp.2⟫_ℂ =
    ⟪p.ofLp.1,reverse W z.ofLp.2⟫_ℂ +
    ⟪p.ofLp.2,W z.ofLp.1 + W (reverse W z.ofLp.2) - z.ofLp.2⟫_ℂ
  have he (x : E) (y : F) : ⟪W x,y⟫_ℂ = ⟪x,reverse W y⟫_ℂ :=
    (ContinuousLinearMap.adjoint_inner_right W.toContinuousLinearMap x y).symm
  have hf (x : E) (y : F) : ⟪y,W x⟫_ℂ = ⟪reverse W y,x⟫_ℂ :=
    (ContinuousLinearMap.adjoint_inner_left W.toContinuousLinearMap x y).symm
  rw [inner_sub_left,inner_add_left,inner_sub_right,inner_add_right,
    he,he,hf,hf]
  abel

/-- The graph of W is exactly the fixed space of this involutive unitary.
It swaps a populated source and a blank child with the coherent output and
a blank source. This also specifies the action off the range of W. -/
def turn : Two E F ≃ₗᵢ[ℂ] Two E F where
  toFun := gate W
  invFun := gate W
  left_inv := turn_twice W
  right_inv := turn_twice W
  map_add' p z := by
    change both (reverse W (p.ofLp.2 + z.ofLp.2))
      (W (p.ofLp.1 + z.ofLp.1) + W (reverse W (p.ofLp.2 + z.ofLp.2)) - (p.ofLp.2 + z.ofLp.2)) =
      both (reverse W p.ofLp.2 + reverse W z.ofLp.2)
        ((W p.ofLp.1 + W (reverse W p.ofLp.2) - p.ofLp.2) +
        (W z.ofLp.1 + W (reverse W z.ofLp.2) - z.ofLp.2))
    simp only [map_add]
    congr 1
    abel
  map_smul' c p := by
    change both (reverse W (c • p.ofLp.2))
      (W (c • p.ofLp.1) + W (reverse W (c • p.ofLp.2)) - (c • p.ofLp.2)) =
      both (c • reverse W p.ofLp.2) (c • (W p.ofLp.1 + W (reverse W p.ofLp.2) - p.ofLp.2))
    simp only [map_smul,smul_sub,smul_add]
  norm_map' p := by
    have h := (gate_symm W p (gate W p)).trans (congrArg (fun z => ⟪p,z⟫_ℂ) (turn_twice W p))
    change ‖gate W p‖ = ‖p‖
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    exact (inner_self_eq_norm_sq (𝕜:=ℂ) _).symm.trans
      ((congrArg (RCLike.re (K:=ℂ)) h).trans (inner_self_eq_norm_sq _))

theorem turn_send (x : E) : turn W (both x 0) = both 0 (W x) := by
  change both (reverse W 0) (W x + W (reverse W 0) - 0) = _
  rw [map_zero,map_zero,add_zero,sub_zero]

theorem turn_involutive (z : Two E F) : turn W (turn W z) = z := turn_twice W z

theorem turn_fixed (x : E) (y : F) : turn W (both x y) = both x y ↔ y = W x := by
  change both (reverse W y) (W x + W (reverse W y) - y) = both x y ↔ _
  constructor
  · intro he
    have hf : reverse W y = x := congrArg (fun z : Two E F => z.ofLp.1) he
    have hg : W x + W (reverse W y) - y = y := congrArg (fun z : Two E F => z.ofLp.2) he
    rw [hf] at hg
    have h₀ : (2:ℂ) • W x = (2:ℂ) • y := by
      rw [two_smul,two_smul]
      exact sub_eq_iff_eq_add.mp hg
    exact (smul_right_injective F (by norm_num : (2:ℂ) ≠ 0) h₀).symm
  rintro rfl
  rw [reverse_step,add_sub_cancel_right]

#print axioms reverse_step
#print axioms turn_send
#print axioms turn_involutive
#print axioms turn_fixed

end ADM.Quantum.Osgood.Quadratic.Canonical.Autonomous
