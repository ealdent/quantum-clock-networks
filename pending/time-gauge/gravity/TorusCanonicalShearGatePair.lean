import TorusCanonicalShearGateTT
import TorusCanonicalCausalPorts

/-! # Two anti-commuting physical involutions independent of all shear controls -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Real
open LatticeCharge (Site)
open AntiWick.Infinite (AllMode AllOcc Space neutral momentum End)
open Pair (left right distinct)
open ADM.Quantum.Motion
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
set_option synthInstance.maxHeartbeats 290000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 1400000
set_option maxRecDepth 3500
variable (i : Site) (x : ↥neutral) (μ : AllOcc)

def exchange : Twist where
  index := swap i
  phase := fun _ => 1
  modulus _ := norm_one
  charge := toggle_charge i

def parity : Twist where
  index := Equiv.refl _
  phase := sign i
  modulus := sign_norm i
  charge _ := rfl

def S : End := (exchange i).op
def Z : End := (parity i).op

theorem S_apply : (S i x).val μ = x.val (toggle i μ) := by
  change (1:ℂ) * x.val (toggle i μ) = _
  rw [one_mul]

theorem Z_apply : (Z i x).val μ = sign i μ * x.val μ := rfl

theorem S_sq : S i * S i = 1 := by
  apply ContinuousLinearMap.ext; intro x; apply Subtype.ext
  refine lp.ext (funext fun μ => ?_)
  rw [ContinuousLinearMap.mul_apply,S_apply,S_apply,toggle_toggle]
  rfl

theorem Z_sq : Z i * Z i = 1 := by
  apply ContinuousLinearMap.ext; intro x; apply Subtype.ext
  refine lp.ext (funext fun μ => ?_)
  rw [ContinuousLinearMap.mul_apply,Z_apply,Z_apply,← mul_assoc,sign_square,one_mul]
  rfl

theorem anti : S i * Z i = -(Z i * S i) := by
  apply ContinuousLinearMap.ext; intro x; apply Subtype.ext
  refine lp.ext (funext fun μ => ?_)
  rw [ContinuousLinearMap.mul_apply,S_apply,Z_apply,sign_toggle,neg_mul,ContinuousLinearMap.neg_apply]
  change _ = -((Z i * S i) x).val μ
  rw [ContinuousLinearMap.mul_apply,Z_apply,S_apply]

private theorem hermitian {A : End} (h : ∀ x, ‖A x‖ = ‖x‖) (sq : A*A = 1) :
    IsSelfAdjoint A := by
  have e : star A * A = 1 := A.norm_map_iff_adjoint_comp_self.mp h
  exact left_inv_eq_right_inv e sq

theorem S_sa : IsSelfAdjoint (S i) := hermitian (exchange i).norm_op (S_sq i)
theorem Z_sa : IsSelfAdjoint (Z i) := hermitian (parity i).norm_op (Z_sq i)

theorem S_unit : S i ∈ unitary End := by
  rw [unitary.mem_iff,(S_sa i).star_eq,S_sq]
  exact ⟨rfl,rfl⟩

theorem Z_unit : Z i ∈ unitary End := by
  rw [unitary.mem_iff,(Z_sa i).star_eq,Z_sq]
  exact ⟨rfl,rfl⟩

theorem exchange_leaves (k : AllMode) (hl : k ≠ left i) (hr : k ≠ right i) :
    (exchange i).leaves k := fun μ => ⟨rfl,toggle_cons hl hr μ⟩

theorem parity_leaves (k : AllMode) (hl : k ≠ left i) (hr : k ≠ right i) :
    (parity i).leaves k := fun μ => ⟨sign_cons hl hr μ,rfl⟩

theorem S_support : Supported {i} (S i) := (exchange i).support i (exchange_leaves i)
theorem Z_support : Supported {i} (Z i) := (parity i).support i (parity_leaves i)

theorem S_mem : S i ∈ instruments :=
  mem_instruments.mpr ⟨_,S_support i,by rw [(S_sa i).star_eq];exact S_support i⟩
theorem Z_mem : Z i ∈ instruments :=
  mem_instruments.mpr ⟨_,Z_support i,by rw [(Z_sa i).star_eq];exact Z_support i⟩

/-- Any TT site can be chosen, whatever the incoming number imbalance there. -/
theorem commutes (a : ℝ) (ρ : TorusQuantum.Width) (j : Fin 5) (h : ℝ) :
    Commute (S i) (Readout.meter a ρ j h) ∧ Commute (Z i) (Readout.meter a ρ j h) := by
  let A := (Readout.detector a ρ j).dilate (Real.sqrt h)
  have e (k : AllMode) (hk : Sum.inl j ≠ k) (z : AllMode → ℂ) (b : ℂ) :
      A.value (Function.update z k b) = A.value z := by
    change TorusAtlas.Clip.single 1 ((a⁻¹ • shearX ρ)
      (Real.sqrt h • Function.update z k b (.inl j))) = _
    rw [Function.update_of_ne hk]
    rfl
  have hl := e (left i) (by intro h';cases h')
  have hr := e (right i) (by intro h';cases h')
  exact ⟨(exchange i).commutes i (exchange_leaves i) A hl hr,
    (parity i).commutes i (parity_leaves i) A hl hr⟩

#print axioms S_unit
#print axioms anti
#print axioms S_mem
#print axioms Z_mem
#print axioms commutes
end ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
