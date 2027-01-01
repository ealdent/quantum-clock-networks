import LieCompressFinite
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! # Finite matrices acting on one fixed Hilbert space -/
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

abbrev Op (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X] := X →L[ℂ] X
abbrev Vec (I : Type) := EuclideanSpace ℂ I

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  {I : Type} [Fintype I] [DecidableEq I]

def synthesis (b : HilbertBasis ℕ ℂ X) (f : I ↪ ℕ) : Vec I →L[ℂ] X :=
  ∑ i, (EuclideanSpace.proj i).smulRight (b (f i))

variable (b : HilbertBasis ℕ ℂ X) (f : I ↪ ℕ)

omit [CompleteSpace X] [DecidableEq I] in
theorem synthesis_apply (x : Vec I) :
    synthesis b f x = ∑ i, x i • b (f i) := by
  rw [synthesis,ContinuousLinearMap.sum_apply]
  rfl

omit [CompleteSpace X] in
theorem synthesis_single (i : I) :
    synthesis b f (EuclideanSpace.single i 1) = b (f i) := by
  simp [synthesis_apply,EuclideanSpace.single_apply,ite_smul]

omit [DecidableEq I] in
theorem synthesis_adjoint (x : X) (i : I) :
    adjoint (synthesis b f) x i = ⟪b (f i),x⟫_ℂ := by
  classical
  have h := adjoint_inner_right (synthesis b f) (EuclideanSpace.single i 1) x
  simpa only [EuclideanSpace.inner_single_left,map_one,one_mul,synthesis_single] using h

omit [DecidableEq I] in
theorem synthesis_cancel (x : Vec I) :
    adjoint (synthesis b f) (synthesis b f x) = x := by
  classical
  ext i
  rw [synthesis_adjoint,synthesis_apply,inner_sum]
  simp only [inner_smul_right,orthonormal_iff_ite.mp b.orthonormal,f.injective.eq_iff,
    mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true]

omit [DecidableEq I] in
theorem synthesis_norm (x : Vec I) : ‖synthesis b f x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← inner_self_eq_norm_sq (𝕜:=ℂ),← adjoint_inner_right,synthesis_cancel,inner_self_eq_norm_sq]

def first (n : ℕ) : Fin n ↪ ℕ := ⟨Fin.val,Fin.val_injective⟩

def projection (b : HilbertBasis ℕ ℂ X) (n : ℕ) : Op X :=
  (synthesis b (first n)).comp (adjoint (synthesis b (first n)))

theorem projection_tendsto (x : X) :
    Tendsto (fun n => projection b n x) atTop (𝓝 x) := by
  refine (b.hasSum_repr x).tendsto_sum_nat.congr' (Eventually.of_forall fun n => ?_)
  change (∑ i ∈ Finset.range n, b.repr x i • b i) = projection b n x
  rw [projection,ContinuousLinearMap.comp_apply,synthesis_apply,
    ← Fin.sum_univ_eq_sum_range (fun i => b.repr x i • b i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [synthesis_adjoint,HilbertBasis.repr_apply_apply]
  rfl

def act (I : Type) [Fintype I] [DecidableEq I] : Mat I ≃⋆ₐ[ℂ] Op (Vec I) :=
  Matrix.toEuclideanCLM

theorem act_entry (A : Mat I) (i j : I) :
    act I A (EuclideanSpace.single j 1) i = A i j := by
  change (A *ᵥ Pi.single j (1:ℂ)) i = A i j
  simp [mulVec,dotProduct,Pi.single_apply]

def place (b : HilbertBasis ℕ ℂ X) (f : I ↪ ℕ) (A : Mat I) : Op X :=
  (synthesis b f).comp ((act I A).comp (adjoint (synthesis b f)))

theorem place_synthesis (A : Mat I) (x : Vec I) :
    place b f A (synthesis b f x) = synthesis b f (act I A x) := by
  rw [place,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,synthesis_cancel]

theorem place_entry (A : Mat I) (i j : I) :
    ⟪b (f i),place b f A (b (f j))⟫_ℂ = A i j := by
  rw [← synthesis_single b f j,place_synthesis,← synthesis_adjoint,synthesis_cancel,act_entry]

theorem place_mul (A B : Mat I) :
    place b f (A*B) = place b f A * place b f B := by
  ext x
  change synthesis b f (act I (A*B) _) = place b f A (synthesis b f (act I B _))
  rw [place_synthesis,map_mul]
  rfl

theorem place_sub (A B : Mat I) :
    place b f (A-B) = place b f A - place b f B := by
  ext x
  simp [place,map_sub]

theorem place_star (A : Mat I) :
    star (place b f A) = place b f Aᴴ := by
  have h : adjoint (act I A) = act I Aᴴ := (map_star (act I) A).symm
  change adjoint (place b f A) = _
  rw [place,place,ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint,h,ContinuousLinearMap.comp_assoc]

theorem place_hermitian {A : Mat I} (h : A.IsHermitian) : IsSelfAdjoint (place b f A) := by
  rw [IsSelfAdjoint,place_star,h.eq]

#print axioms Op
#print axioms Vec
#print axioms synthesis
#print axioms synthesis_apply
#print axioms synthesis_single
#print axioms synthesis_adjoint
#print axioms synthesis_cancel
#print axioms synthesis_norm
#print axioms first
#print axioms projection
#print axioms projection_tendsto
#print axioms act
#print axioms act_entry
#print axioms place
#print axioms place_synthesis
#print axioms place_entry
#print axioms place_mul
#print axioms place_sub
#print axioms place_star
#print axioms place_hermitian
end ADM.Quantum.LieCompress
