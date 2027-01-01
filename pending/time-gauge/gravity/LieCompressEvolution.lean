import LieCompressSpace

/-! # Exact transport of the unitary groups and Lie words to a common space -/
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

theorem exp_vector (A : Op X) (x : X) :
    HasSum (fun n : ℕ => ((n.factorial:ℂ)⁻¹) • ((A^n) x)) (exp ℂ A x) :=
  by
    have h := (ContinuousLinearMap.apply ℂ X x).hasSum (NormedSpace.exp_series_hasSum_exp' (𝕂:=ℂ) A)
    simpa only [ContinuousLinearMap.apply_apply,ContinuousLinearMap.smul_apply] using h

theorem intertwine_exp {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    [CompleteSpace Y] (A : Op X) (B : Op Y) (U : Y →L[ℂ] X)
    (h : ∀ y, A (U y) = U (B y)) (y : Y) :
    exp ℂ A (U y) = U (exp ℂ B y) := by
  have hp (n : ℕ) : (A^n) (U y) = U ((B^n) y) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',pow_succ',ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,ih,h]
  refine (exp_vector A (U y)).unique ((U.hasSum (exp_vector B y)).congr_fun fun n => ?_)
  rw [hp,map_smul]

def evolve (A : Op X) (t : ℝ) := exp ℂ (((t:ℂ)*Complex.I) • A)

theorem evolve_unitary {A : Op X} (hA : IsSelfAdjoint A) (t : ℝ) :
    evolve A t ∈ unitary (Op X) := by
  have hu : (t:ℂ)*Complex.I ∈ skewAdjoint ℂ := by
    rw [skewAdjoint.mem_iff,StarMul.star_mul,Complex.star_def,
      Complex.conj_I,Complex.conj_ofReal,neg_mul,mul_comm]
  exact NormedSpace.exp_mem_unitary_of_mem_skewAdjoint ℂ
    (IsSelfAdjoint.smul_mem_skewAdjoint hu hA)

theorem unitary_norm {U : Op X} (h : U ∈ unitary (Op X)) (x : X) :
    ‖U x‖ = ‖x‖ := by
  have hu : adjoint U * U = 1 := (unitary.mem_iff.mp h).1
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← inner_self_eq_norm_sq (𝕜:=ℂ),← adjoint_inner_right,
    ← ContinuousLinearMap.mul_apply,hu,ContinuousLinearMap.one_apply,inner_self_eq_norm_sq]

theorem act_flow (A : Mat I) (t : ℝ) :
    act I (flow A t) = evolve (act I A) t := by
  have h : Continuous (act I) := (act I).toAlgEquiv.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional
  rw [flow,NormedSpace.map_exp ℂ (act I) h,map_smul,evolve]

variable (b : HilbertBasis ℕ ℂ X) (f : I ↪ ℕ)

theorem place_flow (A : Mat I) (t : ℝ) (x : Vec I) :
    evolve (place b f A) t (synthesis b f x) = synthesis b f (act I (flow A t) x) := by
  rw [act_flow,evolve,evolve]
  apply intertwine_exp
  intro y
  rw [ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,
    place_synthesis,map_smul]

def pulses (A : ι → Op X) : List (ι × ℝ) → Op X
  | [] => 1
  | (i,t)::w => evolve (A i) t * pulses A w

theorem pulses_unitary {A : ι → Op X} (h : ∀ i, IsSelfAdjoint (A i)) (a : List (ι × ℝ)) :
    pulses A a ∈ unitary (Op X) := by
  induction a with
  | nil => exact (unitary _).one_mem
  | cons z w ih => exact (unitary _).mul_mem (evolve_unitary (h z.1) z.2) ih

theorem place_drive (A : ι → Mat I) (a : List (ι × ℝ)) (x : Vec I) :
    pulses (fun i => place b f (A i)) a (synthesis b f x) =
      synthesis b f (act I (drive A a) x) := by
  induction a with
  | nil => rw [pulses,drive,map_one,ContinuousLinearMap.one_apply,ContinuousLinearMap.one_apply]
  | cons z w ih =>
    rcases z with ⟨i,t⟩
    rw [pulses,drive,ContinuousLinearMap.mul_apply,ih,place_flow,map_mul,
      ContinuousLinearMap.mul_apply]

def Bracket.operator (A : ι → Op X) : Bracket ι → Op X
  | gen i => A i
  | comm p q => operator A p * operator A q - operator A q * operator A p

theorem place_eval (A : ι → Mat I) (q : Bracket ι) :
    q.operator (fun i => place b f (A i)) = place b f (q.eval A) := by
  induction q with
  | gen i => rfl
  | comm x y hx hy =>
    rw [Bracket.operator,Bracket.eval,hx,hy,place_sub,place_mul,place_mul]

#print axioms exp_vector
#print axioms intertwine_exp
#print axioms evolve
#print axioms evolve_unitary
#print axioms unitary_norm
#print axioms act_flow
#print axioms place_flow
#print axioms pulses
#print axioms pulses_unitary
#print axioms place_drive
#print axioms Bracket.operator
#print axioms place_eval
end ADM.Quantum.LieCompress
