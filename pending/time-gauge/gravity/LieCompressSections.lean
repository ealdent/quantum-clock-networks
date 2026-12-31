import LieCompressStrong

/-! # Prescribing arbitrary bounded self-adjoint limiting generators -/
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

variable (b : HilbertBasis ℕ ℂ X) (n : ℕ)

theorem projection_bound (x : X) : ‖projection b n x‖ ≤ ‖x‖ := by
  let J := synthesis b (first n)
  have h : ‖J‖ ≤ 1 := by
    refine J.opNorm_le_bound zero_le_one fun y => ?_
    rw [one_mul]
    exact (synthesis_norm b (first n) y).le
  rw [projection,ContinuousLinearMap.comp_apply,synthesis_norm]
  refine ((adjoint J).le_opNorm x).trans ?_
  rw [adjoint.norm_map]
  exact mul_le_of_le_one_left (norm_nonneg _) h

def finitePart (A : Op X) : Mat (Fin n) :=
  let J := synthesis b (first n)
  (act _).symm ((adjoint J).comp (A.comp J))

theorem finitePart_hermitian {A : Op X} (hA : IsSelfAdjoint A) :
    (finitePart b n A).IsHermitian := by
  let J := synthesis b (first n)
  have h : IsSelfAdjoint ((adjoint J).comp (A.comp J)) := by
    change adjoint ((adjoint J).comp (A.comp J)) = _
    rw [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint,hA.adjoint_eq,ContinuousLinearMap.comp_assoc]
  exact h.map (act _).symm

theorem place_finitePart (A : Op X) (x : X) :
    place b (first n) (finitePart b n A) x = projection b n (A (projection b n x)) := by
  simp only [place,finitePart,StarAlgEquiv.apply_symm_apply,projection,ContinuousLinearMap.comp_apply]

theorem finitePart_bound (A : Op X) (x : X) :
    ‖place b (first n) (finitePart b n A) x‖ ≤ ‖A‖*‖x‖ := by
  rw [place_finitePart]
  exact (projection_bound _ _ _).trans ((A.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (projection_bound _ _ _) (norm_nonneg _)))

theorem finitePart_limit (A : Op X) (x : X) :
    Tendsto (fun m => place b (first m) (finitePart b m A) x) atTop (𝓝 (A x)) := by
  simp only [place_finitePart]
  have h (y : X) : Tendsto (fun m => projection b m y) atTop (𝓝 ((1 : Op X) y)) :=
    projection_tendsto b y
  exact varying (C:=1) (fun m y => by rw [one_mul];exact projection_bound b m y) h
    ((A.continuous.tendsto x).comp (projection_tendsto b x))

theorem finitePart_flow (A : Op X) (x : X) (t : ℝ) :
    Tendsto (fun m => evolve (place b (first m) (finitePart b m A)) t x) atTop
      (𝓝 (evolve A t x)) := by
  let z := (t:ℂ)*Complex.I
  refine strong_exp (C:=‖z‖*‖A‖) (by positivity) ?_ ?_ x
  · intro m y
    rw [ContinuousLinearMap.smul_apply,norm_smul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (finitePart_bound b m A y) (norm_nonneg z)
  intro y
  exact (finitePart_limit b A y).const_smul z

theorem finitePart_pulses {A : ι → Op X} (hA : ∀ i, IsSelfAdjoint (A i))
    (a : List (ι × ℝ)) (x : X) :
    Tendsto (fun m => pulses (baseline b (fun i => finitePart b m (A i))) a x)
      atTop (𝓝 (pulses A a x)) := by
  induction a with
  | nil => exact tendsto_const_nhds
  | cons z w ih =>
    rcases z with ⟨i,t⟩
    simp only [pulses,ContinuousLinearMap.mul_apply]
    apply varying (C:=1) _ (fun y => finitePart_flow b (A i) y t) ih
    intro m y
    have h := place_hermitian b (first m) (finitePart_hermitian b m (hA i))
    rw [unitary_norm (evolve_unitary h t),one_mul]

/-- No link between the requested bracket entries T and the chosen limit
generators A is assumed. All fixed finite pulse lists converge strongly. -/
theorem arbitrary_dynamics [Countable ι] {T : Bracket ι → Mat ℕ}
    (hT : Compatible Set.univ T) {A : ι → Op X} (hA : ∀ i, IsSelfAdjoint (A i)) :
    ∃ R : ℕ → ι → Op X,
      Matches b T (fun m => baseline b (fun i => finitePart b m (A i))) R ∧
      (∀ i t x, Tendsto (fun m => evolve (R m i) t x) atTop (𝓝 (evolve (A i) t x))) ∧
      ∀ a : List (ι × ℝ), ∀ x : X,
        Tendsto (fun m => pulses (R m) a x) atTop (𝓝 (pulses A a x)) := by
  obtain ⟨R,h⟩ := diagonal b hT (fun m i => finitePart b m (A i))
    (fun m i => finitePart_hermitian b m (hA i))
  exact ⟨R,h,fun i t x => h.transfer_flow i t x _ (finitePart_flow b (A i) x t),
    fun a x => h.transfer (fun _ => a) x _ (finitePart_pulses b hA a x)⟩

#print axioms projection_bound
#print axioms finitePart
#print axioms finitePart_hermitian
#print axioms place_finitePart
#print axioms finitePart_bound
#print axioms finitePart_limit
#print axioms finitePart_flow
#print axioms finitePart_pulses
#print axioms arbitrary_dynamics
end ADM.Quantum.LieCompress
