import TorusSharpBargmannBase
import TorusOsgoodLift

/-! # Isometric insertion of one shear mode into the physical Hilbert space -/
noncomputable section
namespace ADM.Quantum.Sharp
open MeasureTheory AntiWick
open scoped Topology Real InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1200000
variable {f : ℝ → ℝ} {C : ℝ}

open AntiWick.Infinite (AllMode neutral neutral_closed momentum basis_mem vacuum)
open Osgood (Detector Probe Spectator Tail fill fill_basis)

/-- Choose one homogeneous shear and leave every other mode empty. -/
def port (i : Fin 5) : Unit ↪ AllMode :=
  ⟨fun _ => .inl i,fun _ _ _ => Subsingleton.elim _ _⟩

private def rest (i : Fin 5) : Tail (port i) := ⟨0,by simp⟩

theorem seat_momentum (i : Fin 5) (μ : Multiset Unit) : momentum (μ.map (port i)) = 0 := by
  funext j
  induction μ using Multiset.induction_on with
  | empty => simp [momentum]
  | cons a μ ih =>
    change ((μ.map (port i)).map (AntiWick.Infinite.component j)).sum = 0 at ih
    rw [momentum,Multiset.map_cons,Multiset.map_cons,Multiset.sum_cons,ih]
    simp [port,AntiWick.Infinite.component]

private theorem seat_mem (i : Fin 5) (x : Fock Unit) : fill (rest i) x ∈ neutral := by
  have hs := (fill (rest i)).toContinuousLinearMap.hasSum ((basis Unit).hasSum_repr x)
  refine neutral_closed.mem_of_tendsto hs ?_
  refine Filter.Eventually.of_forall (fun s => Submodule.sum_mem _ (fun μ _ => ?_))
  change fill (rest i) (x μ • basis Unit μ) ∈ neutral
  rw [map_smul]
  apply Submodule.smul_mem
  change fill (rest i) (basis Unit μ) ∈ neutral
  rw [fill_basis]
  change basis AllMode (μ.map (port i) + 0) ∈ neutral
  rw [add_zero]
  exact basis_mem _ (seat_momentum i μ)

def seat (i : Fin 5) : Fock Unit →ₗᵢ[ℂ] ↥neutral where
  toLinearMap := (fill (rest i)).toLinearMap.codRestrict neutral (seat_mem i)
  norm_map' := fun x => (fill (rest i)).norm_map x

theorem seat_basis (i : Fin 5) (μ : Multiset Unit) :
    (seat i (basis Unit μ)).val = basis AllMode (μ.map (port i)) := by
  change fill (rest i) (basis Unit μ) = _
  rw [fill_basis]
  exact congrArg (basis AllMode) (add_zero _)

theorem seat_empty (i : Fin 5) : seat i (basis Unit 0) = vacuum := by
  apply Subtype.ext
  rw [seat_basis]
  rfl

theorem seat_vacuum (i : Fin 5) : seat i (vector 0) = vacuum := by
  rw [vector_zero,seat_empty]

private theorem slice_inner (i : Fin 5) (y : Fock AllMode) (x : Fock Unit) :
    ⟪Osgood.slice (rest i) y,x⟫_ℂ = ⟪y,fill (rest i) x⟫_ℂ :=
  ContinuousLinearMap.adjoint_inner_left (fill (rest i)).toContinuousLinearMap x y

/-- The restriction holds for every real bounded measurable symbol at
this shear, including dependence on both canonical quadratures. -/
theorem seat_detector (i : Fin 5) (f : (Unit → ℂ) → ℝ) (hf : Measurable f)
    {C : ℝ} (hC : ∀ z, |f z| ≤ C) (A : Detector) (hA : ∀ z, A.value z = f (z ∘ port i))
    (x : Fock Unit) :
    A.act (seat i x) = seat i (AntiWick.operator f hf hC x) := by
  let F : Probe Unit := ⟨f,hf,C,hC⟩
  have hl : A.Lifts (port i) F := hA
  have ht : Spectator (port i) (AntiWick.operator f hf hC) A.op := by
    rw [hl.op_eq]
    exact Spectator.of_basis fun a b μ ν =>
      AntiWick.Infinite.operator_tensor (port i) f hf hC μ ν a.val b.val a.property b.property
  apply Subtype.ext
  change A.op (fill (rest i) x) = fill (rest i) (AntiWick.operator f hf hC x)
  refine ext_inner_left ℂ fun y => ?_
  rw [← ContinuousLinearMap.adjoint_inner_left,A.toProbe.symmetric.adjoint_eq,
    ← slice_inner,ht (rest i),← slice_inner,
    ← ContinuousLinearMap.adjoint_inner_left (AntiWick.operator f hf hC),
    (AntiWick.operator_selfAdjoint f hf hC).adjoint_eq]

theorem seat_act (i : Fin 5) (hf : Continuous f) (hC : ∀ x, |f x| ≤ C)
    (A : Detector) (hA : ∀ z, A.value z = f (z (.inl i)).re) (x : Fock Unit) :
    A.act (seat i x) = seat i (AntiWick.operator (fun y : Unit → ℂ => f (y ()).re)
      (hf.measurable.comp (Complex.continuous_re.measurable.comp (measurable_pi_apply ())))
      (fun y => hC (y ()).re) x) :=
  seat_detector i _ _ _ A hA x

#print axioms seat_momentum
#print axioms seat_basis
#print axioms seat_empty
#print axioms seat_vacuum
#print axioms seat_detector
#print axioms seat_act

end ADM.Quantum.Sharp
