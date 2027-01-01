import TorusCanonicalWordBase
/-! # A unitary qubit circuit for any two paths -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Surface.Coherent
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick.Infinite (neutral End)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open TorusSpace (R)
open ADM.Slice.Tidal
open ADM.Slice.GraphFlux (Spacelike Data Index probeFactor)
open ADM.Slice.GraphFlux.ProperNormal.Horizon
open ADM.Slice.Pointer (Ports Gate)
open ADM.Slice.Block (join)
open Fock.Lift (Reserve)
open Pair.Sample (IsPOVM ev)
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1000000
set_option maxRecDepth 3900
variable {E : Fock.Lift.Scheme} {s c a : ℝ} {u : Atlas s c}
  {ρ : TorusQuantum.Width} {w : Window u a} {J : Reserve E} {D : Layout J}
  {K : Set Fock.Space} {ε C h : ℝ} {P : Apparatus ρ w D}
  {N : ℝ → ℕ} {n m : ℕ} {b : Trial} {α : ℝ} {β : ScaleTT.Frame}
  {l v : Word}


variable (W : Built P h n b) (l v : Word) (α : ℝ)

/-- Hardware port convention. True is the plus port. -/
def port (d : Bool) : End :=
  (1/2:ℂ) • (path W l + bias d • (circle α • path W v))

def effect (i : Fin 2) : End := Successive.outcome (port W l v α) (i == 0)

def circuit : Gate (Ports ↥neutral) :=
  ADM.Slice.Pointer.circuit (Causal.gate (path_unitary W l))
    (Causal.gate (Back.scaled (path_unitary W v) (circle_norm α)))

theorem port_plus : port W l v α true = (1/2:ℂ) • (path W l + circle α • path W v) := by
  simp only [port,bias,↓reduceIte,one_smul]

theorem port_minus : port W l v α false = (1/2:ℂ) • (path W l - circle α • path W v) := by
  apply ContinuousLinearMap.ext
  intro y
  simp only [port,bias,Bool.false_eq_true,↓reduceIte,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.neg_apply,neg_smul,one_smul,sub_eq_add_neg]

theorem circuit_eq (y : ↥neutral) : circuit W l v α (join y 0) =
    join (port W l v α true y) (port W l v α false y) := by
  rw [circuit,ADM.Slice.Pointer.circuit_formula,port_plus,port_minus]
  rfl

theorem port_mem (d : Bool) : port W l v α d ∈ instruments :=
  instruments.smul_mem (instruments.add_mem (path_mem W l)
    (instruments.smul_mem (instruments.smul_mem (path_mem W v) _) _)) _

theorem effect_mem (i : Fin 2) : effect W l v α i ∈ instruments :=
  instruments.mul_mem (instruments.star_mem' (port_mem W l v α _)) (port_mem W l v α _)

theorem born (i : Fin 2) (y : ↥neutral) :
    ev y (effect W l v α i) = ‖port W l v α (i == 0) y‖^2 :=
  Successive.born _ _ _

theorem povm : IsPOVM (effect W l v α) := by
  refine ⟨fun i => ?_,fun i y => ?_,?_⟩
  · unfold IsSelfAdjoint effect Successive.outcome
    generalize port W l v α (i == 0) = T
    exact (star_mul (star T) T).trans (congrArg (fun B : End => star T * B) (star_star T))
  · rw [born]; exact sq_nonneg _
  rw [Fin.sum_univ_two]
  change star (port W l v α true) * port W l v α true +
    star (port W l v α false) * port W l v α false = 1
  rw [port_plus,port_minus,ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.star_eq_adjoint]
  exact ADM.Slice.Pointer.complete (Causal.gate (path_unitary W l))
    (Causal.gate (Back.scaled (path_unitary W v) (circle_norm α)))

theorem port_total (y : ↥neutral) :
    ‖port W l v α true y‖^2 + ‖port W l v α false y‖^2 = ‖y‖^2 := by
  rw [← ADM.Slice.Block.join_sq,← circuit_eq,(circuit W l v α).norm_map,
    ADM.Slice.Block.join_sq,norm_zero,zero_pow (by decide : 2 ≠ 0),add_zero]

theorem port_norm (d : Bool) (y : ↥neutral) : ‖port W l v α d y‖ ≤ ‖y‖ := by
  have ht := port_total W l v α y
  apply le_of_sq_le_sq _ (norm_nonneg _)
  cases d
  · exact (le_add_of_nonneg_left (sq_nonneg _)).trans_eq ht
  · exact (le_add_of_nonneg_right (sq_nonneg _)).trans_eq ht

#print axioms port_plus
#print axioms port_minus
#print axioms circuit_eq
#print axioms port_mem
#print axioms effect_mem
#print axioms born
#print axioms povm
#print axioms port_total
#print axioms port_norm

end ADM.Quantum.Osgood.Quadratic.Canonical.Surface.Coherent
