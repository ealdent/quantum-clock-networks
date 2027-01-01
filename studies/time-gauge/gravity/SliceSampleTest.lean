import SliceSampleAction

/-! # Convergence tested after arbitrary fixed differential probes -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Sample
open Pair Shift Hardy
variable {f : Frame} {S : Finset X} {V' : Surface → Surface}

/-- A linear test of a section that commutes with every fixed map of its values. -/
structure Probe (f : Frame) (S : Finset X) where
  read (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] : ↥(domain f S E) →ₗ[ℂ] E
  natural {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (L : E →L[ℂ] F) (Ψ : ↥(domain f S E)) :
      read F (post f S L Ψ) = L (read E Ψ)

def atSurface (f : Frame) (S : Finset X) (R : Surface) : Probe f S where
  read _ := { toFun := fun Ψ => Ψ.val R, map_add' := by intros; rfl, map_smul' := by intros; rfl }
  natural _ _ := rfl

def Probe.before (p : Probe f S) (h : ℝ) (hv : Direction f S V') : Probe f S where
  read E := (p.read E).comp (generator E h hv)
  natural L Ψ := by
    simp only [LinearMap.comp_apply,← post_generator,p.natural]

def Approaches (Z : ℕ → ↥(domain f S Space)) (Ψ : ↥(domain f S H)) : Prop :=
  ∀ p : Probe f S, Tendsto (fun n => p.read Space (Z n) - raise n (p.read H Ψ)) atTop (𝓝 0)

theorem promoted (Ψ : ↥(domain f S H)) :
    Approaches (fun n => promote f S n Ψ) Ψ := by
  intro p
  simp only [promote,p.natural,sub_self]
  exact tendsto_const_nhds

#print axioms promoted

end Sample

end ADM.Slice
