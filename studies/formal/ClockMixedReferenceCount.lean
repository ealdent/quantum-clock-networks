import Formal.ClockMixedReferenceCanonical

/-!
Using the full energy spectrum produces at most one level per
dimension. The smaller count of occupied levels is sufficient.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.MixedReference
open Readout Resonance Register Offset Apparatus Grouped

open Selection Witness BinaryStates
open scoped ComplexOrder MatrixOrder Kronecker
variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
variable {H P : Operator X} {K : Operator Y} {E : I → ℝ}

variable (D : Device H Y)

abbrev SpectrumIndex := Set.range (Reservoir.energyBasis D.herm).energy

def bands : Bands D.law (fun i : SpectrumIndex D => i.val) :=
  fromLevels D.herm Subtype.val_injective (Storage.cover (Reservoir.energyBasis D.herm))

def count := Fintype.card (Support D (bands D))

theorem count_le : count D ≤ Fintype.card Y := by
  let g := (Reservoir.energyBasis D.herm).energy
  have t : Function.Surjective (Set.rangeFactorization g) := by
    rintro ⟨y,x,rfl⟩
    exact ⟨x,rfl⟩
  exact (support_le D (bands D)).trans
    ((Fintype.card_le_of_surjective _ t).trans_eq (Fintype.card_fin _))

theorem compress (s : SymmetricOp H) :
    ∃ (Z : Type) (_ : Fintype Z) (A : Challenge.Reader H Z), Fintype.card Z = count D ∧
      ∀ ρ : Mat X, ρ.PosSemidef → D.yes ρ = probability (induced A) ρ := by
  obtain ⟨f,A,_,_,v⟩ := canonical D (bands D) s
  refine ⟨_,f,A,?_,v⟩
  have same (M N : Fintype (Support D (bands D))) :
      @Fintype.card _ M = @Fintype.card _ N := by rw [Subsingleton.elim M N]
  exact same _ _

theorem ray_equiv {Z : Type} [Fintype Z] {A : Challenge.Reader H Z}
    (v : ∀ ρ : Mat X, ρ.PosSemidef → D.yes ρ = probability (induced A) ρ)
    (x : X → ℂ) : D.yes (ray x) = A.yes x := by
  rw [v _ (ray_psd _),prob_ray,BinaryStates.recover]

end ClockNetwork.MixedReference
