import TorusCanonicalEncodeBasis

/-! # Actual neutral instruments for finite sets of radiative labels -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Classical
open LatticeCharge (Site)
open AntiWick (basis basis_left)
open AntiWick.Infinite (neutral End AllOcc momentum ket)
open ADM.Slice.Tidal
open ADM.Slice.Tidal.Fock (WaveMode slots allSlots)
open ADM.Slice.Tidal.Fock.Lift (Reserve)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1200000
variable {E : Fock.Lift.Scheme} {K K' : Set Fock.Space} {ε C : ℝ}

variable (J : Reserve E) (R : ℕ) (L : Finset (Multiset WaveMode))
  (B : Fock.Space →L[ℂ] Fock.Space)

theorem occupation_injective : Function.Injective (occupation J R) := by
  intro μ ν h
  have hh : encoded J R μ = encoded J R ν := Fock.allSlots_injective h
  apply Fock.slots_injective
  apply J.inj R
  rw [← encoded_slots J R μ,← encoded_slots J R ν,hh]

def carrierSites : Finset Site := L.biUnion (sites J R)

theorem sites_subset_carrierSites {μ : Multiset WaveMode} (hμ : μ ∈ L) :
    sites J R μ ⊆ carrierSites J R L := Finset.subset_biUnion_of_mem _ hμ

private theorem block_inside (i : L) : Inside (carrierSites J R L) (occupation J R i.val) :=
  occupation_inside J R i.val (sites_subset_carrierSites J R L i.property)

private theorem block_injective :
    Function.Injective (fun i : L => occupation J R i.val) :=
  (occupation_injective J R).comp Subtype.val_injective

private theorem block_orthonormal :
    Orthonormal ℂ (fun i : L => waveBasis i.val) :=
  waveBasis.orthonormal.comp Subtype.val Subtype.val_injective

/-- Matrix compression on the selected signed-wave labels with their
reserve occupations. Spectators include the unselected wave pairs and all shears. -/
def carrierOp : instruments :=
  Encoding.encode (μ:=fun i : L => occupation J R i.val)
    (block_inside J R L) (fun i => occupation_charge J R i.val) (fun i => waveBasis i.val) B

theorem carrierOp_supported : Supported (carrierSites J R L) (carrierOp J R L B).val :=
  Encoding.encode_supported _ _ _ _

theorem carrierOp_star_supported :
    Supported (carrierSites J R L) (star (carrierOp J R L B).val) :=
  Encoding.encode_star_supported _ _ _ _

theorem carrierOp_norm : ‖(carrierOp J R L B).val‖ ≤ ‖B‖ :=
  Encoding.encode_norm _ _ (block_injective J R L) (block_orthonormal L) B

theorem carrierOp_star : star (carrierOp J R L B) = carrierOp J R L (star B) :=
  Encoding.encode_star _ _ _ _

theorem carrierOp_adjoint : (carrierOp J R L B).val.adjoint = (carrierOp J R L B.adjoint).val :=
  Encoding.encode_adjoint _ _ _ _

theorem carrierOp_self (hB : IsSelfAdjoint B) : IsSelfAdjoint (carrierOp J R L B).val :=
  Encoding.encode_self _ _ _ _ hB

theorem carrierOp_ket {μ : Multiset WaveMode} (hμ : μ ∈ L) :
    (carrierOp J R L B).val (J.physical R (waveBasis μ)) =
      J.physical R (carrierCut L (B (waveBasis μ))) := by
  have hk (ν : Multiset WaveMode) : J.physical R (waveBasis ν) =
      ket (occupation J R ν) (occupation_charge J R ν) := by
    rw [waveBasis_apply,physical_ket]
  rw [hk,carrierCut_sum,map_sum]
  simp only [map_smul,hk]
  exact Encoding.encode_ket (block_inside J R L) (fun i => occupation_charge J R i.val)
    (block_injective J R L) (fun i => waveBasis i.val) B ⟨μ,hμ⟩

theorem carrierOp_cut (x : Fock.Space) :
    (carrierOp J R L B).val (J.physical R (carrierCut L x)) =
      J.physical R (carrierCut L (B (carrierCut L x))) := by
  rw [carrierCut_apply L x]
  simp only [map_sum,map_smul]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  rw [carrierOp_ket J R L B hμ]

#print axioms occupation_injective
#print axioms carrierOp_supported
#print axioms carrierOp_star_supported
#print axioms carrierOp_star
#print axioms carrierOp_adjoint
#print axioms carrierOp_self
#print axioms carrierOp_norm
#print axioms carrierOp_ket
#print axioms carrierOp_cut

end ADM.Quantum.Osgood.Quadratic.Canonical
