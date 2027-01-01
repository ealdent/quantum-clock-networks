import TorusCanonicalStationary
import TorusCanonicalEncode

/-! # Linearity of the stationary error and its finite letter expansion -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Stationary
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Classical
open LatticeCharge (Site)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open AntiWick.Infinite (neutral End)
open ADM.Slice.Tidal
open ADM.Slice.Tidal.Fock (WaveMode)
open ADM.Slice.Tidal.Fock.Lift (Reserve)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1400000
variable {E : Fock.Lift.Scheme} {a s c ε : ℝ} {u : Atlas s c}
  {A : Finset Site} {K : Set ↥neutral}
variable (ρ : TorusQuantum.Width) (w : Window u a)

/-- The error is linear in the entire physical instrument, even though
the evolution used for the first term is nonlinear in the classical data. -/
def bankError (A : Finset Site) (β : ScaleTT.Frame) (h : ℝ) (n m : ℕ) (x : ↥neutral)
    (t : Reading a) : instruments →ₗ[ℂ] ↥neutral where
  toFun P := actual ρ w β h n m P t (dial s c A 0 x) - dial s c A 0 (free s c P t x)
  map_add' P Q := by
    have hPQ : (P+Q).val = P.val + Q.val := rfl
    simp only [actual,detector_add,free,hPQ,observe_add,ContinuousLinearMap.add_apply,map_add]
    abel
  map_smul' z P := by
    have hP : (z • P).val = z • P.val := rfl
    simp only [actual,detector_smul,free,hP,observe_smul,ContinuousLinearMap.smul_apply,
      map_smul,smul_sub, RingHom.id_apply]

variable (J : Reserve E) (R : ℕ) (L : Finset (Multiset WaveMode))

private theorem in_bank (i : L) :
    Inside (carrierSites J R L) (occupation J R i.val) :=
  occupation_inside J R i.val (sites_subset_carrierSites J R L i.property)

def bankLetter (i j : L) : instruments :=
  ⟨letter (in_bank J R L i) (in_bank J R L j)
     (occupation_charge J R i.val) (occupation_charge J R j.val),
   mem_instruments.mpr ⟨carrierSites J R L,letter_supported _ _ _ _,by
     rw [ContinuousLinearMap.star_eq_adjoint,letter_adjoint]
     exact letter_supported _ _ _ _⟩⟩

theorem bankLetter_norm (i j : L) : ‖(bankLetter J R L i j).val‖ = 1 :=
  letter_norm (in_bank J R L i) (in_bank J R L j) (occupation_charge J R i.val) (occupation_charge J R j.val)

theorem bankLetter_supported (i j : L) :
    Supported (carrierSites J R L) (bankLetter J R L i j).val :=
  letter_supported (in_bank J R L i) (in_bank J R L j) (occupation_charge J R i.val) (occupation_charge J R j.val)

theorem carrierOp_letters (B : Fock.Space →L[ℂ] Fock.Space) :
    carrierOp J R L B = ∑ i : L, ∑ j : L,
      ⟪waveBasis i.val,B (waveBasis j.val)⟫_ℂ • bankLetter J R L i j := by
  apply Subtype.ext
  change (carrierOp J R L B).val = instruments.subtype _
  rw [carrierOp,Encoding.encode_val,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum]
  rfl

theorem entry_le (B : Fock.Space →L[ℂ] Fock.Space) (i j : Multiset WaveMode) :
    ‖⟪waveBasis i,B (waveBasis j)⟫_ℂ‖ ≤ ‖B‖ := by
  refine (norm_inner_le_norm _ _).trans ?_
  rw [waveBasis.orthonormal.1 i,one_mul]
  exact (B.le_opNorm _).trans_eq (by rw [waveBasis.orthonormal.1 j,mul_one])

#print axioms bankError
#print axioms carrierOp_letters
#print axioms entry_le

end ADM.Quantum.Osgood.Quadratic.Canonical.Stationary
