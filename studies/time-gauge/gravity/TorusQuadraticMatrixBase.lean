import TorusQuadraticInstruments
import TorusQuadraticLetters
import TorusOccupationMoment

/-! # Encoding a finite orthonormal block on selected travelling waves -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Encoding
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Classical
open LatticeCharge (Site)
open AntiWick (basis basis_left)
open AntiWick.Infinite (neutral End AllMode AllOcc Space momentum ket)
open AntiWick.Infinite.Occupation (fock_mass)
open Letters (Rest rest inside_add outside_add)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {A : Finset Site} {μ : ι → AllOcc}

variable (ha : ∀ i, Inside A (μ i)) (hm : ∀ i, momentum (μ i) = 0)
  (e : ι → E) (B : E →L[ℂ] E)

private theorem sum_supported {α : Type*} (g : α → End) (h : ∀ i, Supported A (g i))
    (S : Finset α) : Supported A (∑ i ∈ S, g i) := by
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero_supported _
  | @insert i S hi ih => rw [Finset.sum_insert hi]; exact (h i).add ih

private def raw : End :=
  ∑ i, ∑ j, ⟪e i,B (e j)⟫_ℂ • letter (ha i) (ha j) (hm i) (hm j)

private theorem raw_supported : Supported A (raw ha hm e B) := by
  unfold raw
  exact sum_supported _ (fun i => sum_supported _ (fun j =>
    (letter_supported (ha i) (ha j) (hm i) (hm j)).scale _) _) _

variable [CompleteSpace E]

private theorem raw_star : star (raw ha hm e B) = raw ha hm e (star B) := by
  unfold raw
  erw [star_sum,Finset.sum_comm (f:=fun i j =>
    ⟪e i,(star B) (e j)⟫_ℂ • letter (ha i) (ha j) (hm i) (hm j))]
  refine Finset.sum_congr rfl fun i _ => ?_
  erw [star_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  erw [star_smul,ContinuousLinearMap.star_eq_adjoint,letter_adjoint,
    ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right,
    Complex.star_def,inner_conj_symm]

/-- The finite matrix of B, acting as the identity on the spectators
and as zero on the orthogonal active complement. -/
def encode : instruments :=
  ⟨raw ha hm e B,mem_instruments.mpr ⟨A,raw_supported ha hm e B,by
    rw [raw_star]; exact raw_supported ha hm e _⟩⟩

theorem encode_val : (encode ha hm e B).val =
    ∑ i, ∑ j, ⟪e i,B (e j)⟫_ℂ • letter (ha i) (ha j) (hm i) (hm j) := rfl

theorem encode_supported : Supported A (encode ha hm e B).val :=
  raw_supported ha hm e B

theorem encode_star_supported : Supported A (star (encode ha hm e B).val) :=
  (raw_star ha hm e B).symm ▸ raw_supported ha hm e (star B)

theorem encode_star : star (encode ha hm e B) = encode ha hm e (star B) :=
  Subtype.ext (raw_star ha hm e B)

theorem encode_adjoint :
    (encode ha hm e B).val.adjoint = (encode ha hm e B.adjoint).val :=
  raw_star ha hm e B

theorem encode_self (h : IsSelfAdjoint B) : IsSelfAdjoint (encode ha hm e B).val := by
  change star (raw ha hm e B) = raw ha hm e B
  rw [raw_star,h.star_eq]

#print axioms encode_val
#print axioms encode_supported
#print axioms encode_star_supported
#print axioms encode_star
#print axioms encode_adjoint
#print axioms encode_self

end ADM.Quantum.Osgood.Quadratic.Encoding
