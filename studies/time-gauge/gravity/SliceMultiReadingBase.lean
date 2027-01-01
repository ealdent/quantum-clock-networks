import SliceMultiVacuum
import SliceBranchTensorBase

/-! # The coefficient of a pair of normal advances -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Multi.Reading
open Pair Sample
open Sample.Binary (weights site coord pulse_slope)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {U : Surface → Surface} {S : Finset X} {f : Frame} {R : Surface}
  (F : Bool → Frame) (P : Op E) (h t : ℝ) (i k : Fin 3)

/-- Probe the i-th spatial coordinate at the origin. -/
def mark (i : Fin 3) (R : Surface) (ho : (0:X) ∈ S)
    (Φ : ↥(domain f S E)) : ↥(domain f S E) :=
  ⟨fun Y => reading R 0 (Pair.component (some i)) Y • Φ.val Y,
    Φ.property.multiply R ho (Pair.component (some i))⟩

theorem response (ho : (0:X) ∈ S) (hu : Direction f S U) (hg : Good f S R)
    (Φ : ↥(domain f S E)) :
    (((Complex.I * (h:ℂ)) • generator E h hu (mark i R ho Φ)).val R) =
    (h:ℂ)^2 • (((U R 0).2 i:ℂ) • Φ.val R) := by
  change (Complex.I * (h:ℂ)) • ((-Complex.I * (h:ℂ)) •
    delta f S U (fun Y => reading R 0 (Pair.component (some i)) Y • Φ.val Y) R) = _
  rw [delta_at hg, vary_coord Φ.property hg R ho _ (hu.regular hg),component_space]
  simp only [reading,sub_self,zero_smul,zero_add,Complex.coe_smul]
  rw [smul_smul,show Complex.I * (h:ℂ) * (-Complex.I * (h:ℂ)) = (h:ℂ)^2 by
    rw [show Complex.I * (h:ℂ) * (-Complex.I * (h:ℂ)) = -Complex.I^2*(h:ℂ)^2 by ring,
      Complex.I_sq,neg_neg,one_mul]]

def upper (f : Frame) (t : ℝ) (i k : Fin 3) :=
  f.up (jet (horizontal t) 0) (coord k) i

theorem compose_eq (f : Frame) :
    (compose f 1 0 (Symbol.pulse (k,false)) 0 (horizontal t) 0).2 i =
      upper f t i k := by
  simp only [compose,deform,lapseBracket,shiftBracket,Pi.zero_apply,Pi.one_apply,
    map_zero,sub_zero,zero_smul,zero_add,one_smul,pulse_slope,horizontal_space]
  simp [upper]
#print axioms response
#print axioms compose_eq

end Multi.Reading

end ADM.Slice
