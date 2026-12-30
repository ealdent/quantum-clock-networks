import ExpandingSpatial
import OscillatorProfile

/-! # Faithful profile sections on the smooth ADM domain -/
noncomputable section
namespace ADM.Quantum.Response
open TorusSpace Wheeler HJ Retarded
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1100000

open HalfFock (P embed Space)
open HalfFock.Oscillator (generator)
open HalfFock.Oscillator.Profile (Positive)
open scoped InnerProductSpace

/-- This is a common core for comparing the two equations. The clock
and the scalar both range over functions of space. -/
inductive Cylinder (m : ℝ) : Wave → (R → P) → Prop
  | simple (a p : P) : Cylinder m (jointTest m a p) (fun σ => a.val σ • p)
  | add {v w : Wave} {F G : R → P} :
    Cylinder m v F → Cylinder m w G → Cylinder m (v+w) (fun σ => F σ + G σ)

def Represents (m : ℝ) (v : Wave) (F : R → P) :=
  ∀ z, v.val z = (F (sigma z)).val (coordinate m z)

theorem joint_range {m : ℝ} (hm : 0 < m) {σ : R} (h : Positive σ) (f : R) :
    ∃ z : Q, sigma z = σ ∧ coordinate m z = f := by
  let z := Half.profile h 0
  refine ⟨_,?_,coordinate_full hm z f⟩
  rw [fixed_sigma]
  exact Half.profile_half h 0

variable {m : ℝ} {v w : Wave} {F G : R → P}
theorem Cylinder.represents (h : Cylinder m v F) : Represents m v F := by
  induction h with
  | simple a p => exact joint_at m a p
  | add _ _ i j => exact fun z => congrArg₂ (· + ·) (i z) (j z)

theorem Represents.equivalence (hm : 0 < m) (h : Represents m v F) (k : Represents m w G) :
    v = w ↔ ∀ σ, Positive σ → embed (F σ) = embed (G σ) := by
  constructor
  · intro e σ hσ
    apply congrArg embed
    apply HalfFock.ext
    intro f
    obtain ⟨z,rfl,rfl⟩ := joint_range hm hσ f
    rw [← h,e,k]
  · intro e
    apply Subtype.ext
    funext z
    rw [h,k,HalfFock.embed_injective (e _ (positive_clock z))]

/-- A profile equation written in terms of the actual Hilbert derivative.
The derivative is not postulated for each generator separately. -/
def ProfileEquation (m : ℝ) (F : R → P) (a : ℂ) (r : R → R)
    (B : R → Module.End ℂ P) (v : Wave) :=
  ∃ G : R → P, Represents m v G ∧
    ∀ σ, Positive σ → HasDerivAt
      (fun t : ℝ => a • embed (F (σ + t • r σ))) (embed (G σ) - embed (B σ (F σ))) 0

theorem ProfileEquation.add {a : ℂ} {r : R → R} {B : R → Module.End ℂ P}
    (h : ProfileEquation m F a r B v) (k : ProfileEquation m G a r B w) :
    ProfileEquation m (fun σ => F σ + G σ) a r B (v+w) := by
  obtain ⟨S,i,j⟩ := h
  obtain ⟨T,l,o⟩ := k
  refine ⟨fun σ => S σ + T σ,fun z => congrArg₂ (· + ·) (i z) (l z),fun σ hσ => ?_⟩
  simp only [map_add,smul_add]
  rw [show embed (S σ) + embed (T σ) - (embed (B σ (F σ)) + embed (B σ (G σ))) =
      (embed (S σ) - embed (B σ (F σ))) + (embed (T σ) - embed (B σ (G σ))) by abel]
  exact (j σ hσ).add (o σ hσ)

theorem derivative_simple (a p : P) (r σ : R) (z : ℂ) :
    HasDerivAt (fun t : ℝ => z • embed (a.val (σ + t • r) • p))
      ((z * (HalfFock.d r a).val σ) • embed p) 0 := by
  simp only [map_smul,smul_smul]
  simpa only [zero_smul,add_zero] using
    (((HalfFock.deriv r σ a 0).const_mul z).smul_const (embed p))

#print axioms joint_range
#print axioms Cylinder.represents
#print axioms Represents.equivalence
#print axioms ProfileEquation.add
#print axioms derivative_simple

end ADM.Quantum.Response
