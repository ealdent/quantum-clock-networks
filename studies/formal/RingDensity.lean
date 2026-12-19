import Formal.RingRadon
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
The matrix density can be made positive everywhere. Squaring on
the closed positive cone is a continuous injection of Polish spaces.
Its Borel inverse gives a measurable square root without choices of
eigenbases or rank stratification.
-/
noncomputable section
namespace RingDensity
open MeasureTheory Matrix RingGram RingRadon RingImplementation
open scoped ComplexOrder MatrixOrder

universe u
variable {Ω : Type u} [MeasurableSpace Ω] {D : Type} [Fintype D]

def square (p : cone D) : Entries D := entries ((Matrix.of p.val) * (Matrix.of p.val))

theorem embedding : MeasurableEmbedding (square (D := D)) := by
  classical
  haveI : PolishSpace (cone D) := closed.polishSpace
  apply Continuous.measurableEmbedding
  · have h : Continuous (fun p : cone D => Matrix.of p.val) := continuous_subtype_val
    exact h.matrix_mul h
  intro p q h
  have e : (Matrix.of p.val)^2 = (Matrix.of q.val)^2 := by
    rw [sq,sq]
    exact congrArg Matrix.of h
  have pos (a : cone D) : 0 ≤ Matrix.of a.val :=
    (show (Matrix.of a.val).PosSemidef from a.property).nonneg
  have d := congrArg CFC.sqrt e
  rw [CFC.sqrt_sq _ (pos p),CFC.sqrt_sq _ (pos q)] at d
  exact Subtype.ext (congrArg entries d)

variable (Q : PositiveMeasure Ω D)

open Classical in
def safe (x : Ω) : Entries D := if Q.raw x ∈ cone D then Q.raw x else 0

theorem measurable : Measurable (safe Q) :=
  Measurable.ite (Q.measurable closed.measurableSet) Q.measurable measurable_const

theorem agrees : safe Q =ᵐ[Q.law] Q.raw := Q.psd.mono fun _ h => if_pos h

theorem positive (x : Ω) : (Matrix.of (safe Q x)).PosSemidef := by
  unfold safe
  split
  · exact ‹Q.raw x ∈ cone D›
  exact PosSemidef.zero

theorem integrable : Integrable (safe Q) Q.law := Q.integrable.congr (agrees Q).symm

theorem recover {s : Set Ω} (hs : MeasurableSet s) :
    (∫ x in s, safe Q x ∂Q.law) = entries (Q.value s) :=
  (integral_congr_ae (ae_restrict_of_ae (agrees Q))).trans (Q.recover hs)

theorem total : (∫ x, safe Q x ∂Q.law) = entries (Q.value Set.univ) := by
  simpa using recover Q MeasurableSet.univ

variable [DecidableEq D]
def root (x : Ω) : Mat D := CFC.sqrt (Matrix.of (safe Q x))

theorem factor (x : Ω) : gram (root Q x) = Matrix.of (safe Q x) :=
  RingRealize.root_gram (positive Q x)

theorem measurable_root : Measurable (fun x => entries (root Q x)) := by
  let g (x : Ω) : cone D :=
    ⟨entries (root Q x),Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)⟩
  have mg : Measurable g := by
    apply embedding.measurable_comp_iff.mp
    have eq : square ∘ g = safe Q := by
      funext x
      change entries (CFC.sqrt (Matrix.of (safe Q x)) * CFC.sqrt (Matrix.of (safe Q x))) = _
      rw [CFC.sqrt_mul_sqrt_self _ (positive Q x).nonneg]
      rfl
    rw [eq]
    exact measurable Q
  exact measurable_subtype_coe.comp mg

end RingDensity
