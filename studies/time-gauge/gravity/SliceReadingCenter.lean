import SliceWeakIntegral
import SliceMean

/-! # Commutation extends to local and integrated readings -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open Pair MeasureTheory
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {G : Pair.Field E} {g : ℝ → X → Block E} {D Y : Op E} {t : ℝ}

omit [CompleteSpace E] in
theorem OnBox.local_central (h : OnBox G g t) (ho : ∀ x v w, Commute D (G t x v w))
    {F : X → Op E} (hf : LocalRead (jointReads G g) t F) :
    ∀ᵐ x ∂cell, Commute (F x) D := by
  filter_upwards [ae_restrict_mem (show MeasurableSet slopeBox from measurableSet_Icc)] with x hx
  apply hf x hx
  have hi (i j : TiltIndex) : Commute (tiltMatrix (G t x) i j) D :=
    (ho x (tiltAxis i) (tiltAxis j)).symm
  letI : Invertible (tiltMatrix (G t x)) := ⟨g t x,(h.inverse x hx).1,(h.inverse x hx).2⟩
  rintro (⟨i,j⟩|⟨i,j⟩)
  · exact hi i j
  · exact tilt_inverse_entry_commute (M := tiltMatrix (G t x)) hi i j

theorem Fits.central (h : Fits G g t Y) (ho : ∀ x v w, Commute D (G t x v w)) :
    Commute D Y := by
  obtain ⟨L,hr⟩ := h.reads
  apply Commute.symm
  apply hr.central
  rintro _ _ ⟨F,hf,hi,rfl,rfl⟩
  exact (commute_integral hi (h.box.local_central ho hf))

theorem WeakFits.central (h : WeakFits G g t Y) (ho : ∀ x v w, Commute D (G t x v w)) :
    Commute D Y := by
  obtain ⟨L,hr⟩ := h.reads
  apply Commute.symm
  apply hr.central
  rintro _ _ ⟨F,hf,a,hi,rfl,rfl⟩
  exact (hi.commute (h.box.local_central ho hf))

#print axioms OnBox.local_central
#print axioms Fits.central
#print axioms WeakFits.central

end ADM.Slice
