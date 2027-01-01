import GowdyVolumeEscapeFamily
import GowdyVolumeSubtractRelative

/-! # Position tightness on varying Hilbert spaces

The position is read after the signed Fourier transform. Both tails
are controlled without choosing a dynamics or a launch time. -/

noncomputable section
namespace ADM.Gowdy.VolumeTight
open Filter History MeasureTheory Set VolumeFlow VolumeProp VolumeTrace VolumeCurrent VolumeEscape
open VolumeSubtract (run scalar mass)
open ArealFourier (fourier)
open ArealWindow (event event_ae event_inner event_le event_idem)
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1100000
set_option maxRecDepth 3200

variable {ι : Type*} {E : ι → Type} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℂ (E i)] [∀ i, CompleteSpace (E i)]
  {u : Filter ι} {A : ∀ i, Model (E i)} {X : ∀ i, Kin (E i)}
  {t : ι → ℝ} {M d ε : ℝ}

def LowerPosition (u : Filter ι) (X : ∀ i, Kin (E i)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ l : ℝ, ∀ᶠ i in u, ‖left l (fourier (X i))‖^2 < ε

def UpperPosition (u : Filter ι) (X : ∀ i, Kin (E i)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, ∀ᶠ i in u, ‖right r (fourier (X i))‖^2 < ε

def TightPosition (u : Filter ι) (X : ∀ i, Kin (E i)) : Prop :=
  LowerPosition u X ∧ UpperPosition u X

theorem lower_iff (a : ℝ) : LowerTight u A X a ↔
    LowerPosition u (fun i => (history (A i)).U 0 a (X i)) := by
  simp only [LowerTight,LowerPosition,below,slice_apply]

theorem upper_iff (a : ℝ) : UpperTight u A X a ↔
    UpperPosition u (fun i => (history (A i)).U 0 a (X i)) := by
  simp only [UpperTight,UpperPosition,slice_apply]

theorem localized_iff (a : ℝ) : Localized u A X a ↔
    TightPosition u (fun i => (history (A i)).U 0 a (X i)) :=
  and_congr (lower_iff a) (upper_iff a)

theorem lower_zero (A : ∀ i, Model (E i)) : LowerTight u A X 0 ↔ LowerPosition u X := by
  simp only [LowerTight,LowerPosition,below,slice_zero]

theorem upper_zero (A : ∀ i, Model (E i)) : UpperTight u A X 0 ↔ UpperPosition u X := by
  simp only [UpperTight,UpperPosition,slice_zero]

theorem localized_zero (A : ∀ i, Model (E i)) : Localized u A X 0 ↔ TightPosition u X :=
  and_congr (lower_zero A) (upper_zero A)

#print axioms LowerPosition
#print axioms UpperPosition
#print axioms TightPosition
#print axioms lower_iff
#print axioms upper_iff
#print axioms localized_iff
#print axioms lower_zero
#print axioms upper_zero
#print axioms localized_zero

end ADM.Gowdy.VolumeTight
