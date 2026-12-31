import SliceFiberBase

/-! # Spatial normalization and actual readings of a homogeneous family -/
noncomputable section
namespace ADM.Slice.Fiber

open Pair Shift Set MeasureTheory
open scoped Real BoundedContinuousFunction
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3300
set_option maxHeartbeats 1200000

theorem cell_mass : cell.real univ = (2 * π)^3 := by
  rw [measureReal_def, cell, Measure.restrict_apply_univ, slopeBox, Real.volume_Icc_pi_toReal]
  · simp [Finset.prod_const]
  · intro i
    change 0 ≤ 2*π
    positivity

theorem cell_mass_pos : 0 < cell.real univ := by rw [cell_mass]; positivity

/-- Any spatially constant local operator is itself an admissible mean.
The normalization includes the full volume of the marked cell. -/
theorem realized_constant {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {G : Pair.Field E} {g : ℝ → X → Block E} {t : ℝ} {Y : Op E}
    (h : LocalRead (jointReads G g) t (fun _ => Y)) : Realized G g t Y := by
  letI : IsFiniteMeasure cell := cell_finite
  have he := Realized.mean (h.smul (fun _ => (cell.real univ)⁻¹))
    (integrable_const ((cell.real univ)⁻¹ • Y))
  rwa [integral_const, smul_inv_smul₀ cell_mass_pos.ne'] at he

variable {G g : Coeff} {f : Frame} {t : ℝ}

theorem local_inverse (hG : Bounds G) (hg : Bounds g) (t : ℝ) (i j : TiltIndex) :
    LocalRead (jointReads (inverse G hG) (metric g hg)) t (fun _ => entry G hG t i j) := by
  intro x _ B h
  have he := h (.inl (i,j))
  change Commute (tiltMatrix (inverse G hG t x) i j) B at he
  rwa [inverse_entry] at he

theorem local_metric (hG : Bounds G) (hg : Bounds g) (t : ℝ) (i j : TiltIndex) :
    LocalRead (jointReads (inverse G hG) (metric g hg)) t (fun _ => entry g hg t i j) :=
  fun _ _ _ h => h (.inr (i,j))

theorem fits_constant (hG : Bounds G) (hg : Bounds g) (hD : DualAt G g t)
    (ht : ∀ z ∈ slopeBox, jet (fun w : X => (t,w)) z ∈ f.dom)
    {Y : Op H} (h : LocalRead (jointReads (inverse G hG) (metric g hg)) t (fun _ => Y)) :
    Fits (inverse G hG) (metric g hg) t Y :=
  ⟨onBox hG hg hD, ⟨f, graphLaw hG ht⟩, realized_constant h⟩

theorem fits_metric (hG : Bounds G) (hg : Bounds g) (hD : DualAt G g t)
    (ht : ∀ z ∈ slopeBox, jet (fun w : X => (t,w)) z ∈ f.dom) (i j : TiltIndex) :
    Fits (inverse G hG) (metric g hg) t (entry g hg t i j) :=
  fits_constant hG hg hD ht (local_metric hG hg t i j)

theorem fits_inverse (hG : Bounds G) (hg : Bounds g) (hD : DualAt G g t)
    (ht : ∀ z ∈ slopeBox, jet (fun w : X => (t,w)) z ∈ f.dom) (i j : TiltIndex) :
    Fits (inverse G hG) (metric g hg) t (entry G hG t i j) :=
  fits_constant hG hg hD ht (local_inverse hG hg t i j)

theorem fits_sum {ι : Type*} (hG : Bounds G) (hg : Bounds g) (hD : DualAt G g t)
    (ht : ∀ z ∈ slopeBox, jet (fun w : X => (t,w)) z ∈ f.dom)
    (S : Finset ι) (a : ι → ℝ) (Y : ι → Op H)
    (hY : ∀ i ∈ S, LocalRead (jointReads (inverse G hG) (metric g hg)) t (fun _ => Y i)) :
    Fits (inverse G hG) (metric g hg) t (∑ i ∈ S, a i • Y i) :=
  fits_constant hG hg hD ht (fun x hx B h =>
    Commute.sum_left S _ B (fun i hi => (hY i hi x hx B h).smul_left (a i)))

#print axioms cell_mass
#print axioms realized_constant
#print axioms fits_metric
#print axioms fits_inverse
#print axioms fits_sum

end ADM.Slice.Fiber
