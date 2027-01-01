import GowdyVolumeUVFieldDecision
import GowdySingleSelection

/-! # Finite field decisions converge strongly to sharp clock projections -/
noncomputable section
namespace ADM.Gowdy.VolumeUV.Field
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Product (Op Vacuum Space cutoff)
open VolumeUVProduct (Admissible implement implement_tendsto)
open Weyl (phase phase_add phase_norm phase_zero phase_cont)
open scoped InnerProductSpace ComplexConjugate
open History (Kin Dynamics)
open MeasureTheory VolumeUVDirect
open VolumeUVCdf (cdf)
open ArealFourier (fourier tensor tensor_norm tensor_ae)

open Set
variable {k a A s : ℝ} {r : ℝ → ℝ}
variable {b L U : ℝ}


open VolumeUVDirect (constLift constLift_ae constLift_mean)
variable {x y : State} {N n : ℕ}

open Coherence (scalarTest Test)
variable {X Y : Book}


open ArealWindow (event event_ae event_idem)
variable {S : Set ℝ}

def decision (S : Set ℝ) (N : ℕ) : Book →L[ℂ] Book :=
  (Binary.joint meter N).selection (accept S N)

theorem decision_inner (S : Set ℝ) (N : ℕ) (X : Book) :
    ⟪X,decision S N X⟫_ℂ = ((Binary.joint meter N).mass X (accept S N):ℂ) :=
  Single.Instrument.selection_mass _ _ _

private theorem by_square {f : ℕ → Book} {g : ℕ → ℝ} {X : Book}
    (hl : ∀ n, ‖f n - X‖^2 ≤ g n) (ht : Tendsto g atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 X) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have h := (squeeze_zero (fun n => sq_nonneg _) hl ht).sqrt
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using h

theorem decision_in (hS : MeasurableSet S) (hs : volume (frontier S) = 0)
    (hX : event hS X = X) :
    Tendsto (fun N => decision S N X) atTop (𝓝 X) := by
  refine by_square (fun N => (Binary.joint meter N).selection_sub_sq_le (accept S N) X) ?_
  have ht := mass_limit hS hs X
  rw [hX] at ht
  have hf := ht.const_sub (‖X‖^2)
  rw [sub_self] at hf
  exact hf

theorem decision_out (hS : MeasurableSet S) (hs : volume (frontier S) = 0)
    (hX : event hS X = 0) :
    Tendsto (fun N => decision S N X) atTop (𝓝 0) := by
  refine by_square (g := fun N => (Binary.joint meter N).mass X (accept S N)) ?_ ?_
  · intro n
    rw [sub_zero]
    exact (Binary.joint meter n).selection_sq_le (accept S n) X
  · simpa [hX] using mass_limit hS hs X

/-- The effects of finite decisions approach the spectral projection strongly.
This does not prescribe any post-measurement update. -/
theorem decision_strong (hS : MeasurableSet S) (hs : volume (frontier S) = 0) (X : Book) :
    Tendsto (fun N => decision S N X) atTop (𝓝 (event hS X)) := by
  have hi := decision_in hS hs (event_idem hS X)
  have ho := decision_out (X := X - event hS X) hS hs (by rw [map_sub,event_idem,sub_self])
  simpa only [map_sub,sub_add_cancel,zero_add] using ho.add hi

theorem half_line (c : ℝ) (X : Book) :
    Tendsto (fun N => decision (Iic c) N X) atTop
      (𝓝 (event (measurableSet_Iic (a := c)) X)) :=
  decision_strong measurableSet_Iic (by rw [frontier_Iic,measure_singleton]) X

#print axioms decision_inner
#print axioms decision_in
#print axioms decision_out
#print axioms decision_strong
#print axioms half_line

end ADM.Gowdy.VolumeUV.Field
