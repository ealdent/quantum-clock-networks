import GowdyVolumePackBase
import GowdyVolumeTightBase

/-! # A single position law for all unit carriers

A carrier translation multiplies the Fourier image by a scalar phase.
The constant Hilbert vector contributes only its norm, so the same
scalar reference gives both tails even when the fibre space varies. -/

noncomputable section
namespace ADM.Gowdy.VolumePack
open Filter History MeasureTheory Set VolumeFlow VolumeProp VolumeTrace
open ArealFourier (fourier tensor)
open ArealWindow (event law)
open scoped Topology InnerProductSpace ENNReal
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1100000
set_option maxRecDepth 3200

open ArealWindow (event_norm_sq law_apply)
open VolumeTight (TightPosition)

def reference : Kin ℂ := X (1:ℂ) 0

section Packet

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {s t l r : ℝ} {v : E} {x : Kin E}
variable [CompleteSpace E]

theorem fourier_ae (v : E) (s : ℝ) :
    ∀ᵐ q : ℝ, fourier (X v s) q =
      Weyl.phase (-s*q) • (fourier reference q • v) := by
  rw [X_shift,X_tensor,← show reference = X (1:ℂ) 0 from rfl]
  filter_upwards [ArealFourier.fourier_shift_ae s (tensor reference v),
    ArealFourier.tensor_ae (Weyl.fourier reference) v] with q hq hv
  rw [hq,ArealFourier.fourier_tensor,hv,ArealFourier.fourier_scalar]

theorem event_formula {S : Set ℝ} (hS : MeasurableSet S) (v : E) (s : ℝ) :
    ‖event hS (fourier (X v s))‖^2 =
      ‖event hS (fourier reference)‖^2 * ‖v‖^2 := by
  rw [event_norm_sq,event_norm_sq,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards [(fourier_ae v s).filter_mono ae_restrict_le] with q hq
  rw [hq,norm_smul,Weyl.phase_norm,one_mul,norm_smul,mul_pow]

theorem position_law (hv : ‖v‖ = 1) (s : ℝ) :
    law (fourier (X v s)) = law (fourier reference) := by
  ext S hS
  rw [law_apply hS,law_apply hS,event_formula,hv,one_pow,mul_one]

theorem left_eq (hv : ‖v‖ = 1) (s l : ℝ) :
    ‖left l (fourier (X v s))‖^2 = ‖left l (fourier reference)‖^2 := by
  rw [left,left,event_formula,hv,one_pow,mul_one]

theorem right_eq (hv : ‖v‖ = 1) (s r : ℝ) :
    ‖right r (fourier (X v s))‖^2 = ‖right r (fourier reference)‖^2 := by
  rw [right,right,event_formula,hv,one_pow,mul_one]

end Packet

theorem tight {ι : Type*} {E : ι → Type} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℂ (E i)] [∀ i, CompleteSpace (E i)] {u : Filter ι}
    (v : ∀ i, E i) (s : ι → ℝ) (hv : ∀ᶠ i in u, ‖v i‖ = 1) :
    TightPosition u (fun i => X (v i) (s i)) := by
  constructor
  · intro ε hε
    obtain ⟨t,ht⟩ := (((left_tail 0 (fourier reference)).pow 2).eventually_lt_const
      (show (0:ℝ)^2 < ε by simpa using hε)).exists
    refine ⟨0-3/4*t,?_⟩
    filter_upwards [hv] with i hi
    rw [left_eq hi]
    exact ht
  · intro ε hε
    obtain ⟨t,ht⟩ := (((right_tail 0 (fourier reference)).pow 2).eventually_lt_const
      (show (0:ℝ)^2 < ε by simpa using hε)).exists
    refine ⟨0+3/4*t,?_⟩
    filter_upwards [hv] with i hi
    rw [right_eq hi]
    exact ht

#print axioms reference
#print axioms fourier_ae
#print axioms event_formula
#print axioms position_law
#print axioms left_eq
#print axioms right_eq
#print axioms tight

end ADM.Gowdy.VolumePack
