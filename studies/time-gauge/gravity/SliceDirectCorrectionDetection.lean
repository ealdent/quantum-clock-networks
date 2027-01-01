import SliceDirectCorrectionReading
import SliceInterferenceCorrection

/-! # Preserving the bracket prevents coherent recombination -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Direct
open MeasureTheory Pair Shift
open Quantum.TorusAtlas (Atlas Gauge)
open Quantum.Motion.Moving (Segment)
open Quantum.Motion (Launch)
open Signal (segment)
open scoped BoundedContinuousFunction Classical

variable {s c a T ε r t h p : ℝ} {u : Atlas s c} {j : Fin 5}
  {γ : ℝ → Quantum.TorusAtlas.State} {S : Finset X} {ψ : H}

open Family
variable {b : Gauge u} {q : Segment u a T ε γ} {hT : 0 < T}
  {x : X} {F : X → ℝ} {A : Surface → Op H} {B : Symbol.Channel → Surface → Op H}


open Interference
variable {q : Launch u a j p T ε γ} {d : ℝ} {ξ : H}

def Selected (A : Surface → Op H) (B : Symbol.Channel → Surface → Op H)
    (t : ℝ) (D : Op H) := D = A (horizontal t) ∨ ∃ k, D = B k (horizontal t)

theorem Correction.selected {D : Op H}
    (hc : Correction (atlasBundle b (segment q) q.duration) h A B)
    (hh : h ≠ 0) (ht : |t| ≤ T/2) (hD : Selected A B t D) :
    Commute D (shear q t) := by
  rcases hD with rfl | ⟨k,rfl⟩
  · exact (hc.shear_read hh ht).1
  · exact (hc.shear_read hh ht).2 k

theorem Correction.blind {D : Op H}
    (hc : Correction (atlasBundle b (segment q) q.duration) h A B)
    (hh : h ≠ 0) (hd : 0 < d) (hT : d/2+d ≤ T/8)
    (hξ : Supported (Icc 0 (d/2)) ξ) (hD : Selected A B 0 D) :
    ⟪state d ξ 1,D (state d ξ 1)⟫_ℂ = ⟪state d ξ (-1),D (state d ξ (-1))⟫_ℂ :=
  shear_equal q hd hT hξ (hc.selected hh (by rw [abs_zero]; linarith [q.duration]) hD)

theorem Correction.excludes_fuse
    (hc : Correction (atlasBundle b (segment q) q.duration) h A B)
    (hh : h ≠ 0) (hd : 0 < d) (hT : d/2+d ≤ T/8) : ¬ Selected A B 0 (fuse d) := by
  intro hf
  have he := hc.selected (q := q) hh (by rw [abs_zero]; linarith [q.duration]) hf
  obtain ⟨hp,hle⟩ := fuse_cost q hd hT
  rw [he.eq,sub_self,norm_zero] at hle
  exact hp.not_ge hle

theorem Correction.select {D M : Op H}
    (hc : Correction (atlasBundle b (segment q) q.duration) h A B)
    (hh : h ≠ 0) (ht : |t| ≤ T/2) (hD : Selected A B t D)
    (hm : Protocol (shear q) r t M) :
    Protocol (shear q) r t (D * M) :=
  hm.select (hc.selected hh ht hD)

#print axioms Correction.selected
#print axioms Correction.blind
#print axioms Correction.excludes_fuse
#print axioms Correction.select

end Direct

end ADM.Slice
