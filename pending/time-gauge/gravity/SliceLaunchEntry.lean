import SliceLaunchSpot
import SliceLaunchGapAll

/-! # A finite list of actual vacuum launches and a common interval -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Ensemble
open Pair Sample Multi
open Sample.Binary (coord site ratio cross response)
open LaunchJensen (average reciprocal)
variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {F : ι → Frame} {i₀ : ι} {P : ι → Op E} {r : ι → ℝ}
  {h m : ℝ} {z : Jet} {k : Fin 3} {l : V →L[ℝ] ℝ}
open Quantum
open Quantum.TorusAtlas (Atlas Gauge)
open Quantum.Motion (Launch)
open Quantum.TorusAtlas.Clip (Window)
variable {s c a t : ℝ} {u : Atlas s c}

structure Entry (u : Atlas s c) (a : ℝ) where
  j : Fin 5
  p : ℝ
  T : ℝ
  ε : ℝ
  γ : ℝ → TorusAtlas.State
  q : Launch u a j p T ε γ

variable (q : ι → Entry u a) (b : Gauge u)

def frames (i : ι) : Frame := Einstein.segmentFrame b (Signal.segment (q i).q)
def rates (i : ι) : ℝ := LaunchRate.rate s c (q i).p

theorem duration (i₀ : ι) : ∃ D : ℝ, 0 < D ∧ ∀ i, D ≤ (q i).T := by
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ (fun i => (q i).T)
    ⟨i₀,Finset.mem_univ _⟩
  exact ⟨(q i).T,(q i).q.duration,fun j => hi j (Finset.mem_univ _)⟩

omit [Fintype ι] in
theorem horizontal_mem (ht : ∀ i, |t| ≤ (q i).T) (x : X) :
    jet (horizontal t) x ∈ common (frames q b) :=
  fun i => Einstein.segment_jet b (Signal.segment (q i).q) (ht i) x

theorem good_zero (i₀ : ι) :
    Good (chart (frames q b) i₀) site (horizontal 0) :=
  fun _ _ => Eventually.of_forall fun x =>
    ⟨(horizontal_smooth 0).contDiffAt,horizontal_mem q b
      (fun i => by rw [abs_zero]; exact (q i).q.duration.le) x⟩

omit [Fintype ι] in
theorem rates_pos (i : ι) : 0 < rates q i := LaunchRate.rate_pos s u.branch _
#print axioms duration
#print axioms horizontal_mem
#print axioms good_zero
#print axioms rates_pos

end Ensemble

end ADM.Slice
