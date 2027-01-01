import SliceFluxDeformSeries

/-! # Strong first variation of every rapidly decreasing tensor solution -/
noncomputable section
namespace ADM.Slice.GraphFlux
open Filter Set TorusSpace
open scoped Topology ContDiff Real
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 1200000
open Quantum
open Quantum.LatticeTT (Lattice freq)
set_option synthInstance.maxSize 3600
set_option maxRecDepth 3900

variable {T : R}


variable {a : Index → ℝ}

private theorem mode_variation (T N : R) (ha : Rapid a) (b : Index → ℝ)
    (hb : ∀ i, |b i| ≤ 2) (he : ∀ i, b (flipIndex i) = b i) :
    Variation (fun s : ℝ => series (T+s • N) (ha.bound hb))
      (N * series T (ha.forward.bound hb)) := by
  have ht : series T (ha.bound hb).forward = series T (ha.forward.bound hb) := by
    apply eval_ext
    intro x
    apply (series_at T (ha.bound hb).forward x).unique
    refine (series_at T (ha.forward.bound hb) x).congr_fun fun i => ?_
    simp only [forward,he,mul_assoc]
  rw [← ht]
  exact series_variation T N (ha.bound hb)

theorem build_velocity (h : Spacelike T) (N : R) (ha : Rapid a) :
    Velocity (fun s : ℝ => build (T+s • N) ha) (rate T N (build T ha)) := by
  rw [rate_eq h,evolve_build h,velocity_iff]
  intro i
  cases i with
  | E j k =>
    exact mode_variation T N ha (fun i => (mode i).1 j k) (fun i => (mode_bound i j k).1) (fun _ => rfl)
  | B j k =>
    exact mode_variation T N ha (fun i => (mode i).2 j k) (fun i => (mode_bound i j k).2) (fun _ => rfl)

variable {U : R}

theorem move_velocity (k : Spacelike U) (h : Spacelike T) (N : R) (F : Data) :
    Velocity (fun s : ℝ => move k (T+s • N) F) (rate T N (move k T F)) :=
  build_velocity h N (extracted k F)

theorem response_velocity (k : Spacelike U) (h : Spacelike T) (N : R) (F : Data) :
    Velocity (fun s : ℝ => response k (T+s • N) F) (rate T N (response k T F)) :=
  build_velocity h N (extracted k F).twist_rapid

#print axioms build_velocity
#print axioms move_velocity
#print axioms response_velocity
end ADM.Slice.GraphFlux
