import SliceFiberFrame
import SliceEinstein

/-! # A fixed spatial point of a moving atlas segment as an operator family -/
noncomputable section
namespace ADM.Slice.Fiber

open Pair Shift Set
open Einstein (ambient segmentFrame segment_jet)
open Quantum.TorusAtlas (Atlas Gauge)
open Quantum.Motion.Moving (Segment)
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 3800
set_option maxHeartbeats 1400000

variable {s c a T ε t : ℝ} {u : Atlas s c} {γ : ℝ → Quantum.TorusAtlas.State}

/-- Constant continuation past the two observation endpoints. -/
def clipped (T r : ℝ) : ℝ := max (-T) (min T r)

theorem clipped_continuous (T : ℝ) : Continuous (clipped T) :=
  continuous_const.max (continuous_const.min continuous_id)

theorem clipped_mem (hT : 0 ≤ T) (r : ℝ) : clipped T r ∈ Icc (-T) T :=
  ⟨le_max_left _ _, max_le (neg_le_self hT) (min_le_left _ _)⟩

theorem clipped_eq (ht : |t| ≤ T) : clipped T t = t := by
  rw [clipped, min_eq_right (abs_le.mp ht).2, max_eq_right (abs_le.mp ht).1]

def path (T : ℝ) (x : X) (t η : ℝ) : V := (clipped T (η+t), x)

theorem segment_path (b : Gauge u) (q : Segment u a T ε γ) (x : X) :
    CoveredPath (segmentFrame b q) (path T x) where
  cont t := ((clipped_continuous T).comp (continuous_id.add continuous_const)).prodMk
    continuous_const
  compact t := by
    refine ⟨Icc (-T) T ×ˢ {x}, isCompact_Icc.prod isCompact_singleton, ?_,
      fun η => ⟨clipped_mem q.time (η+t), mem_singleton x⟩⟩
    rintro ⟨r,y⟩ ⟨hr,_⟩
    exact Dual.covered_of_jet (segment_jet b q (abs_le.mpr hr) y)

def segment_field (b : Gauge u) (q : Segment u a T ε γ) (x : X) : Pair.Field H :=
  (segment_path b q x).field

def segment_block (b : Gauge u) (q : Segment u a T ε γ) (x : X) : ℝ → X → Block H :=
  (segment_path b q x).block

/-- The real covariant reading has no dependence on a proof of regularity. -/
def covSignal (b : Gauge u) (γ : ℝ → Quantum.TorusAtlas.State) (T : ℝ) (x : X) (i j : TiltIndex) (r : ℝ) : ℝ :=
  ambient b γ (clipped T r, x) (tiltAxis i) (tiltAxis j)

def invSignal (b : Gauge u) (q : Segment u a T ε γ) (x : X) (i j : TiltIndex) (r : ℝ) : ℝ :=
  Dual.scalar (segmentFrame b q) (clipped T r,x) (tiltAxis i) (tiltAxis j)

theorem covSignal_eq (b : Gauge u) (γ : ℝ → Quantum.TorusAtlas.State) (x : X) (i j : TiltIndex) (ht : |t| ≤ T) :
    covSignal b γ T x i j t =
      Quantum.TorusAtlas.Homogeneous.line b (γ t) x (tiltAxis i) (tiltAxis j) := by
  rw [covSignal, clipped_eq ht, Einstein.ambient_apply]

theorem invSignal_eq (b : Gauge u) (q : Segment u a T ε γ) (x : X) (i j : TiltIndex)
    (ht : |t| ≤ T) :
    invSignal b q x i j t = Dual.scalar (segmentFrame b q) (t,x) (tiltAxis i) (tiltAxis j) := by
  rw [invSignal, clipped_eq ht]

theorem cov_cont (b : Gauge u) (q : Segment u a T ε γ) (x : X) (i j : TiltIndex) :
    Continuous (covSignal b γ T x i j) := by
  have he : (fun η => lower (segmentFrame b q) (path T x) 0 η i j) =
      covSignal b γ T x i j := by funext η; simp only [lower, path, add_zero]; rfl
  rw [← he]
  exact (segment_path b q x).lower_bounds.cont 0 i j

theorem cov_bound (b : Gauge u) (q : Segment u a T ε γ) (x : X) (i j : TiltIndex) :
    ∃ C : ℝ, ∀ η, |covSignal b γ T x i j η| ≤ C := by
  obtain ⟨C,h⟩ := (segment_path b q x).lower_bounds.bound 0 i j
  refine ⟨C, fun η => ?_⟩
  have hη := h η
  simp only [lower, path, add_zero] at hη
  exact hη

theorem inv_cont (b : Gauge u) (q : Segment u a T ε γ) (x : X) (i j : TiltIndex) :
    Continuous (invSignal b q x i j) := by
  have h := (segment_path b q x).upper_bounds.cont 0 i j
  simpa only [upper, path, add_zero] using h

theorem inv_bound (b : Gauge u) (q : Segment u a T ε γ) (x : X) (i j : TiltIndex) :
    ∃ C : ℝ, ∀ η, |invSignal b q x i j η| ≤ C := by
  have h := (segment_path b q x).upper_bounds.bound 0 i j
  simpa only [upper, path, add_zero] using h

theorem segment_onBox (b : Gauge u) (q : Segment u a T ε γ) (x : X) (t : ℝ) :
    OnBox (segment_field b q x) (segment_block b q x) t :=
  (segment_path b q x).onBox t

theorem segment_graphLaw (b : Gauge u) (q : Segment u a T ε γ) (x : X) (ht : |t| ≤ T) :
    GraphLaw (segmentFrame b q) t (segment_field b q x) :=
  graphLaw (segment_path b q x).upper_bounds (fun z _ => segment_jet b q ht z)

theorem segment_metric_entry (b : Gauge u) (q : Segment u a T ε γ) (x : X) (t : ℝ) (y : X)
    (i j : TiltIndex) :
    segment_block b q x t y i j =
      view t (covSignal b γ T x i j) (cov_cont b q x i j) (cov_bound b q x i j) :=
  (entry_view_iff (segment_path b q x).lower_bounds t i j _ _ _).mpr (fun _ => rfl)

theorem segment_inverse_entry (b : Gauge u) (q : Segment u a T ε γ) (x : X) (t : ℝ) (y : X)
    (i j : TiltIndex) :
    tiltMatrix (segment_field b q x t y) i j =
      view t (invSignal b q x i j) (inv_cont b q x i j) (inv_bound b q x i j) := by
  rw [segment_field, CoveredPath.field, inverse_entry]
  exact (entry_view_iff (segment_path b q x).upper_bounds t i j _ _ _).mpr (fun _ => rfl)

/-- The Ricci tensor is differentiated on the original spacetime, then evaluated
at the sampled event. No differentiability of the endpoint clipping is used. -/
theorem segment_ricci (b : Gauge u) (q : Segment u a T ε γ) (x : X)
    (hv : u.charge (γ 0) = 0) (i j : TiltIndex) (r : ℝ) :
    Quantum.TorusAtlas.Spacetime.Geometry.ricci b γ (clipped T r) x (tiltAxis i) (tiltAxis j) =
      (3*c^2/16) * covSignal b γ T x i j r :=
  Einstein.segment_einstein b q hv (q.in_time (abs_le.mpr (clipped_mem q.time r))) x _ _

theorem segment_fits_metric (b : Gauge u) (q : Segment u a T ε γ) (x : X)
    (i j : TiltIndex) (ht : |t| ≤ T) :
    Fits (segment_field b q x) (segment_block b q x) t
      (view t (covSignal b γ T x i j) (cov_cont b q x i j) (cov_bound b q x i j)) := by
  have hp := segment_path b q x
  exact fits_view_metric (frame := segmentFrame b q) hp.upper_bounds hp.lower_bounds
    (hp.dual t) (fun z _ => segment_jet b q ht z) i j _ _ _ (fun _ => rfl)

theorem segment_fits_inverse (b : Gauge u) (q : Segment u a T ε γ) (x : X)
    (i j : TiltIndex) (ht : |t| ≤ T) :
    Fits (segment_field b q x) (segment_block b q x) t
      (view t (invSignal b q x i j) (inv_cont b q x i j) (inv_bound b q x i j)) := by
  have hp := segment_path b q x
  exact fits_view_inverse (frame := segmentFrame b q) hp.upper_bounds hp.lower_bounds
    (hp.dual t) (fun z _ => segment_jet b q ht z) i j _ _ _ (fun _ => rfl)

#print axioms covSignal_eq
#print axioms segment_graphLaw
#print axioms segment_metric_entry
#print axioms segment_inverse_entry
#print axioms segment_ricci
#print axioms segment_fits_metric
#print axioms segment_fits_inverse

end ADM.Slice.Fiber
