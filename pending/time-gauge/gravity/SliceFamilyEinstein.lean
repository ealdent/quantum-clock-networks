import SliceFamilyCut

/-! # One common open jet domain for translated Einstein coefficients -/
noncomputable section
namespace ADM.Slice.Family
open Filter Set
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3300
set_option maxHeartbeats 1300000
open Quantum.TorusAtlas (Atlas Gauge)
open Quantum.Motion.Moving (Segment)
open Einstein (segmentFrame segment_jet)

variable {s c a T ε t r : ℝ} {u : Atlas s c} {γ : ℝ → Quantum.TorusAtlas.State}
variable (b : Gauge u) (q : Segment u a T ε γ) (hT : 0 < T)

def frames (b : Gauge u) (q : Segment u a T ε γ) (hT : 0 < T) : ℝ → Frame := retime (segmentFrame b q) (cut_smooth hT)

theorem frames_open : IsOpen (joint (frames b q hT)) :=
  joint_open _ _

theorem patch_open : IsOpen (common (frames b q hT) (band T)) :=
  common_open (frames_open b q hT) (band_compact T)

theorem atJet_horizontal (φ : ℝ → ℝ) (d t : ℝ) (x : X) :
    atJet φ d (jet (horizontal t) x) = jet (horizontal (φ (t+d))) x := by
  refine Prod.ext rfl (ContinuousLinearMap.ext fun v => ?_)
  exact (horizontal_space t x v).trans (horizontal_space (φ (t+d)) x v).symm

theorem horizontal_frame (d t : ℝ) (x : X) :
    jet (horizontal t) x ∈ (frames b q hT d).dom := by
  change atJet (cut T) d (jet (horizontal t) x) ∈ (segmentFrame b q).dom
  rw [atJet_horizontal]
  exact segment_jet b q (cut_bound hT _) x

theorem horizontal_mem (t : ℝ) (x : X) :
    jet (horizontal t) x ∈ common (frames b q hT) (band T) :=
  fun d _ => horizontal_frame b q hT d t x

def commonFrame (d : ↥(band T)) : Frame :=
  restrictFrame (frames b q hT) (frames_open b q hT) (band_compact T) d.property

theorem common_good (d : ↥(band T)) (S : Finset X) (t : ℝ) :
    Good (commonFrame b q hT d) S (horizontal t) :=
  fun _ _ => Eventually.of_forall fun y =>
    ⟨(horizontal_smooth t).contDiffAt, horizontal_mem b q hT t y⟩

theorem common_covered (d : ↥(band T)) (p : V) : Dual.Covered (commonFrame b q hT d) p :=
  ⟨_,horizontal_mem b q hT p.1 p.2⟩

theorem common_g (d : ↥(band T)) (p : V) :
    (commonFrame b q hT d).g p = (segmentFrame b q).g (atEvent (cut T) d.val p) := rfl

theorem common_scalar (d : ↥(band T)) (p : V) :
    Dual.scalar (commonFrame b q hT d) p =
      Dual.scalar (segmentFrame b q) (atEvent (cut T) d.val p) :=
  (restrict_scalar (frames_open b q hT) (band_compact T) d.property
    (common_covered b q hT d p)).trans (retime_scalar _ _ _ _)

theorem common_normal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (d : ↥(band T)) (S : Finset X) (t : ℝ) (x : X) (i : TiltIndex) :
    Dual.normal (commonFrame b q hT d) E S (horizontal t) x i =
      Pair.component i ((segmentFrame b q).n
        (jet (horizontal (cut T (t+d.val))) x)) • (1 : Pair.Op E) := by
  rw [Dual.normal_eq E (common_good b q hT d S t),← atJet_horizontal]
  rfl

/-- On the central spacetime region, sampling at the fixed parameter agrees
on a whole neighborhood with literal translation of the original metric. -/
theorem common_g_germ (d : ↥(band T)) {p : V} (hp : |p.1+d.val| < T/2) :
    (commonFrame b q hT d).g =ᶠ[𝓝 p]
      fun z => (segmentFrame b q).g (z.1+d.val, z.2) := by
  have h : Continuous (fun z : V => |z.1 + d.val|) := (continuous_fst.add continuous_const).abs
  filter_upwards [h.continuousAt.eventually (gt_mem_nhds hp)] with z hz
  rw [common_g, atEvent, cut_eq hT (le_of_lt hz)]

theorem common_ricci (hv : u.charge (γ 0) = 0) (d : ↥(band T)) (p : V) (v w : V) :
    Quantum.TorusAtlas.Spacetime.Geometry.ricci b γ (cut T (p.1+d.val)) p.2 v w =
      (3*c^2/16) * (commonFrame b q hT d).g p v w :=
  Einstein.segment_einstein b q hv (q.in_time (cut_bound hT _)) _ _ _

#print axioms frames
#print axioms patch_open
#print axioms horizontal_mem
#print axioms common_good
#print axioms common_scalar
#print axioms common_normal
#print axioms common_g_germ
#print axioms common_ricci

end ADM.Slice.Family
