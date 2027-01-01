import SliceFiberEinstein
import SliceShiftPacket
import SliceTravelMeter

/-! # A vacuum launch and its pointwise spatial metric -/
noncomputable section
namespace ADM.Slice.Signal
open Filter Set Pair
open scoped Topology InnerProductSpace
open Quantum.TorusAtlas (Atlas Gauge)
open Quantum.TorusAtlas.Homogeneous (reading signal scaleSquared scale_exact reading_exact
  initialSpeed line_eq spatial_eq)
open Quantum.Motion (Launch)
open Quantum.Motion.Readout (pointer speed speed_pos)
open Quantum.TorusModuli (basis matrix)
open TorusSpace (R eval avg avg_one)
open Fiber (clipped clipped_eq clipped_mem covSignal cov_cont cov_bound segment_field segment_block)
set_option synthInstance.maxHeartbeats 360000
set_option synthInstance.maxSize 3800
set_option maxHeartbeats 1600000

variable {s c a T ε p r t : ℝ} {u : Atlas s c} {j : Fin 5}
  {γ : ℝ → Quantum.TorusAtlas.State}

/-- A homogeneous Einstein launch gives all modes of the full atlas
equations, with a smooth trajectory on the open margin. -/
theorem segment (q : Launch u a j p T ε γ) : Quantum.Motion.Moving.Segment u a T ε γ where
  solution t ht := ⟨q.clock.inside t ht, _, q.clock.ode t ht, q.clock.rate ht⟩
  smooth t ht := q.clock.smooth.contDiffAt (isOpen_Ioo.mem_nhds ht)
  scale t ht := (q.segment.solution.time ht).trans (by rw [q.segment.start])
  time := q.segment.time
  interval := q.segment.interval
  margin := q.segment.margin
  small := q.segment.small

theorem radius_pos (q : Launch u a j p T ε γ) : 0 < a :=
  q.duration.trans_le q.segment.interval

theorem charge (q : Launch u a j p T ε γ) : u.charge (γ 0) = 0 :=
  (u.vacuum_iff (q.clock.inside _ q.clock.start)).mp (q.clock.vacuum q.clock.start)

/-- Curvature of the smooth vacuum spacetime evaluated at a clipped event. -/
theorem ricci (q : Launch u a j p T ε γ) (b : Gauge u) (x : X)
    (i k : TiltIndex) (r : ℝ) :
    Quantum.TorusAtlas.Spacetime.Geometry.ricci b γ (clipped T r) x (tiltAxis i) (tiltAxis k) =
      (3*c^2/16) * covSignal b γ T x i k r :=
  Fiber.segment_ricci b (segment q) x (charge q) i k r

/-- Clipping is applied to the sampling event only. Spatial entries do
not involve the chosen lapse or shift. -/
theorem spatial (b : Gauge u) (γ : ℝ → Quantum.TorusAtlas.State)
    (T : ℝ) (x : X) (i k : I) (r : ℝ) :
    covSignal b γ T x (some i) (some k) r =
      eval x (u.q (γ (clipped T r)) i k) := by
  rw [covSignal, Einstein.ambient_apply, line_eq, spatial_eq, spatial_eq, tiltAxis, tiltAxis]
  simp [Matrix.mulVec, dotProduct, Quantum.atPoint, Pi.single_apply, ite_mul, mul_ite]

/-- Fixed contraction of the nine spatial components at one point. -/
def mix (b : Gauge u) (γ : ℝ → Quantum.TorusAtlas.State)
    (T : ℝ) (x : X) (C : Tensor ℝ) (r : ℝ) : ℝ :=
  ∑ i, ∑ k, C i k * covSignal b γ T x (some i) (some k) r

theorem mix_smul (b : Gauge u) (γ : ℝ → Quantum.TorusAtlas.State)
    (T : ℝ) (x : X) (C : Tensor ℝ) (z r : ℝ) :
    mix b γ T x (z • C) r = z * mix b γ T x C r := by
  simp only [mix,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]

theorem mix_add (b : Gauge u) (γ : ℝ → Quantum.TorusAtlas.State)
    (T : ℝ) (x : X) (C D : Tensor ℝ) (r : ℝ) :
    mix b γ T x (C+D) r = mix b γ T x C r + mix b γ T x D r := by
  simp only [mix,Pi.add_apply,add_mul,Finset.sum_add_distrib]

/-- A spatially constant probe reads exactly the integrated contraction.
Here the spatial average is normalized to give one on the unit function. -/
theorem mix_avg (q : Launch u a j p T ε γ) (b : Gauge u) (x : X)
    {C : Tensor ℝ} {B : Tensor R} (hB : ∀ i k, B i k = C i k • (1:R)) (r : ℝ) :
    mix b γ T x C r = avg (pair B (u.q (γ (clipped T r)))) := by
  have ht := q.inside (abs_le.mpr (clipped_mem q.segment.time r))
  have hc := Quantum.LatticeChart.constant_entry (fun v =>
    ((q.clock.pure _ ht).metric_shift (q.clock.inside _ ht) v).symm)
  simp only [mix,spatial,pair,map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  rw [hB i k, hc i k, smul_mul_assoc, one_mul, map_smul, map_smul, map_smul,
    map_one, avg_one, smul_eq_mul, smul_eq_mul]

#print axioms segment
#print axioms charge
#print axioms ricci
#print axioms spatial
#print axioms mix_avg

end ADM.Slice.Signal
