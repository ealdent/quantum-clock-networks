import ExpandingMoving

/-! # Clock variations on actual Einstein configurations -/
noncomputable section
namespace ADM.Quantum.Response
open TorusSpace Wheeler HJ Retarded
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1100000

open Filter
open HalfFock.Oscillator.Profile (Positive)
open scoped Topology
namespace Moving

def line (z : Q) (v : Fields J) (t : ℝ) : Q := region.move z v t

theorem start (z : Q) (v : Fields J) : line z v 0 = z := Region.start _ _ _

theorem root_volume (z : Q) : Two.root (g z).v = sigma z := by
  apply eval_ext
  intro x
  rw [Two.root_at (g_positive z),sigma,read_halfDensity]

theorem move_volume (z : Q) (v : Fields J) :
    Variation (fun t => (g (line z v t)).v) (region.velocity z metric.v v) := by
  simp only [line,←read_v]
  exact (region.jet z metric.v v).base

theorem spatial_clock (X : Vec R) (z : Q) :
    Variation (fun t => sigma (line z ((tangent X).X z) t)) (HalfFock.transport X (sigma z)) := by
  let v := (tangent X).X z
  have h := move_volume z v
  have e : region.velocity z metric.v v = Half.rate 1 X (g (line z v 0)).v := by
    rw [start,Half.rate,one_smul]
    exact ShapeTime.move_v z X
  rw [e] at h
  have b := ShapeTime.root_rate X 1 h (g_positive _)
  simp only [root_volume,start] at b
  exact b

theorem normal_clock (c : ℝ) (N : R) (z : Q) :
    Variation (fun t => sigma (line z (ShapeTime.drift c N z) t))
      (rateH c • (N * sigma z)) := by
  let v := ShapeTime.drift c N z
  have h := move_volume z v
  have e : 2 * Two.root (g (line z v 0)).v * (rateH c • (N*sigma z)) =
      region.velocity z metric.v v := by
    rw [start,root_volume,show v = _ from ShapeTime.drift_eq c N z,
      ShapeTime.scale_v,← sigma_sq,rateH]
    apply eval_ext
    intro x
    simp only [map_mul,map_smul,smul_eq_mul,map_ofNat,map_pow]
    ring
  have a := ShapeTime.root_variation h (g_positive _) e
  simp only [root_volume] at a
  exact a

/-- The geometric input required at one configuration. -/
structure Reference (c : ℝ) (U : Q → R) (z : Q) : Prop where
  positive : Positive (U z)
  frozen : ∀ N : R, Variation (fun t => U (line z (ShapeTime.drift c N z) t)) 0
  spatial : ∀ X : Vec R, Variation (fun t => U (line z ((tangent X).X z) t))
    (HalfFock.transport X (U z))

theorem intrinsic (c : ℝ) {z : Q} (h : ShapeTime.Regular z) :
    Reference c ShapeTime.reference z :=
  ⟨ShapeTime.reference_pos h,ShapeTime.drift_reference c h,ShapeTime.shift_reference h⟩

theorem elapsed (r : ℝ) {z : Q} (h : ShapeTime.Regular z) :
    HalfFock.Oscillator.Profile.elapsed r (ShapeTime.reference z) (sigma z) = ShapeTime.clock r z := by
  apply eval_ext
  intro x
  rw [HalfFock.Oscillator.Profile.elapsed_eval r (ShapeTime.reference_pos h) (positive_clock z),
    ShapeTime.clock_ratio r h]
  rfl

#print axioms spatial_clock
#print axioms normal_clock
#print axioms intrinsic
#print axioms elapsed
end Moving

end ADM.Quantum.Response
