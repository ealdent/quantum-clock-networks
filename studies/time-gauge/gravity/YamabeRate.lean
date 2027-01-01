import YamabeClock

/-! The clock rate along the actual ADM volume-gradient field. -/
noncomputable section
namespace ADM.Quantum.Yamabe
open TorusSpace Wheeler HJ
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
open Half (Positive)
open Filter
open scoped Topology

open ShapeTime (run scale drift logField rate)

theorem scaled_line (z : Q) (f : R) {t : ℝ} (hp : Positive (1 + t • f)) :
    (g (region.move z (scale z f) t)).q = (1 + t • f) • (g z).q := by
  have h : Positive (ShapeTime.segment (f+1) t) := by
    rwa [ShapeTime.segment,add_sub_cancel_right]
  have e := congrArg (fun w => (g w).q) (ShapeTime.move_scale z h)
  simp only [ShapeTime.conformal_q,ShapeTime.segment,add_sub_cancel_right] at e
  exact e

theorem scale_reference {z : Q} (hz : Admits z) (f : R) :
    Variation (fun t => reference (region.move z (scale z f) t)) 0 := by
  apply (Variation.const (reference z)).congr
  filter_upwards [(Variation.line 1 f).positive (by rw [zero_smul,add_zero]; exact pos_one)]
    with t ht
  exact (reference_shape hz ht (scaled_line z f ht)).symm

theorem scale_clock (r : ℝ) {z : Q} (hz : Admits z) (f : R) :
    Variation (fun t => clock r (region.move z (scale z f) t)) ((3/(4*r)) • f) := by
  have h := Variation.line 1 f
  have hp : Positive (1 + (0:ℝ) • f) := by rw [zero_smul,add_zero]; exact pos_one
  have hl := ShapeTime.log_variation (d:=f) h hp
    (fun x => by rw [zero_smul,add_zero,map_one,div_one])
  have he := (Variation.const (clock r z)).add (hl.smul (3/(4*r)))
  rw [zero_add] at he
  apply he.congr
  filter_upwards [h.positive hp] with t ht
  exact (clock_shape r hz ht (scaled_line z f ht)).symm

theorem drift_reference (c : ℝ) {z : Q} (hz : Admits z) (N : R) :
    Variation (fun t => reference (region.move z (drift c N z) t)) 0 := by
  rw [ShapeTime.drift_eq]
  exact scale_reference hz _

theorem drift_clock {c : ℝ} (hc : c ≠ 0) {z : Q} (hz : Admits z) (N : R) :
    Variation (fun t => clock (rate c) (region.move z (drift c N z) t)) N := by
  rw [ShapeTime.drift_eq]
  have h := scale_clock (rate c) hz ((-c/2) • N)
  rw [smul_smul,show 3/(4*rate c)*(-c/2) = 1 by unfold rate; field_simp; ring,one_smul] at h
  exact h

def reading (r : ℝ) (z : Q) := avg (reference z ^ 2 * clock r z)

theorem drift_reading {c : ℝ} (hc : c ≠ 0) {z : Q} (hz : Admits z) (N : R) :
    HasDerivAt (fun t => reading (rate c) (region.move z (drift c N z) t))
      (avg (reference z ^ 2 * N)) 0 := by
  have h := drift_reference c hz N
  have e := ((h.mul h).mul (drift_clock hc hz N)).average
  simpa only [reading,sq,Region.start,zero_mul,mul_zero,zero_add] using e

#print axioms scale_clock
#print axioms drift_reference
#print axioms drift_clock
#print axioms drift_reading
end ADM.Quantum.Yamabe
