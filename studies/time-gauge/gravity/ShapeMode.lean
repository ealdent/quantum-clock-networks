import ShapeAdvection
import ShapeRoot

/-! Reference half-density, its signed clock modulation and their overlaps. -/
noncomputable section
namespace ADM.Quantum.ShapeTime
open TorusSpace Wheeler HJ
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
open Half (Positive)
open Filter
open scoped Topology


theorem shift_reference {z : Q} (hz : Regular z) (X : Vec R) :
    Variation (fun t => reference (region.move z ((tangent X).X z) t))
      (Half.rate (1/2) X (reference z)) := by
  let F := fun t => region.read (region.move z ((tangent X).X z) t) fourth
  have h0 : F 0 = region.read z fourth := by simp only [F,Region.start]
  have p : Positive (F 0) := by rw [h0]; exact hz
  have h : Variation F (Half.rate 2 X (F 0)) := by
    rw [h0]
    have e : Half.rate 2 X (region.read z fourth) =
        region.velocity z fourth ((tangent X).X z) := by
      rw [move_fourth,Half.rate]
      apply eval_ext
      intro x
      simp only [map_add,map_smul,map_mul,map_ofNat,smul_eq_mul]
      ring
    rw [e]
    exact (region.jet z fourth ((tangent X).X z)).base
  have v := root_rate X (2/2) (root_rate X 2 h p) (root_pos p)
  rw [h0,show (2/2/2 : ℝ) = 1/2 by norm_num] at v
  exact v

theorem drift_reference (c : ℝ) {z : Q} (hz : Regular z) (N : R) :
    Variation (fun t => reference (region.move z (drift c N z) t)) 0 := by
  let F := fun t => region.read (region.move z (drift c N z) t) fourth
  have p : Positive (F 0) := by simp only [F,Region.start]; exact hz
  have h : Variation F 0 := by
    have hv := (region.jet z fourth (drift c N z)).base
    rw [show region.velocity z fourth (drift c N z) = 0 by rw [drift_eq,scale_fourth]] at hv
    exact hv
  exact root_fixed (root_fixed h p) (root_pos p)

/-- A covariantly specified probe of a signed clock field. -/
def packet (r : ℝ) (z : Q) : R := reference z * clock r z

theorem shift_packet (r : ℝ) {z : Q} (hz : Regular z) (X : Vec R) :
    Variation (fun t => packet r (region.move z ((tangent X).X z) t))
      (Half.rate (1/2) X (packet r z)) := by
  have h := (shift_reference hz X).mul (shift_clock r hz X)
  rw [Region.start] at h
  have e : Half.rate (1/2) X (packet r z) =
      Half.rate (1/2) X (reference z) * clock r z +
        reference z * chart.dir X (clock r z) := by
    rw [packet,Half.rate,Half.rate,Electric.Chart.dir_mul,add_mul,smul_mul_assoc]
    ring_nf
  rw [e]
  exact h

theorem drift_packet {c : ℝ} (hc : c ≠ 0) {z : Q} (hz : Regular z) (N : R) :
    Variation (fun t => packet (rate c) (region.move z (drift c N z) t))
      (reference z * N) := by
  have h := (drift_reference c hz N).mul (drift_clock hc hz N)
  rw [Region.start,zero_mul,zero_add] at h
  exact h

def normSq (z : Q) := avg (reference z * reference z)

theorem normSq_pos {z : Q} (hz : Regular z) : 0 < normSq z := by
  apply avg_pos
  intro x
  rw [map_mul]
  exact mul_pos (reference_pos hz x) (reference_pos hz x)

theorem invariant_overlap {F G : ℝ → R} (X : Vec R)
    (hF : Variation F (Half.rate (1/2) X (F 0)))
    (hG : Variation G (Half.rate (1/2) X (G 0))) :
    HasDerivAt (fun t => avg (F t * G t)) 0 0 := by
  have h := (hF.mul hG).average
  have e : Half.rate (1/2) X (F 0) * G 0 + F 0 * Half.rate (1/2) X (G 0) =
      densityRate chart X (F 0 * G 0) := by
    rw [Half.rate,Half.rate,densityRate,Electric.Chart.dir_mul]
    apply eval_ext
    intro x
    simp only [map_add,map_smul,map_mul,smul_eq_mul]
    ring
  rw [e,show avg (densityRate chart X (F 0 * G 0)) = 0 from
    each_density chart X integral _] at h
  exact h

#print axioms shift_reference
#print axioms drift_reference
#print axioms shift_packet
#print axioms drift_packet
#print axioms invariant_overlap

end ADM.Quantum.ShapeTime
