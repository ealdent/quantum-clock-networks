import ShapeMode

/-! A spatially invariant signed reading, with strictly positive response
to any nonzero nonnegative normal lapse. -/
noncomputable section
namespace ADM.Quantum.ShapeTime
open TorusSpace Wheeler HJ
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
open Half (Positive)
open Filter
open scoped Topology


def weighted (z : Q) (N : R) : ℝ :=
  avg (reference z * (reference z * N)) / normSq z

def reading (r : ℝ) (z : Q) : ℝ := weighted z (clock r z)

theorem weighted_const {z : Q} (hz : Regular z) (t : ℝ) :
    weighted z (t • (1:R)) = t := by
  rw [weighted,mul_smul_comm,mul_one,mul_smul_comm,map_smul,smul_eq_mul]
  exact mul_div_cancel_right₀ t (normSq_pos hz).ne'

theorem weighted_pos {z : Q} (hz : Regular z) {N : R}
    (hN : ∀ x, 0 ≤ eval x N) (hne : N ≠ 0) : 0 < weighted z N := by
  have hp : ∃ x, 0 < eval x N := by
    by_contra! hn
    exact hne (eval_ext fun x => by rw [map_zero]; exact le_antisymm (hn x) (hN x))
  obtain ⟨x,hx⟩ := hp
  apply div_pos _ (normSq_pos hz)
  apply avg_pos_of_point _ _ x
  · rw [map_mul,map_mul]
    exact mul_pos (reference_pos hz x) (mul_pos (reference_pos hz x) hx)
  · intro y
    rw [map_mul,map_mul]
    exact mul_nonneg (reference_pos hz y).le (mul_nonneg (reference_pos hz y).le (hN y))

theorem reading_run {r : ℝ} (hr : r ≠ 0) {z : Q} (hz : Regular z) (T : R) :
    reading r (run r z T) = reading r z + weighted z T := by
  simp only [reading,weighted,run_clock hr hz,normSq,run_reference,mul_add,map_add,add_div]

theorem reading_run_const {r : ℝ} (hr : r ≠ 0) {z : Q} (hz : Regular z) (t : ℝ) :
    reading r (run r z (t • (1:R))) = reading r z + t := by
  rw [reading_run hr hz,weighted_const hz]

theorem shift_normSq {z : Q} (hz : Regular z) (X : Vec R) :
    HasDerivAt (fun t => normSq (region.move z ((tangent X).X z) t)) 0 0 := by
  let F := fun t => reference (region.move z ((tangent X).X z) t)
  have h : Variation F (Half.rate (1/2) X (F 0)) := by
    simpa only [F,Region.start] using shift_reference hz X
  exact invariant_overlap X h h

theorem shift_reading (r : ℝ) {z : Q} (hz : Regular z) (X : Vec R) :
    HasDerivAt (fun t => reading r (region.move z ((tangent X).X z) t)) 0 0 := by
  let F := fun t => reference (region.move z ((tangent X).X z) t)
  let G := fun t => packet r (region.move z ((tangent X).X z) t)
  have hF : Variation F (Half.rate (1/2) X (F 0)) := by
    simpa only [F,Region.start] using shift_reference hz X
  have hG : Variation G (Half.rate (1/2) X (G 0)) := by
    simpa only [G,Region.start] using shift_packet r hz X
  have h := (invariant_overlap X hF hG).div (shift_normSq hz X)
    (by rw [Region.start]; exact (normSq_pos hz).ne')
  rw [zero_mul,mul_zero,sub_zero,zero_div] at h
  exact h

theorem drift_reading {c : ℝ} (hc : c ≠ 0) {z : Q} (hz : Regular z) (N : R) :
    HasDerivAt (fun t => reading (rate c) (region.move z (drift c N z) t)) (weighted z N) 0 := by
  have h := drift_reference c hz N
  have hn := (h.mul (drift_packet hc hz N)).average
  have hd := (h.mul h).average
  rw [Region.start,zero_mul,zero_add] at hn
  rw [zero_mul,mul_zero,add_zero,map_zero] at hd
  have v := hn.div hd (by rw [Region.start]; exact (normSq_pos hz).ne')
  rw [Region.start,mul_zero,sub_zero] at v
  have e (a : ℝ) : a * normSq z / normSq z ^ 2 = a / normSq z := by
    have hp := (normSq_pos hz).ne'
    field_simp
  rw [show avg (reference z * reference z) = normSq z from rfl,e] at v
  exact v

#print axioms weighted_pos
#print axioms reading_run_const
#print axioms shift_reading
#print axioms drift_reading

end ADM.Quantum.ShapeTime
