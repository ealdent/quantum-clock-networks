import YamabeDrift

/-! Two scalar readouts, with distinct lapse weights. Total volume time
does not require a Yamabe solution or a completion of the spatial shift. -/
noncomputable section
namespace ADM.Quantum.Yamabe
open TorusSpace Wheeler HJ
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
open Half (Positive)
open Filter
open scoped Topology

open ShapeTime (rate move_v drift_eq scale_v)
variable {X : ℝ → Vec R} {Z : ℝ → Q} {c : ℝ} {N : ℝ → R}

theorem Drifts.volume_rate (h : Drifts Z c N X) (t : ℝ) :
    HasDerivAt (fun s => volume (Z s)) (2*rate c * avg ((g (Z t)).v * N t)) t := by
  apply shift_deriv
  have e := ((h t).read metric.v).average
  simp only [read_v,move_v,drift_eq,scale_v,map_add,
    show ∀ f, avg (densityRate chart (X t) f) = 0 from each_density chart (X t) integral,
    zero_add,smul_mul_assoc,map_smul,smul_eq_mul] at e
  convert e using 1
  rw [mul_comm (N t),rate]
  ring

theorem Drifts.volumeTime_rate (h : Drifts Z c N X) (hc : c ≠ 0) (t : ℝ) :
    HasDerivAt (fun s => volumeTime (rate c) (Z s))
      (avg ((g (Z t)).v * N t) / volume (Z t)) t := by
  have hr : rate c ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) hc) (by norm_num)
  have hv := (volume_pos (Z t)).ne'
  convert ((h.volume_rate t).log hv).div_const (2*rate c) using 1
  field_simp

theorem Drifts.reading_rate (h : Drifts Z c N X) (hp : CompleteShift X) (hc : c ≠ 0)
    (hz : Admits (Z 0)) (t : ℝ) :
    HasDerivAt (fun s => reading (rate c) (Z s)) (avg (reference (Z t) ^ 2 * N t)) t := by
  simp only [reading,reference_sq]
  apply shift_deriv
  have e := ((h.transported hp hz t).mul (h.clock_rate hp hc hz t)).average
  have hf (a b : R) :
      densityRate chart (X t) a * b + a * (chart.dir (X t) b + N t) =
        densityRate chart (X t) (a*b) + a * N t := by
    rw [densityRate,densityRate,Electric.Chart.dir_mul]
    ring
  simp only [add_zero,hf,map_add,
    show ∀ f, avg (densityRate chart (X t) f) = 0 from each_density chart (X t) integral,
    zero_add] at e
  exact e

private theorem weighted_pos {a b : R} (ha : Positive a)
    (hb : ∀ x, 0 ≤ eval x b) (hne : b ≠ 0) : 0 < avg (a*b) := by
  have hp : ∃ x, 0 < eval x b := by
    by_contra! hn
    exact hne (eval_ext fun x => by rw [map_zero]; exact le_antisymm (hn x) (hb x))
  obtain ⟨x,hx⟩ := hp
  apply avg_pos_of_point _ _ x
  · rw [map_mul]
    exact mul_pos (ha x) hx
  · intro y
    rw [map_mul]
    exact mul_nonneg (ha y).le (hb y)

theorem Drifts.volumeTime_increases (h : Drifts Z c N X) (hc : c ≠ 0)
    (hN : ∀ t, (∀ x, 0 ≤ eval x (N t)) ∧ N t ≠ 0) :
    StrictMono (fun s => volumeTime (rate c) (Z s)) := by
  apply strictMono_of_deriv_pos
  intro t
  rw [(h.volumeTime_rate hc t).deriv]
  exact div_pos (weighted_pos (g_positive _) (hN t).1 (hN t).2) (volume_pos _)

theorem Drifts.reading_increases (h : Drifts Z c N X) (hp : CompleteShift X) (hc : c ≠ 0)
    (hz : Admits (Z 0)) (hN : ∀ t, (∀ x, 0 ≤ eval x (N t)) ∧ N t ≠ 0) :
    StrictMono (fun s => reading (rate c) (Z s)) := by
  apply strictMono_of_deriv_pos
  intro t
  rw [(h.reading_rate hp hc hz t).deriv]
  exact weighted_pos (pos_pow (reference_pos _) 2) (hN t).1 (hN t).2

#print axioms Drifts.volumeTime_rate
#print axioms Drifts.reading_rate
#print axioms Drifts.volumeTime_increases
#print axioms Drifts.reading_increases
end ADM.Quantum.Yamabe
