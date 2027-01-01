import ShapeClock
import ShapeLogVariation

/-! Signed local time moves as a scalar under the true spatial ADM vector
field, and with unit lapse response along the volume-phase drift. -/
noncomputable section
namespace ADM.Quantum.ShapeTime
open TorusSpace Wheeler HJ
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
open Half (Positive)
open Filter
open scoped Topology


theorem regular_open {z : Q} (hz : Regular z) (u : Fields J) :
    ∀ᶠ t in 𝓝 (0:ℝ), Regular (region.move z u t) :=
  (region.jet z fourth u).base.positive (by rw [Region.start]; exact hz)

theorem clock_variation (r : ℝ) {z : Q} (hz : Regular z) (u : Fields J) (d : R)
    (he : ∀ x, eval x d =
      (2 * (eval x (region.velocity z metric.v u) / eval x (g z).v) -
        eval x (region.velocity z fourth u) / eval x (region.read z fourth)) / (4*r)) :
    Variation (fun t => clock r (region.move z u t)) d := by
  let dv := Two.ratio (region.velocity z metric.v u) (g z).v
  let df := Two.ratio (region.velocity z fourth u) (region.read z fourth)
  have hv : Variation (fun t => (g (region.move z u t)).v) (region.velocity z metric.v u) := by
    simpa only [read_v] using (region.jet z metric.v u).base
  have h₁ := log_variation (d := dv) hv (by rw [Region.start]; exact g_positive z)
    (fun x => by rw [Region.start]; exact Two.ratio_at _ (g_positive z) x)
  have h₂ := log_variation (d := df) (region.jet z fourth u).base
    (by rw [Region.start]; exact hz)
    (fun x => by rw [Region.start]; exact Two.ratio_at _ hz x)
  have hd : d = (4*r)⁻¹ • ((2:ℝ) • dv - df) := by
    apply eval_ext
    intro x
    unfold dv df
    rw [he,map_smul,map_sub,map_smul,smul_eq_mul,smul_eq_mul,
      Two.ratio_at _ (g_positive z),Two.ratio_at _ hz,div_eq_inv_mul (2 * _ - _)]
  rw [hd]
  exact (((h₁.smul 2).sub h₂).smul (4*r)⁻¹)

theorem shift_clock (r : ℝ) {z : Q} (hz : Regular z) (X : Vec R) :
    Variation (fun t => clock r (region.move z ((tangent X).X z) t))
      (chart.dir X (clock r z)) := by
  apply clock_variation r hz
  intro x
  rw [move_v,move_fourth,densityRate,clock,dir_real,Electric.Chart.dir_sub,dir_real,
    map_smul,map_sub,map_smul,smul_eq_mul,smul_eq_mul,dir_log (g_positive z),dir_log hz]
  simp only [map_mul,map_add,map_ofNat]
  have hv := (g_positive z x).ne'
  have hf := (hz x).ne'
  rw [div_eq_inv_mul (2 * _ - _)]
  congr 1
  field_simp
  ring

/-- The eikonal gradient coefficient of the scalar transport equation. -/
def drift (c : ℝ) (N : R) (z : Q) : Fields J :=
  (2*c) • (kernel N).A z (region.mom z metric.v)

theorem drift_eq (c : ℝ) (N : R) (z : Q) :
    drift c N z = scale z ((-c/2:ℝ) • N) := by
  rw [drift,volume_A,smul_smul,show 2*c*(-1/4) = -c/2 by ring]
  funext j
  rcases j with _ | ⟨a,b⟩
  · exact smul_zero (-c/2:ℝ)
  · change (-c/2:ℝ) • (N * (g z).q a b) = ((-c/2:ℝ) • N) * (g z).q a b
    rw [smul_mul_assoc]

def rate (c : ℝ) : ℝ := -3*c/8

theorem drift_clock {c : ℝ} (hc : c ≠ 0) {z : Q} (hz : Regular z) (N : R) :
    Variation (fun t => clock (rate c) (region.move z (drift c N z) t)) N := by
  apply clock_variation _ hz
  intro x
  rw [drift_eq,scale_fourth,scale_v,map_zero,zero_div,sub_zero]
  simp only [map_smul,map_mul,smul_eq_mul,rate]
  have hv := (g_positive z x).ne'
  field_simp
  ring

#print axioms regular_open
#print axioms shift_clock
#print axioms drift_clock
end ADM.Quantum.ShapeTime
