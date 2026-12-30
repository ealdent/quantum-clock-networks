import YamabeScale
import TorusExact
import ADMVolumeSpatial

/-! Positive Dirichlet energy for the untruncated ADM metric. Vanishing
energy implies a constant field on the periodic cover. -/
noncomputable section
namespace ADM.Quantum.Yamabe
open TorusSpace Wheeler HJ
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
open ShapeTime
open Half (Positive)
open Filter
open scoped Topology Matrix


theorem mean_nonneg {f : R} (h : ∀ x, 0 ≤ eval x f) : 0 ≤ avg f := by
  by_cases hp : ∃ x, 0 < eval x f
  · obtain ⟨x,hx⟩ := hp
    exact (avg_pos_of_point f h x hx).le
  push_neg at hp
  have hz : f = 0 := eval_ext fun x => by rw [map_zero]; exact le_antisymm (hp x) (h x)
  rw [hz,map_zero]

def energy (z : Q) (u : R) := avg (chart.dir (flux z u) u)

theorem energy_density (z : Q) (u : R) (x : Point) :
    eval x (chart.dir (flux z u) u) =
      eval x (g z).v * (star (gradientAt u x) ⬝ᵥ (atPoint (g z).b x *ᵥ gradientAt u x)) := by
  have e : applyVec (g z).b (grad chart u) = (g z).metricShift 1 u := by
    have e : grad chart (1:R) = 0 := by funext i; simp [grad]
    simp [Metric.metricShift,Metric.wedge,e]
  rw [flux,Metric.dens,scale_apply,Electric.Chart.scale_dir,map_mul,e,deform_energy]

theorem density_nonneg (z : Q) (u : R) (x : Point) :
    0 ≤ eval x (chart.dir (flux z u) u) := by
  rw [energy_density]
  exact mul_nonneg (g_positive z x).le ((inverse_positive z x).posSemidef.2 _)

theorem energy_nonneg (z : Q) (u : R) : 0 ≤ energy z u := mean_nonneg (density_nonneg z u)

theorem energy_zero {z : Q} {u : R} (he : energy z u = 0) :
    u = algebraMap ℝ R (avg u) := by
  have hd (x : Point) : gradientAt u x = 0 := by
    by_contra hx
    have hp : 0 < energy z u := avg_pos_of_point _ (density_nonneg z u) x (by
      rw [energy_density]; exact mul_pos (g_positive z _) ((inverse_positive z x).2 _ hx))
    exact hp.ne' he
  apply scalar_of_d_zero
  intro i
  apply eval_ext
  intro x
  rw [map_zero]
  exact congrFun (hd x) i

theorem green (z : Q) (u : R) : avg (u * lap z u) = -energy z u := by
  have e : avg (chart.div (u • flux z u)) = 0 := total_derivative integral _
  rw [Electric.Chart.div_mul,map_add] at e
  exact eq_neg_of_add_eq_zero_left e

#print axioms energy_nonneg
#print axioms energy_zero
#print axioms green
end ADM.Quantum.Yamabe
