import SplitADMTriple

/-!
Pointwise cancellations in the three-normal Jacobi identity. Both the
cyclic lapse and the cyclic variation of the structure function vanish.
-/

noncomputable section
namespace ADM.SplitADM
open SplitLimit TorusSpace Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Finset

private theorem wedge_cycle (f m u : R) :
    u • Metric.wedge chart f m + f • Metric.wedge chart m u +
      m • Metric.wedge chart u f = 0 := by
  funext i
  simp only [Metric.wedge, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, Pi.zero_apply]
  ring

private theorem scaled_cycle (A : Tensor R) (s f m u : R) :
    u • (s • applyVec A (Metric.wedge chart f m)) +
      f • (s • applyVec A (Metric.wedge chart m u)) +
      m • (s • applyVec A (Metric.wedge chart u f)) = 0 := by
  simp only [← scale_apply A _ s]
  rw [← apply_mul, ← apply_mul, ← apply_mul,
    ← apply_add, ← apply_add, wedge_cycle]
  funext i
  simp [applyVec]

theorem beta_cycle (a : Tensor R) (f m u : R) :
    u • beta chart a f m + f • beta chart a m u + m • beta chart a u f = 0 :=
  scaled_cycle (cof a) (det a ^ 4) f m u

private theorem dir_cycle {a : Tensor R} (ha : Sym a) (f m u : R) :
    chart.dir (beta chart a f m) u + chart.dir (beta chart a m u) f +
      chart.dir (beta chart a u f) m = 0 := by
  have eq (X : Vec R) (r : R) : chart.dir X r = dot (grad chart r) X := dot_comm _ _
  simp only [eq, beta, Metric.wedge, apply_sub, apply_mul, dot_mul, dot_sub]
  have h := cofactor_sym ha
  rw [dot_sym h (grad chart u) (grad chart m), dot_sym h (grad chart u) (grad chart f),
    dot_sym h (grad chart f) (grad chart m)]
  ring

theorem lapse_cycle (x : Data) (f m u : R) :
    lapseRate (betaAt x f m) u + lapseRate (betaAt x m u) f +
      lapseRate (betaAt x u f) m = 0 := by
  have h := congrArg chart.div (beta_cycle (metric x) f m u)
  have hz : chart.div 0 = 0 := by simp [Electric.Chart.div]
  simp only [Electric.Chart.div_add, Electric.Chart.div_mul, hz] at h
  unfold lapseRate betaAt
  calc
    _ = 6 * (chart.dir (beta chart (metric x) f m) u +
      chart.dir (beta chart (metric x) m u) f + chart.dir (beta chart (metric x) u f) m) -
      5 * (u * chart.div (beta chart (metric x) f m) + chart.dir (beta chart (metric x) f m) u +
        (f * chart.div (beta chart (metric x) m u) + chart.dir (beta chart (metric x) m u) f) +
        (m * chart.div (beta chart (metric x) u f) + chart.dir (beta chart (metric x) u f) m)) := by ring
    _ = 0 := by rw [h, dir_cycle (metric_sym x)]; ring

private theorem cof_scale (a H : Tensor R) (u : R) :
    cofRate a (u • H) = u • cofRate a H := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [cofRate, cof] <;> ring

private theorem along_scale (x : Data) (f m u : R) :
    betaAlong x f m u = u • betaRate (metric x)
      (qdot (metric x) (momentum x) 1) f m := by
  have h : qdot (metric x) (momentum x) u = u • qdot (metric x) (momentum x) 1 := by
    rw [qdot, qdot, ← mul_smul]
    congr 1
    ring
  rw [betaAlong, h, betaRate, betaRate, pair_mul, cof_scale, scale_apply]
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem betaAlong_cycle (x : Data) (f m u : R) :
    betaAlong x f m u + betaAlong x m u f + betaAlong x u f m = 0 := by
  let a := metric x
  let H := qdot a (momentum x) 1
  have h := congrArg₂ (· + ·)
    (scaled_cycle (cof a) (4 * det a ^ 3 * pair (cof a) H) f m u)
    (scaled_cycle (cofRate a H) (det a ^ 4) f m u)
  simp only [zero_add] at h
  simp only [along_scale, betaRate, smul_add]
  refine Eq.trans ?_ h
  unfold H a
  abel

#print axioms beta_cycle
#print axioms lapse_cycle
#print axioms betaAlong_cycle

end ADM.SplitADM
