import TorusMotionCurvatureBounds
import TorusMotionIdentityMean

/-! # Curvature estimates above a homogeneous reference

Only the low metric is constant. The quadratic coefficient and all its
geometry bounds are taken at the full metric. -/
noncomputable section
namespace ADM.Quantum.Motion
open TorusSpace Finset Filter
open scoped Topology
open TorusAtlas (Atlas Ball)
open TorusLapse (Cap cap_mul cap_sum)
open TorusStaticCurv (ConnCap gradSq grad_bound linear_cap)
open EinsteinVertex (gradient raised)
open LatticeReduced (connectionLinear)
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

namespace Curvature
variable {s c t : ℝ} {u : Atlas s c} {d d' : TorusAtlas.State}

structure Slice (u : Atlas s c) (d : TorusAtlas.State) : Prop where
  ball : Ball s u.t d
  close : Close (u.core d)
  small : ∀ x i j k, |eval x (chart.d k ((g (u.core d)).q i j))| ≤ 1

namespace Slice

theorem first (h : Slice u d) : gradient (g (u.core d)).q = gradient (waveQ d) := by
  rw [split_metric h.ball, EinsteinVertex.gradient_add,
    TorusStaticCurv.gradient_zero (low_q_const h.ball), zero_add]

theorem grad_cap (h : Slice u d) (x : Point) : ConnCap x (gradient (waveQ d)) 1 := by
  rw [← h.first]
  exact fun k i j => h.small x i j k

theorem action (h : Slice u d) :
    G (waveQ d)^2 / 8 ≤ -EinsteinVertex.action (u.core d) ∧
    -EinsteinVertex.action (u.core d) ≤ G (waveQ d)^2 / 2 := by
  have he := TorusStaticCurv.action_eq (X := waveQ d) (q := u.core d) (t := 1)
    (TorusStaticCurv.gradient_zero (low_q_const h.ball))
    (by simpa only [one_smul] using split_metric h.ball)
  have hb := TorusStaticCurv.bounds_of_metric (waveQ_free d) h.close
  rw [he, one_pow, one_mul, G_sq]
  constructor <;> linarith only [hb.1, hb.2]

theorem estimates (h : Slice u d) :
    G (waveQ d)^2 / 8 ≤ -EinsteinVertex.action (u.core d) ∧
    -EinsteinVertex.action (u.core d) ≤ G (waveQ d)^2 / 2 ∧
    L (rho (u.core d)) ≤ 1263600 * H2 (waveQ d) ∧
    ∀ f : R, avg f = 0 →
      |avg (f * rho (u.core d))| ≤ 1263600 * G (waveQ d) * W (grad chart f) := by
  have hc := diagonal h.close h.first h.grad_cap
  refine ⟨h.action.1, h.action.2, hc.strong, fun f hf => (hc.weak f hf).trans ?_⟩
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by norm_num) (G_nonneg _)) (W_nonneg _)

/-- The free metric waves may agree even if the input momenta differ. -/
theorem difference (h : Slice u d) (h' : Slice u d') (hw : waveQ d = waveQ d')
    (ht : 0 ≤ t) (hb : ∀ x, Cap x ((g (u.core d)).b - (g (u.core d')).b) t)
    (hd : ∀ x, Cap x ((g (u.core d)).dens - (g (u.core d')).dens) t) :
    |EinsteinVertex.action (u.core d) - EinsteinVertex.action (u.core d')| ≤
      1263600 * t * G (waveQ d)^2 ∧
    L (rho (u.core d) - rho (u.core d')) ≤ 1263600 * t * H2 (waveQ d) := by
  have ht' : t ≤ t * 2 := by linarith
  have hc : Comparison (u.core d) (u.core d') (waveQ d) t :=
    ⟨ht, h.first, h'.first.trans (congrArg gradient hw.symm), h.grad_cap,
      fun x i j => ⟨h.close.inv x i j, h'.close.inv x i j, (hb x i j).trans ht'⟩,
      fun x i j => ⟨h.close.dens x i j, h'.close.dens x i j, (hd x i j).trans ht'⟩⟩
  exact ⟨hc.action_diff.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by norm_num) ht) (sq_nonneg _)), hc.strong_diff⟩

#print axioms first
#print axioms grad_cap
#print axioms action
#print axioms estimates
#print axioms difference
end Slice
end Curvature
end ADM.Quantum.Motion
