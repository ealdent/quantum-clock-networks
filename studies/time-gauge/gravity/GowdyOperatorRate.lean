import GowdyOperatorInstant
import HJSampleCesaro

/-!
# The ultraviolet growth rate is fixed by the area
-/
noncomputable section
namespace ADM.Gowdy.Operator
open MeasureTheory Weyl Renorm Filter
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1240000
set_option synthInstance.maxHeartbeats 240000

open UV (freq)
open ADM.Quantum.HJ.Sample (mean weighted_mean)

variable {s t : ℝ}

theorem variance_rate (hs : 0 < s) (ht : 0 < t) :
    Tendsto (fun n => vacuumVariance s t n / n) atTop (𝓝 (1/(4*t^2))) := by
  have h1 : Tendsto (mean (fun _ => 1)) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have h : (n:ℝ) ≠ 0 := by positivity
    simp [mean,h]
  have h : Tendsto (fun i => ‖2 * (raw (freq i) s t).pair‖^2)
      atTop (𝓝 (1/(4*t^2))) := by
    have h' := (pair_limit hs ht).const_mul 4
    rw [show (4:ℝ)*(1/(16*t^2)) = 1/(4*t^2) by ring] at h'
    refine h'.congr' (Eventually.of_forall fun i => ?_)
    dsimp only
    rw [norm_mul,Complex.norm_ofNat]
    ring
  simpa only [mean,vacuumVariance,mul_one] using weighted_mean (fun _ => zero_le_one) h1 h

theorem rate_identifies_area {s' t' : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hs' : 0 < s') (ht' : 0 < t')
    (h : ∀ᶠ n in atTop, vacuumVariance s t n = vacuumVariance s' t' n) : t = t' := by
  have he : (1:ℝ)/(4*t^2) = 1/(4*t'^2) :=
    tendsto_nhds_unique (variance_rate hs ht) ((variance_rate hs' ht').congr'
      (h.mono (fun n hn => by dsimp only; rw [hn])))
  rw [one_div,one_div,inv_inj] at he
  exact (sq_eq_sq₀ ht.le ht'.le).mp (mul_left_cancel₀ (by norm_num : (4:ℝ) ≠ 0) he)

#print axioms variance_rate
#print axioms rate_identifies_area
end ADM.Gowdy.Operator
