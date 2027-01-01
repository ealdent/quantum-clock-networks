import TensorCubicCalibrate
import TensorCubicGate

/-! # A real smooth reference pulse with nonzero response in one chosen channel -/
noncomputable section
namespace ADM.Quantum.HJ.TensorCubic
open Filter Set Flow RadialTT
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

open Flow.DeSitter Flow.DeSitter.Torus ADM.Gowdy ADM.Gowdy.Operator.Spectrum
open scoped InnerProductSpace
variable {c k : ℝ}

open TorusSpace LatticeTT EinsteinVertex
open TensorForm (Ray Forward forward_ne)
open LocalHessian (sine phase sine_eval)

namespace Window
open scoped ContDiff
variable {s t : ℝ} {f : ℝ → ℂ}

namespace Readout
open Binary
open scoped ComplexConjugate

namespace Scale
variable {d u v : ℝ} {p : ℝ → ℂ}

open MeasureTheory

def tone (n : ℕ) (r : ℝ) := Real.smoothTransition (2 - ((n:ℝ)*r)^2)

def shape (n : ℕ) (r : ℝ) := (tone n r:ℂ)

theorem tone_zero {n : ℕ} {r : ℝ} (h : 2 < ((n:ℝ)*r)^2) :
    shape n =ᶠ[𝓝 r] 0 := by
  have e : Continuous (fun y => ((n:ℝ)*y)^2) := by fun_prop
  filter_upwards [e.continuousAt (x:=r) (lt_mem_nhds h)] with y hy
  exact Complex.ofReal_eq_zero.mpr (Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr (le_of_lt hy)))

theorem tone_bound {n : ℕ} (hn : 2 ≤ n) (r : ℝ) (hr : 1 ≤ |r|) : 2 < ((n:ℝ)*r)^2 := by
  have h : (2:ℝ) ≤ n := by exact_mod_cast hn
  have a : 2 ≤ |(n:ℝ)*r| := by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    exact h.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hr)
  nlinarith [sq_abs ((n:ℝ)*r)]

theorem tone_history {n : ℕ} (hn : 2 ≤ n) : History (-1) 1 (shape n) := by
  refine ⟨⟨?_,tone_zero (tone_bound hn _ (by norm_num)),tone_zero (tone_bound hn _ (by norm_num))⟩,
    fun r hr => ?_,fun r hr => ?_,by norm_num⟩
  · have t : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
    exact Complex.ofRealCLM.contDiff.comp (t.comp (show
      ContDiff ℝ ∞ (fun r => 2 - ((n:ℝ)*r)^2) by fun_prop))
  · exact (tone_zero (tone_bound hn r (by linarith [neg_le_abs r]))).eq_of_nhds
  · exact (tone_zero (tone_bound hn r (hr.trans (le_abs_self r)))).eq_of_nhds

theorem shape_peak (n : ℕ) : Peak (shape n) 1 := by
  constructor
  · intro x
    rw [shape,tone,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  · exact ⟨0,by rw [shape,tone,Real.smoothTransition.one_of_one_le (by norm_num),
      Complex.ofReal_one,norm_one]⟩

theorem tone_pos {w : ℝ → ℂ} (hw : Continuous w) (hz : w 0 ≠ 0) :
    ∃ n : ℕ, 2 ≤ n ∧ (∫ r in (-1:ℝ)..1, shape n r * w r) ≠ 0 := by
  let F (x : ℝ) := (conj (w 0) * w x).re
  have hF : Continuous F := Complex.continuous_re.comp (continuous_const.mul hw)
  have hp : 0 < F 0 := by
    unfold F
    rw [Complex.conj_mul']
    rw [← Complex.ofReal_pow,Complex.ofReal_re]
    exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hz)
  obtain ⟨a,ha,he⟩ := Metric.eventually_nhds_iff.mp
    (hF.continuousAt (x:=0) |>.eventually (lt_mem_nhds hp))
  obtain ⟨n,hn⟩ := exists_nat_gt (max 2 (2/a))
  have nn : 2 ≤ n := by exact_mod_cast (show (2:ℝ) ≤ n from (le_max_left _ _).trans hn.le)
  have hi : 2 < (n:ℝ)*a := (div_lt_iff₀ ha).mp ((le_max_right _ _).trans_lt hn)
  have hb := (tone_history nn).regular.continuous
  let G := fun r => conj (w 0) * (shape n r * w r)
  have hg : Continuous G := continuous_const.mul (hb.mul hw)
  have eq (r : ℝ) : (G r).re = tone n r * F r := by
    rw [show G r = (tone n r:ℂ)*(conj (w 0)*w r) by dsimp [G,shape]; ring,Complex.re_ofReal_mul]
  have hs : 0 < ∫ r in (-1:ℝ)..1, (G r).re := by
    apply intervalIntegral.integral_pos (by norm_num) (Complex.continuous_re.comp hg).continuousOn
    · intro r _
      rw [Function.comp_apply,eq]
      by_cases hr : |r| < a
      · exact mul_nonneg (Real.smoothTransition.nonneg _)
          (le_of_lt (he (by simpa only [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs] using hr)))
      · have h2 : 2 < |(n:ℝ)*r| := by
          rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
          exact hi.trans_le (mul_le_mul_of_nonneg_left (le_of_not_gt hr) (Nat.cast_nonneg _))
        rw [tone,Real.smoothTransition.zero_of_nonpos (by nlinarith [sq_abs ((n:ℝ)*r)]),zero_mul]
    · exact ⟨0,by norm_num,by rw [Function.comp_apply,eq,tone,Real.smoothTransition.one_of_one_le (by norm_num),one_mul]; exact hp⟩
  refine ⟨n,nn,fun h => ?_⟩
  have h0 : (∫ r in (-1:ℝ)..1, G r) = 0 := by
    unfold G
    rw [intervalIntegral.integral_const_mul,h,mul_zero]
  rw [intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1)] at hs h0
  change 0 < ∫ r in Ioc (-1:ℝ) 1, RCLike.re (G r) at hs
  rw [integral_re hg.integrableOn_Ioc,h0] at hs
  exact (lt_irrefl (0:ℝ)) hs

#print axioms shape_peak
#print axioms tone_pos

end Scale

end Readout

end Window

end ADM.Quantum.HJ.TensorCubic
