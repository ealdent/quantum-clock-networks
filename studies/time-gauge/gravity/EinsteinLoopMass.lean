import EinsteinLoopRenormalized

/-! # A positive equal-time mass, uniform even for soft legs -/
noncomputable section
namespace ADM.Quantum.HJ.TensorCubic.Loop
open Filter Set Flow RadialTT Flow.DeSitter Flow.DeSitter.Torus
open ADM.Gowdy ADM.Gowdy.Operator.Spectrum
open Window
open EinsteinVertex.Collinear (cutoff mem_cutoff cutoff_tendsto)
open scoped Topology InnerProductSpace ComplexConjugate ContDiff
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096


variable {s t c : ℝ} {f : ℝ → ℂ}

def Active (s t : ℝ) (f : ℝ → ℂ) := ∃ r ∈ Ioo s t, f r ≠ 0

def power (c : ℝ) (v : ℝ → ℂ) (r : ℝ) := ‖v r‖^2 * size c r

def mass (s t c : ℝ) (v : ℝ → ℂ) := ∫ r in s..t, power c v r

def baseMode (c : ℝ) (f : ℝ → ℂ) (r : ℝ) := raise c f r * (path c r)^3

theorem power_cont {v : ℝ → ℂ} (hv : Continuous v) (c : ℝ) :
    Continuous (power c v) := (hv.norm.pow 2).mul
      (continuous_iff_continuousAt.mpr fun r => (size_deriv c r).continuousAt)

theorem power_nonneg (v : ℝ → ℂ) (c r : ℝ) : 0 ≤ power c v r :=
  mul_nonneg (sq_nonneg _) (size_pos c r).le

theorem contact_diag {v : ℝ → ℂ} (hv : Continuous v) (s t c : ℝ) :
    contact s t c v v = (mass s t c v : ℂ) := by
  have hi := (power_cont hv c).intervalIntegrable s t (μ := MeasureTheory.volume)
  refine Eq.trans ?_ (Complex.ofRealCLM.intervalIntegral_comp_comm hi)
  refine intervalIntegral.integral_congr (fun r _ => ?_)
  change conj (v r) * (v r * size c r) = (‖v r‖^2 * size c r : ℝ)
  rw [← mul_assoc,mul_comm (conj _),Complex.mul_conj,Complex.normSq_eq_norm_sq,
    Complex.ofReal_mul]

theorem base_cont (hf : Continuous f) (hc : c ≠ 0) : Continuous (baseMode c f) :=
  (hf.mul (size_smooth c).continuous).mul ((path_smooth hc).continuous.pow 3)

theorem mass_positive (hf : Continuous f) (hc : c ≠ 0) (ha : Active s t f) :
    0 < mass s t c (baseMode c f) := by
  obtain ⟨r,hr,hne⟩ := ha
  refine intervalIntegral.integral_pos (hr.1.trans hr.2)
    (power_cont (base_cont hf hc) c).continuousOn (fun x _ => power_nonneg _ _ _)
    ⟨r,Ioo_subset_Icc_self hr,?_⟩
  have he : baseMode c f r ≠ 0 := mul_ne_zero
    (mul_ne_zero hne (Complex.ofReal_ne_zero.mpr (size_pos c r).ne'))
    (pow_ne_zero _ (point_ne hc (size_pos c r)))
  exact mul_pos (sq_pos_of_pos (norm_pos_iff.mpr he)) (size_pos c r)

theorem leg_lower (c k r : ℝ) : ‖path c r‖ ≤ ‖leg c k r‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [← Complex.normSq_eq_norm_sq,← Complex.normSq_eq_norm_sq,Complex.normSq_apply,
    Complex.normSq_apply,leg,← Complex.ofReal_inv,Complex.add_re,Complex.add_im,
    Complex.ofReal_im,Complex.ofReal_re]
  have he : (path c r).re = 0 := by
    rw [path,point,← Complex.ofReal_mul,Complex.div_ofReal_re,Complex.I_re,zero_div]
  rw [he]
  nlinarith [sq_nonneg k⁻¹]

theorem slow_lower (c : ℝ) (f : ℝ → ℂ) (g : Triad) (r : ℝ) :
    ‖baseMode c f r‖ ≤ ‖slow c f g r‖ := by
  simp only [baseMode,slow,norm_mul,pow_succ,pow_zero,one_mul,← mul_assoc]
  gcongr <;> exact leg_lower _ _ _

theorem mass_lower (h : Bump s t f) (hc : c ≠ 0) (hst : s ≤ t) (g : Triad) :
    mass s t c (baseMode c f) ≤ mass s t c (slow c f g) := by
  refine intervalIntegral.integral_mono_on hst
    ((power_cont (base_cont h.regular.continuous hc) c).intervalIntegrable _ _)
    ((power_cont ((slow_control h hc).bump g).regular.continuous c).intervalIntegrable _ _)
    (fun r _ => ?_)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (slow_lower c f g r) 2)
    (size_pos c r).le

#print axioms contact_diag
#print axioms mass_positive
#print axioms mass_lower
end ADM.Quantum.HJ.TensorCubic.Loop
