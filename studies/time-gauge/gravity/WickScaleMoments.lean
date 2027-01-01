import TensorCubicGroup

/-!
All eight channel moments scale under affine changes of the de Sitter
reference clock. A profile composed with the change of time retains one
factor of the slope. The rate-compensated pullback retains none.
-/
noncomputable section
namespace ADM.Quantum.HJ.TensorCubic.Window.Readout.Scale
open ADM.Gowdy ADM.Gowdy.Operator.Spectrum
open Flow Flow.DeSitter Flow.DeSitter.Torus
open Filter Set Wick
open scoped Topology InnerProductSpace ComplexConjugate ContDiff
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
variable {c d s t u v : ℝ} {f p : ℝ → ℂ}

namespace Map
variable (L : Map c d)

theorem signed_amp (hc : c ≠ 0) (hd : d ≠ 0) {k : ℝ} (hk : 0 < k) (r : ℝ) (j : Bool) :
    Wick.signed j (Triad.amp c k r) =
      (L.a:ℂ) * Wick.signed j (Triad.amp d k (L.atTime r)) := by
  rw [sign_amp hc hk, sign_amp hd hk, L.same_point, ← L.channels k]
  cases j <;> simp [Wick.signed, mul_assoc]

theorem instant_scale (hc : c ≠ 0) (hd : d ≠ 0) (g : Triad) (j : Signs) (r : ℝ) :
    instant c r g j = (L.a:ℂ)^3 * instant d (L.atTime r) g j := by
  rw [instant, instant, L.signed_amp hc hd (siteK_pos g.a),
    L.signed_amp hc hd (siteK_pos g.b), L.signed_amp hc hd (siteK_pos g.d)]
  ring

theorem moment_scale (hc : c ≠ 0) (hd : d ≠ 0) (g : Triad) (j : Signs) :
    moment s t c (fun r => p (L.atTime r)) g j =
      (L.a:ℂ) * moment (L.atTime s) (L.atTime t) d p g j := by
  rw [moment, moment, atTime, atTime, ← intervalIntegral.smul_integral_comp_mul_add,
    ← intervalIntegral.integral_smul, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro r _
  change p (L.atTime r) * (size c r:ℂ) * instant c r g j =
    (L.a:ℂ) * (L.a • (p (L.atTime r) * (size d (L.atTime r):ℂ) *
      instant d (L.atTime r) g j))
  rw [L.instant_scale hc hd, L.transport, Complex.ofReal_mul, Complex.real_smul]
  ring

theorem moment_pull (hc : c ≠ 0) (hd : d ≠ 0) (g : Triad) (j : Signs) :
    moment s t c (L.pull p) g j = moment (L.atTime s) (L.atTime t) d p g j := by
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr L.positive.ne')
  rw [← L.moment_scale hc hd, moment, moment, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro r _
  dsimp only [Window.raise, pull]
  have hn : (L.a:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr L.positive.ne'
  field_simp

end Map

theorem History.moment_total (h : History s t f) (a b : ℝ) (ha : a ≤ s) (hb : t ≤ b)
    (c : ℝ) (g : Triad) (j : Signs) : moment s t c f g j = moment a b c f g j := by
  let F (r : ℝ) := Window.raise c f r * instant c r g j
  have hz : (∫ r in a..s, F r) = 0 := by
    rw [← intervalIntegral.integral_zero (a:=a) (b:=s) (E:=ℂ)]
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le ha] at hr
    simp only [F, Window.raise, h.before r hr.2, zero_mul]
  have he : (∫ r in t..b, F r) = 0 := by
    rw [← intervalIntegral.integral_zero (a:=t) (b:=b) (E:=ℂ)]
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le hb] at hr
    simp only [F, Window.raise, h.after r hr.1, zero_mul]
  have hF : Continuous F := (h.regular.continuous.mul (size_smooth c).continuous).mul
    ((continuous_apply j).comp (Wick.instant_continuous c g))
  change (∫ r in s..t, F r) = ∫ r in a..b, F r
  rw [← intervalIntegral.integral_add_adjacent_intervals (hF.intervalIntegrable a s)
    (hF.intervalIntegrable s b), ← intervalIntegral.integral_add_adjacent_intervals
    (hF.intervalIntegrable s t) (hF.intervalIntegrable t b), hz, he, zero_add, add_zero]

theorem History.moment_independent (h : History s t f) (k : History u v f)
    (c : ℝ) (g : Triad) (j : Signs) : moment s t c f g j = moment u v c f g j := by
  rw [h.moment_total (min s u) (max t v) (min_le_left _ _) (le_max_left _ _),
    k.moment_total (min s u) (max t v) (min_le_right _ _) (le_max_right _ _)]

theorem Map.full_matrix (L : Map c d) (hc : c ≠ 0) (hd : d ≠ 0)
    (e : Catalog) {n : ℕ} (hn : 2 ≤ n) (h : History s t (schedule d n c)) :
    ∀ (g : Ordered e) (j : Signs), matrix e s t c (schedule d n c) g j =
      (L.a:ℂ) * matrix e (-1) 1 d (shape n) g j := by
  intro g j
  rw [matrix, matrix, h.moment_independent (L.runs hd hn), L.schedule_eq hd,
    L.moment_scale hc hd, L.right_inv, L.right_inv]

#print axioms Map.moment_scale
#print axioms Map.moment_pull
#print axioms Map.full_matrix
end ADM.Quantum.HJ.TensorCubic.Window.Readout.Scale
