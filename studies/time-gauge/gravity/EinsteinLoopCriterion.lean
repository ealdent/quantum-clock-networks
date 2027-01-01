import EinsteinLoopThreshold

/-! # The exact phase-subtraction threshold, on the actual finite Wick evolution -/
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


variable (e : Catalog) {s t c : ℝ} (u : ℝ) {f : ℝ → ℂ}

def remainder (s t c : ℝ) (f : ℝ → ℂ) (n : ℕ) (g : Ordered e) :=
  term e s t c f g.val - subtraction s t c f g.val n

def atOrder (s t c u : ℝ) (f : ℝ → ℂ) (n : ℕ) (K : Finset Site) :=
  dyson e s t c u f K +
    ((∑ g ∈ cutoff e K, (subtraction s t c f g.val n).im : ℝ) : ℂ) * Complex.I

theorem atOrder_im (s t c : ℝ) (f : ℝ → ℂ) (n : ℕ) (K : Finset Site) :
    (atOrder e s t c u f n K).im = residualPhase e s t c u f n K := by
  rw [atOrder,Complex.add_im,Complex.mul_I_im,Complex.ofReal_re]
  rfl

theorem atOrder_re (s t c : ℝ) (f : ℝ → ℂ) (n : ℕ) (K : Finset Site) :
    (atOrder e s t c u f n K).re = (dyson e s t c u f K).re := by
  rw [atOrder,Complex.add_re,Complex.mul_I_re,Complex.ofReal_im,neg_zero,add_zero]

theorem atOrder_eq (h : Bump s t f) (hr : ∀ r, conj (f r) = f r)
    (hc : c ≠ 0) (n : ℕ) (K : Finset Site) :
    atOrder e s t c u f n K = -∑ g ∈ cutoff e K, remainder e s t c f n g := by
  rw [atOrder,dyson_eq e u h hr hc,total,Complex.ofReal_sum,Finset.sum_mul]
  have he (g : Ordered e) : ((subtraction s t c f g.val n).im:ℂ) * Complex.I =
      subtraction s t c f g.val n := by
    have hh := Complex.re_add_im (subtraction s t c f g.val n)
    rwa [subtraction_re h hc,Complex.ofReal_zero,zero_add] at hh
  simp only [he,remainder,Finset.sum_sub_distrib]
  ring

theorem summable_long (h : Bump s t f) (hc : c ≠ 0) (n : ℕ) (hn : 7 ≤ n) :
    Summable (fun g => ‖remainder e s t c f n g‖) := by
  obtain ⟨D,hD,hv⟩ := V_bound
  obtain ⟨C,hC,hb⟩ := term_estimate e h hc n
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    _ ((Shell.upper e).mul_left (4*hubble c^6*D^2*C))
  intro g
  have k := (frequencies g.val).positive
  have p := prod_pos (frequencies g.val)
  apply (hb g.val).trans
  calc
    _ ≤ density c g.val * (C / (frequencies g.val).sum^8) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hC (pow_pos k 8)
        (pow_le_pow_right₀ (sum_ge_one _) (by omega))) (density_nonneg _ _)
    _ ≤ 4 * hubble c^6 * (D * (frequencies g.val).sum^2)^2 / (frequencies g.val).prod *
        (C / (frequencies g.val).sum^8) := by rw [density_eq]; gcongr; exact hv _
    _ = _ := by field_simp

theorem order_limit (h : Bump s t f) (hr : ∀ r, conj (f r) = f r)
    (hc : c ≠ 0) {n : ℕ} (hs : Summable (remainder e s t c f n)) :
    Tendsto (atOrder e s t c u f n) atTop (𝓝 (-(∑' g, remainder e s t c f n g))) := by
  simp_rw [show atOrder e s t c u f n = fun K => -∑ g ∈ cutoff e K, remainder e s t c f n g
    from funext (atOrder_eq e u h hr hc n)]
  exact (hs.hasSum.comp (cutoff_tendsto e)).neg

/-- The finite second-order Wick matrix elements converge after the first `n`
local phase subtractions exactly when `n ≥ 7`. -/
theorem sharp (h : Bump s t f) (hr : ∀ r, conj (f r) = f r)
    (hc : c ≠ 0) (ha : Active s t f) (n : ℕ) :
    (∃ z : ℂ, Tendsto (atOrder e s t c u f n) atTop (𝓝 z)) ↔ 7 ≤ n := by
  constructor
  · rintro ⟨z,hz⟩
    by_contra! hn
    have he := (Complex.continuous_im.tendsto _).comp hz
    simp only [Function.comp_def,atOrder_im] at he
    exact not_tendsto_nhds_of_tendsto_atTop (short_diverges e u h hr hc ha n hn) z.im he
  · intro hn
    exact ⟨_,order_limit e u h hr hc (summable_long e h hc n hn).of_norm⟩

theorem summable_iff (h : Bump s t f) (hr : ∀ r, conj (f r) = f r)
    (hc : c ≠ 0) (ha : Active s t f) (n : ℕ) :
    Summable (remainder e s t c f n) ↔ 7 ≤ n := by
  constructor
  · intro hs
    exact (sharp e 0 h hr hc ha n).mp ⟨_,order_limit e 0 h hr hc hs⟩
  · intro hn
    exact (summable_long e h hc n hn).of_norm

#print axioms atOrder_eq
#print axioms summable_long
#print axioms sharp
#print axioms summable_iff
end ADM.Quantum.HJ.TensorCubic.Loop
