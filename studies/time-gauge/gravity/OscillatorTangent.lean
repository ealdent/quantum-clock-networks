import OscillatorGaussian

/-! # Infinitesimal obstruction from bounded Weyl tests alone

The right derivative in squared amplitude tests the twisted characteristic
kernel on coefficients that sum to zero. No unbounded observable is assumed.
-/
noncomputable section
namespace ADM.Quantum.HalfFock.Oscillator
open TorusSpace Filter
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2100


def tilt (κ s : ℝ) (f g u v : R) : ℂ :=
  Complex.I * symp f g u v / 2 -
    s * (B (u-f) (u-f) + κ*B (v-g) (v-g)) / 2

theorem twisted_scale (κ s : ℝ) {x : ℝ} (hx : 0 ≤ x) (f g u v : R) :
    twisted κ s (Real.sqrt x • f) (Real.sqrt x • g) (Real.sqrt x • u) (Real.sqrt x • v) =
      Complex.exp ((x:ℂ) * tilt κ s f g u v) := by
  have he : (Real.sqrt x:ℂ)^2 = x := by exact_mod_cast Real.sq_sqrt hx
  simp only [twisted,chi,tilt,symp,←smul_sub,B_smul_left,B_smul,←Complex.exp_add]
  congr 1
  conv_rhs => rw [←he]
  ring

theorem right_positive {F : ℝ → ℂ} {D : ℂ} (h : HasDerivAt F D 0)
    (h0 : F 0 = 0) (hpos : ∀ x, 0 ≤ x → 0 ≤ (F x).re) : 0 ≤ D.re := by
  apply ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp
    h.tendsto_slope_zero_right)
  filter_upwards [self_mem_nhdsWithin] with x hx
  change 0 < x at hx
  change 0 ≤ (x⁻¹ • (F (0+x) - F 0)).re
  rw [zero_add,h0,sub_zero,Complex.smul_re,smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr hx.le) (hpos x hx.le)

theorem Positive.tangent {κ s : ℝ} (h : Positive κ s) {ι : Type} [Fintype ι]
    (f g : ι → R) (c : ι → ℂ) (hz : ∑ i, c i = 0) :
    0 ≤ (∑ i, ∑ j, conj (c i)*c j*tilt κ s (f i) (g i) (f j) (g j)).re := by
  let F (x : ℝ) := ∑ i, ∑ j, conj (c i)*c j*
    Complex.exp ((x:ℂ)*tilt κ s (f i) (g i) (f j) (g j))
  refine right_positive (F:=F) ?_ ?_ ?_
  · unfold F
    refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
    simpa only [Complex.ofReal_zero,zero_mul,one_mul,Complex.exp_zero,Complex.ofReal_one] using
      (((hasDerivAt_id' (0:ℝ)).ofReal_comp.mul_const
        (tilt κ s (f i) (g i) (f j) (g j))).cexp.const_mul (conj (c i)*c j))
  · simp only [F,Complex.ofReal_zero,zero_mul,Complex.exp_zero,mul_one,←Finset.mul_sum,
      hz,mul_zero,Finset.sum_const_zero]
  · intro x hx
    simp only [F,←twisted_scale κ s hx]
    exact h (fun i => Real.sqrt x • f i) (fun i => Real.sqrt x • g i) Finset.univ c

#print axioms Positive.tangent
end ADM.Quantum.HalfFock.Oscillator
