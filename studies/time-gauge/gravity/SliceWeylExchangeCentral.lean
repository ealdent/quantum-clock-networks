import SliceWeylExchangeOrdered

/-! # The central parameter and its phase for an arbitrary pair of real fields -/
noncomputable section
namespace ADM.Slice.Tidal.Fock.Pulse.Exchange
open scoped InnerProductSpace ComplexConjugate Topology
open Filter Set
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 2900
set_option maxHeartbeats 1000000

variable {a b : Mode → ℂ} {d : ℂ}
  (ha : Summable (fun k => ‖a k‖^2)) (h0 : ∀ i, a (0,i) = 0)
  (hb : Summable (fun k => ‖b k‖^2)) (g0 : ∀ i, b (0,i) = 0)


/-- The central parameter is the actual skew overlap, including its sign. -/
theorem scalar_eq
    (hc : radiation a ha h0 * radiation b hb g0 - radiation b hb g0 * radiation a ha h0 =
      d • (1 : Module.End ℂ Core)) :
    d = (∑' k, conj (a k) * b k) - conj (∑' k, conj (a k) * b k) := by
  have hh := DFunLike.congr_fun
    (hc.symm.trans (radiation_comm ha hb h0 g0 (skew_sum ha hb))) ground
  rw [LinearMap.smul_apply,LinearMap.smul_apply,Module.End.one_apply] at hh
  have hn : ground ≠ 0 := by
    intro h
    have h1 := ground_norm
    rw [h,map_zero,norm_zero] at h1
    exact zero_ne_one h1
  exact smul_left_injective ℂ hn hh

theorem scalar_re
    (hc : radiation a ha h0 * radiation b hb g0 - radiation b hb g0 * radiation a ha h0 =
      d • (1 : Module.End ℂ Core)) : d.re = 0 := by
  rw [scalar_eq ha h0 hb g0 hc]
  simp

theorem phase_parameter (r t : ℝ) :
    Complex.I * (r : ℂ) * (Complex.I * (t : ℂ)) * d = -(r:ℂ) * (t:ℂ) * d := by
  linear_combination (r:ℂ)*(t:ℂ)*d * Complex.I_mul_I

theorem imaginary_inverse (r : ℝ) :
    Complex.I * ((-r:ℝ):ℂ) = conj (Complex.I * (r:ℂ)) := by simp

/-- A nonzero imaginary central parameter admits an anticommuting pair
of pulses. Either scale can be prescribed to be nonzero. -/
theorem phase_minus_one (hd : d ≠ 0) (hRe : d.re = 0) {r : ℝ} (hr : r ≠ 0) :
    Complex.exp (-(r:ℂ) * ((-Real.pi/(r*d.im):ℝ):ℂ) * d) = -1 := by
  have hm : d.im ≠ 0 := fun hh => hd (Complex.ext hRe hh)
  have eq : d = (d.im : ℂ)*Complex.I := by
    apply Complex.ext <;> simp [hRe]
  have hc : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have hm' : (d.im:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm
  rw [Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_neg]
  conv_lhs => arg 1; rhs; rw [eq]
  rw [show -(r:ℂ) * (-(Real.pi:ℂ) / ((r:ℂ)*(d.im:ℂ))) * ((d.im:ℂ)*Complex.I) =
    Real.pi * Complex.I by field_simp,Complex.exp_pi_mul_I]

/-- The central phase is distinguishable at every sufficiently small
nonzero second amplitude for a fixed nonzero first amplitude. -/
theorem phase_near (hd : d ≠ 0) {r : ℝ} (hr : r ≠ 0) :
    ∀ᶠ t : ℝ in 𝓝[≠] 0, Complex.exp (-(r:ℂ) * (t:ℂ) * d) ≠ 1 := by
  have ho : HasDerivAt (fun t : ℝ => (t : ℂ)) (1:ℂ) (0:ℝ) := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := 0))
  have he := (ho.const_mul (-(r:ℂ))).mul_const d
  have h := he.cexp
  have hn : Complex.exp (-(r:ℂ) * (0:ℂ) * d) * (-(r:ℂ) * 1 * d) ≠ 0 :=
    mul_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero
      (mul_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hr)) one_ne_zero) hd)
  have ht := h.tendsto_nhdsNE hn
  simpa using ht.eventually self_mem_nhdsWithin

#print axioms scalar_eq
#print axioms phase_minus_one
#print axioms phase_near
end ADM.Slice.Tidal.Fock.Pulse.Exchange
