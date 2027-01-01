import HJWaveFunction

/-! # Failure of second-variation convergence at every nonzero coupling

The leading phase is a nowhere-zero smooth factor. The actual
coefficient functions have the same high-mode obstruction as their
phase. This does not rule out pointwise or distributional summation.
-/
noncomputable section
namespace ADM.Quantum.HJ
open TorusSpace Wheeler Gradient Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 850000

namespace Mode
variable {k : ℕ} (m : Mode k) (c : ℝ) (hc : c ≠ 0)

include hc in
theorem state_jet (n : ℕ) :
    Jet (state c (n+1)) m.v m.test 0 (Complex.I * (modeCoeff c k n:ℂ)) :=
  factor_jet c (m.wave_jet c hc (n+1))

include hc in
theorem state_second (n : ℕ) :
    secondAt (state c (n+1)) m.v m.test = Complex.I * (modeCoeff c k n:ℂ) :=
  (m.state_jet c hc n).second_value

include hc in
theorem high_wave (hk : 0 < k) (r : ℝ) (hr : r ≠ 0) (h : 2 ≤ |r| * ratio c k) :
    ¬ Tendsto (fun n : ℕ =>
      (r:ℂ)^(n+1) * secondAt (state c (n+1)) m.v m.test) atTop (𝓝 0) := by
  intro e
  have him := (Complex.continuous_im.tendsto _).comp e
  apply above c k hc hk r hr h
  simpa only [Function.comp_def, m.state_second c hc, ← Complex.ofReal_pow,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_im, Complex.I_re,
    zero_mul, mul_zero, one_mul, add_zero, zero_add, Complex.zero_im] using him

include hc in
theorem low_wave (r : ℝ) (hr : |r| * ratio c k < 1) :
    Summable (fun n : ℕ => (r:ℂ)^(n+1) * secondAt (state c (n+1)) m.v m.test) := by
  have h := (m.low c hc r hr).mapL Complex.ofRealCLM
  convert h.mul_left Complex.I using 1
  funext n
  simp only [m.state_second c hc, m.measured c hc, Complex.ofRealCLM_apply,
    Complex.ofReal_mul, Complex.ofReal_pow]
  ring

end Mode

theorem quantum_no_radius (c : ℝ) (hc : c ≠ 0) (r : ℝ) (hr : r ≠ 0) :
    ∃ v w : Fields J, ¬ Summable (fun n : ℕ =>
      (r:ℂ)^(n+1) * secondAt (state c (n+1)) v w) := by
  obtain ⟨k,hk,h⟩ := high c hc r hr
  let m := scalarMode k hk
  exact ⟨m.v,m.test,fun hs => m.high_wave c hc hk r hr h hs.tendsto_atTop_zero⟩

/-- Every finite truncation of the actual wave omits a nonzero term. -/
theorem all_terms (c : ℝ) (hc : c ≠ 0) (n : ℕ) : state c n ≠ 0 := by
  cases n with
  | zero =>
    intro h
    exact factor_ne c background ((state_zero c background).symm.trans (congrFun h _))
  | succ n =>
    intro h
    let m := scalarMode 1 Nat.one_pos
    have e := m.state_second c hc n
    rw [h, show secondAt 0 m.v m.test = 0 from (Jet.const 0 m.v m.test).second_value] at e
    exact mul_ne_zero Complex.I_ne_zero
      (Complex.ofReal_ne_zero.mpr (modeCoeff_ne c 1 hc Nat.one_pos n)) e.symm

#print axioms Mode.state_jet
#print axioms Mode.state_second
#print axioms Mode.high_wave
#print axioms Mode.low_wave
#print axioms quantum_no_radius
#print axioms all_terms
end ADM.Quantum.HJ
