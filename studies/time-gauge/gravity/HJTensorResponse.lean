import HJTensorShift
import HJObstruction

/-! # Testing the full wave on transverse metric perturbations

With the inverse kinetic metric included, each gravity polarization
has the same frequency recursion as the scalar. Its actual momentum
covector contains a factor 1/2.
-/
noncomputable section
namespace ADM.Quantum.HJ
open TorusSpace Wheeler Gradient Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 850000

def gravitational (k : ℕ) (hk : 0 < k) (a b : ℝ) (h : a ≠ 0 ∨ b ≠ 0) : Mode k where
  v := polarizedMode k a b
  p := (1/2:ℝ) • polarizedMode k a b
  nonzero := polarizedMode_ne_zero hk h
  kinetic := by rw [background, map_smul, kernel_polarizedMode]
  curvature_test := by
    rw [curvature, hessianAt_label, smul_smul, ← div_eq_mul_one_div]
    exact U_hess_polarized k a b

namespace Mode
variable {k : ℕ} (m : Mode k) (c : ℝ) (hc : c ≠ 0)

include hc in
theorem wave_test (w : Fields J) (n : ℕ) :
    secondAt (state c (n+1)) m.v w =
      Complex.I * (modeCoeff c k n : ℂ) * (region.calculus.pair m.p w : ℂ) :=
  (factor_jet c (m.all_tests c hc w (n+1))).second_value

include hc in
theorem diverges (w : Fields J) (hw : region.calculus.pair m.p w ≠ 0)
    (hk : 0 < k) (r : ℝ) (hr : r ≠ 0) (h : 2 ≤ |r| * ratio c k) :
    ¬ Tendsto (fun n : ℕ => (r:ℂ)^(n+1) * secondAt (state c (n+1)) m.v w)
      atTop (𝓝 0) := by
  intro e
  have hne := Complex.ofReal_ne_zero.mpr hw
  have hd := e.div_const (region.calculus.pair m.p w : ℂ)
  rw [zero_div] at hd
  apply m.high_wave c hc hk r hr h
  simp only [m.wave_test c hc, ← mul_assoc, mul_div_cancel_right₀ _ hne] at hd
  simp only [m.state_second c hc, ← mul_assoc]
  exact hd

end Mode

theorem tensor_correction (c : ℝ) (hc : c ≠ 0) (k : ℕ) (hk : 0 < k)
    (a b : ℝ) (h : a ≠ 0 ∨ b ≠ 0) (n : ℕ) :
    hessianAt background (correction c n) (polarizedMode k a b) =
      (modeCoeff c k n / 2) • polarizedMode k a b := by
  rw [div_eq_mul_one_div, ← smul_smul]
  exact (gravitational k hk a b h).eigenvalue c hc n

#print axioms gravitational
#print axioms Mode.wave_test
#print axioms Mode.diverges
#print axioms tensor_correction
end ADM.Quantum.HJ
