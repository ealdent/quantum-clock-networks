import HJTensorResponse
import HJTensorNorm
import HJModeAnalytic

/-! # Exact low-frequency sum and failure at high frequency in gravity

The test uses a transverse metric perturbation in both derivative
slots. Both polarizations survive the quotient by infinitesimal spatial
shifts. No scalar perturbation is needed.
-/
noncomputable section
namespace ADM.Quantum.HJ
open TorusSpace Wheeler Gradient Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 900000

variable (c : ℝ) (hc : c ≠ 0) (k : ℕ) (hk : 0 < k) (a b : ℝ) (h : a ≠ 0 ∨ b ≠ 0)

include hc hk h in
theorem gravity_wave (n : ℕ) :
    secondAt (state c (n+1)) (polarizedMode k a b) (polarizedMode k a b) =
      Complex.I * (modeCoeff c k n : ℂ) * ((((a^2+b^2)/2 : ℝ)):ℂ) := by
  let m := gravitational k hk a b h
  have e : region.calculus.pair m.p m.v = (a^2+b^2)/2 := by
    change pairing ((1/2:ℝ) • polarizedMode k a b) (polarizedMode k a b) = _
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, polarizedMode_pairing hk]
    ring
  exact (m.wave_test c hc m.v n).trans (by rw [e])

include hc hk h in
theorem gravity_high (r : ℝ) (hr : r ≠ 0) (hh : 2 ≤ |r| * ratio c k) :
    ¬ Tendsto (fun n : ℕ => (r:ℂ)^(n+1) *
      secondAt (state c (n+1)) (polarizedMode k a b) (polarizedMode k a b)) atTop (𝓝 0) := by
  let m := gravitational k hk a b h
  refine m.diverges c hc m.v ?_ hk r hr hh
  change pairing ((1/2:ℝ) • polarizedMode k a b) (polarizedMode k a b) ≠ 0
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
  exact mul_ne_zero (by norm_num) (polarizedMode_positive hk h).ne'

include hc in
theorem physical_modes (r : ℝ) (hr : r ≠ 0) :
    ∃ l : ℕ, 0 < l ∧ ∀ x y : ℝ, x ≠ 0 ∨ y ≠ 0 →
      (∀ X, polarizedMode l x y ≠ (tangent X).X background) ∧
      ¬ Summable (fun n : ℕ => (r:ℂ)^(n+1) *
        secondAt (state c (n+1)) (polarizedMode l x y) (polarizedMode l x y)) := by
  obtain ⟨l,hl,e⟩ := high c hc r hr
  exact ⟨l,hl,fun x y hxy => ⟨polarizedMode_not_shift hl hxy,
    fun hs => gravity_high c hc l hl x y hxy r hr e hs.tendsto_atTop_zero⟩⟩

include hc in
theorem dimensionless_term (r z : ℝ) (hz : z^2 = r * ratio c k) (n : ℕ) :
    r^(n+1) * modeCoeff c k n =
      (c / 4) * ((-1:ℝ)^n * magnitude n * z^(2*(n+1))) := by
  have e : c/4 * ratio c k = 4*(k:ℝ)^2/c := by
    unfold ratio
    field_simp
    ring
  rw [modeCoeff, ← e, pow_mul, hz, mul_pow, pow_succ r n, pow_succ (ratio c k) n,
    show -ratio c k = (-1)*ratio c k by ring, mul_pow]
  ring

include hc in
theorem mode_sum (r z : ℝ) (hz : z^2 = r * ratio c k) (hl : |z| < 1) :
    HasSum (fun n : ℕ => r^(n+1) * modeCoeff c k n)
      (c/4 * (z^2 * Real.cos z / (Real.cos z + z * Real.sin z))) := by
  exact ((Riccati.mode_closed hl).mul_left (c/4)).congr_fun fun n =>
    dimensionless_term c hc k r z hz n

include hc hk h in
theorem gravity_low (r z : ℝ) (hz : z^2 = r * ratio c k) (hl : |z| < 1) :
    HasSum (fun n : ℕ => (r:ℂ)^(n+1) *
      secondAt (state c (n+1)) (polarizedMode k a b) (polarizedMode k a b))
      (Complex.I * (((a^2+b^2)/2 : ℝ):ℂ) *
        ((c/4 * (z^2 * Real.cos z / (Real.cos z + z * Real.sin z)) : ℝ):ℂ)) := by
  have hsum := Complex.ofRealCLM.hasSum (mode_sum c hc k r z hz hl)
  refine (hsum.mul_left (Complex.I * (((a^2+b^2)/2 : ℝ):ℂ))).congr_fun fun n => ?_
  simp only [Complex.ofRealCLM_apply, Complex.ofReal_mul, Complex.ofReal_pow,
    gravity_wave c hc k hk a b h]
  ring

#print axioms gravity_wave
#print axioms gravity_high
#print axioms physical_modes
#print axioms mode_sum
#print axioms gravity_low
end ADM.Quantum.HJ
