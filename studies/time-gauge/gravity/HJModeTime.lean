import HJOrbit
import HJFit
import HJGaussianDynamics

/-! # Transport of an arbitrary Riccati solution in the metric reading

At a positive mode number k and both signs of the volume branch, the
spatial scale determines z=k/(|H|a). The scalar Riccati equation is
equivalent to the complex Schrödinger width equation for the tensor
symbol. This calculation imposes no specific state selection.
-/
noncomputable section
namespace ADM.Quantum.HJ.Flow
open TorusSpace Wheeler Filter Riccati
open scoped Topology
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

variable (c k : ℝ) (d : ℂ)

def arg (t : ℝ) := modeArg c (size c t) k
def width (t : ℝ) := modeWidth c (size c t) k d

theorem arg_deriv (hc : c ≠ 0) (t : ℝ) :
    HasDerivAt (arg c k) (-hubble c * arg c k t) t := by
  have h := (hasDerivAt_const t (4*k)).div ((size_deriv c t).const_mul |c|)
    (mul_ne_zero (abs_ne_zero.mpr hc) (size_pos c t).ne')
  convert h using 1
  rw [arg, modeArg]
  have hp := (size_pos c t).ne'
  have hn := abs_ne_zero.mpr hc
  field_simp
  ring

theorem arg_relation (hc : c ≠ 0) (t : ℝ) :
    c^2 * size c t ^ 2 * arg c k t ^ 2 = 16 * k^2 := by
  have hp := (size_pos c t).ne'
  rw [arg, modeArg, div_pow, mul_pow |c|, sq_abs]
  field_simp
  ring

private theorem convert_rhs (a z K H : ℝ) (k : ℝ) (v w : ℂ)
    (ha : a ≠ 0) (hH : H = -K/4) (hz : K^2*a^2*z^2 = 16*k^2)
    (hy : 3*v-z*w=(z:ℂ)^2+v^2) :
    ((K * (3*a^2*(H*a))/8:ℝ):ℂ) * v +
      ((K*a^3/8:ℝ):ℂ) * ((-H*z:ℝ):ℂ) * w =
      Gaussian.rhs a k (((K*a^3/8:ℝ):ℂ) * v) := by
  subst H
  have e : (K:ℂ)^2*(a:ℂ)^2*(z:ℂ)^2 = 16*(k:ℂ)^2 := by exact_mod_cast hz
  have hp : (a:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  simp only [Gaussian.rhs, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow,
    Complex.ofReal_neg, Complex.ofReal_ofNat]
  rw [mul_pow _ v, show (k:ℂ)^2 = (K:ℂ)^2*(a:ℂ)^2*(z:ℂ)^2 / 16 by rw [e]; ring,
    show v^2 = 3*v-z*w-(z:ℂ)^2 by rw [hy]; ring]
  field_simp
  ring

theorem from_riccati (hc : c ≠ 0) (t : ℝ) {Y : ℝ → ℂ} (hY : SolvesAt Y (arg c k t)) :
    HasDerivAt (fun r => ((c * size c r ^ 3 / 8:ℝ):ℂ) * Y (arg c k r))
      (Gaussian.rhs (size c t) k (((c * size c t ^ 3 / 8:ℝ):ℂ) * Y (arg c k t))) t := by
  have h := ((((size_deriv c t).pow 3).const_mul c).div_const 8).ofReal_comp
  have e := h.mul (hY.1.hasDerivAt.scomp t (arg_deriv c k hc t))
  rw [← convert_rhs _ _ _ (hubble c) k _ _ (size_pos c t).ne' rfl
    (arg_relation c k hc t) hY.2]
  simp only [Complex.real_smul, Function.comp_def, ← mul_assoc] at e
  norm_num at e ⊢
  convert e using 1
  ring

theorem width_deriv (hc : c ≠ 0) (hd : d.im ≠ 0) (t : ℝ) :
    HasDerivAt (width c k d) (Gaussian.rhs (size c t) k (width c k d t)) t :=
  from_riccati c k hc t (riccati d (arg c k t) (nonreal_ne d _ hd))

theorem width_pos (hc : c ≠ 0) (hk : 0 < k) (hd : 0 < c * d.im) (t : ℝ) :
    0 < (width c k d t).im := (modeWidth_pos hc (size_pos c t) hk d).mpr hd

def tensorWave := Gaussian.psi (size c) (width c k d)

theorem evolves (hc : c ≠ 0) (hk : 0 < k) (hd : 0 < c * d.im) (t x : ℝ) :
    Complex.I * deriv (fun s => tensorWave c k d s x) t =
      -((size c t:ℂ)^3)⁻¹ * deriv (deriv (tensorWave c k d t)) x +
      (size c t:ℂ) * (k:ℂ)^2 * (x:ℂ)^2 * tensorWave c k d t x / 4 :=
  Gaussian.schrodinger (size c) (width c k d) k
    (continuous_iff_continuousAt.mpr fun r => (size_deriv c r).continuousAt)
    (size_pos c) (width_deriv c k d hc (right_ne_zero_of_mul hd.ne')) t x
    (width_pos c k d hc hk hd t)

#print axioms arg_deriv
#print axioms arg_relation
#print axioms from_riccati
#print axioms width_deriv
#print axioms width_pos
#print axioms evolves
end ADM.Quantum.HJ.Flow
