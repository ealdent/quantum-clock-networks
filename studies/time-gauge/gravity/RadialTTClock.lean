import RadialTTComplex

/-! # The regular Euclidean end selects the Lorentzian Gaussian at each scale -/
noncomputable section
namespace ADM.Quantum.HJ.RadialTT
open Filter Set
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 950000

variable {k r a b : ℝ}

open Flow Riccati
variable {c : ℝ} {F : ℂ → ℂ}

def point (c a : ℝ) : ℂ := Complex.I / ((hubble c:ℂ)*a)

def transfer (c a : ℝ) (F : ℂ → ℂ) : ℂ :=
  normal F (point c a) / (2*(hubble c:ℂ)^2)

theorem rate_ne (hc : c ≠ 0) : (hubble c:ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (div_ne_zero (neg_ne_zero.mpr hc) (by norm_num))

theorem point_ne (hc : c ≠ 0) (ha : 0 < a) : point c a ≠ 0 :=
  div_ne_zero Complex.I_ne_zero (mul_ne_zero (rate_ne hc) (Complex.ofReal_ne_zero.mpr ha.ne'))

theorem regular_point (c a k : ℝ) : 1 + (k:ℂ) * point c a ≠ 0 := by
  intro h
  have e := congrArg Complex.re h
  simp only [point,← Complex.ofReal_mul,Complex.add_re,Complex.one_re,Complex.mul_re,
    Complex.ofReal_im,Complex.div_ofReal_re,Complex.I_re,zero_div,mul_zero,zero_mul,
    sub_zero,add_zero,Complex.zero_re] at e
  exact one_ne_zero e

theorem selected (hc : c ≠ 0) (ha : 0 < a) (k : ℝ) :
    transfer c a (profile k) = Complex.I * modeWidth c a k (datum c) := by
  have h := reference_relation c a k hc ha
  push_cast at h
  have hn := rate_ne hc
  have hu := Complex.ofReal_ne_zero.mpr ha.ne'
  have e := regular_point c a k
  rw [transfer,response k (point_ne hc ha) e]
  rw [div_eq_iff (mul_ne_zero (by norm_num : (2:ℂ) ≠ 0) (pow_ne_zero 2 hn)),
    div_eq_iff (mul_ne_zero (point_ne hc ha) e),point]
  field_simp
  ring_nf
  rw [show Complex.I^3 = Complex.I^2*Complex.I by ring,Complex.I_sq]
  linear_combination h

theorem selects_iff (hc : c ≠ 0) (ha : 0 < a) (hk : 0 < k) (e : Extension k F) (d : ℂ) :
    transfer c a F = Complex.I * modeWidth c a k d ↔ d = datum c := by
  have h := (modeWidth_pos hc ha hk (datum c)).mpr (damped hc)
  have t := (fit_iff (d := datum c) hc ha hk h).mp rfl
  rw [(extension_iff hk).mp e,selected hc ha k,mul_right_inj' Complex.I_ne_zero,
    eq_comm (a := modeWidth c a k (datum c)),fit_iff hc ha hk h,← t]

theorem clock (hc : c ≠ 0) (hk : 0 < k) (e : Extension k F) (t : ℝ) :
    transfer c (size c t) F = Complex.I * width c k (datum c) t ∧
    (∫ x : ℝ, ‖tensorWave c k (datum c) t x‖^2) = 1 ∧
    inferredTime k (spectrum c t k) (correlation c t k) = t :=
  ⟨(selects_iff hc (size_pos _ _) hk e _).mpr rfl,
    (born c k _ hc hk (damped hc) t).2.1,infer_time c t k hc hk⟩

#print axioms regular_point
#print axioms selected
#print axioms selects_iff
#print axioms clock

end ADM.Quantum.HJ.RadialTT
