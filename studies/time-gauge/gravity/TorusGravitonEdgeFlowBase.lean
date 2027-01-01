import TorusGravitonBase

/-! # The real two-endpoint transfer and its projective coordinate -/

noncomputable section
namespace ADM.Quantum.Osgood.Pair.Edge
open Real (exp sin cos)
open scoped ComplexConjugate
set_option maxHeartbeats 1200000

variable {k q p r s : ℝ}

def angle (k x t : ℝ) := k * (exp (-x) - exp (-t))

def aa (k x t : ℝ) :=
  exp (x-t) * cos (angle k x t) + exp x * sin (angle k x t) / k

def bb (k x t : ℝ) :=
  exp (-x-t) * sin (angle k x t) + (exp (-t) - exp (-x)) * cos (angle k x t) / k +
    sin (angle k x t) / k^2

def cc (k x t : ℝ) := -(exp (x+t)) * sin (angle k x t)

def dd (k x t : ℝ) :=
  exp (t-x) * cos (angle k x t) - exp t * sin (angle k x t) / k

def ray (q p : ℝ) : ℂ :=
  ((q : ℂ) + Complex.I * p) / ((q : ℂ) - Complex.I * p)

def phase (k x t q p : ℝ) :=
  ray (aa k x t * q + bb k x t * p) (cc k x t * q + dd k x t * p)

theorem det (hk : k ≠ 0) (x t : ℝ) :
    aa k x t * dd k x t - bb k x t * cc k x t = 1 := by
  unfold aa bb cc dd
  rw [Real.exp_sub, Real.exp_sub, Real.exp_sub, Real.exp_add, Real.exp_neg, Real.exp_neg]
  calc
    _ = sin (angle k x t)^2 + cos (angle k x t)^2 := by
      field_simp
      ring
    _ = 1 := Real.sin_sq_add_cos_sq _

theorem transfer_ne (hk : k ≠ 0) (x t : ℝ) (hp : q ≠ 0 ∨ p ≠ 0) :
    aa k x t * q + bb k x t * p ≠ 0 ∨ cc k x t * q + dd k x t * p ≠ 0 := by
  by_contra! h
  rcases hp with hq | hp
  · apply hq
    linear_combination dd k x t * h.1 - bb k x t * h.2 - q * det hk x t
  · apply hp
    linear_combination aa k x t * h.2 - cc k x t * h.1 - p * det hk x t

theorem ray_den_ne (hp : q ≠ 0 ∨ p ≠ 0) : (q : ℂ) - Complex.I * p ≠ 0 := by
  intro h
  rcases hp with hq | hp
  · exact hq (by simpa using congrArg Complex.re h)
  · exact hp (by simpa using congrArg Complex.im h)

theorem ray_eq_iff (hp : q ≠ 0 ∨ p ≠ 0) (hs : r ≠ 0 ∨ s ≠ 0) :
    ray q p = ray r s ↔ q * s = p * r := by
  rw [ray, ray, div_eq_div_iff (ray_den_ne hp) (ray_den_ne hs)]
  constructor
  · intro h
    have hi := congrArg Complex.im h
    simp [Complex.mul_im] at hi
    linarith
  · intro h
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> linarith

theorem ray_norm (hp : q ≠ 0 ∨ p ≠ 0) : ‖ray q p‖ = 1 := by
  have hc : (q : ℂ) + Complex.I * p = conj ((q : ℂ) - Complex.I * p) := by simp
  rw [ray, norm_div, hc, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr (ray_den_ne hp))]

theorem phase_norm (hk : k ≠ 0) (x t : ℝ) (hp : q ≠ 0 ∨ p ≠ 0) :
    ‖phase k x t q p‖ = 1 :=
  ray_norm (transfer_ne hk x t hp)

theorem phase_self (k x q p : ℝ) : phase k x x q p = ray q p := by
  simp [phase, aa, bb, cc, dd, angle]

#print axioms det
#print axioms transfer_ne
#print axioms ray_eq_iff
#print axioms phase_norm
#print axioms phase_self

end ADM.Quantum.Osgood.Pair.Edge
