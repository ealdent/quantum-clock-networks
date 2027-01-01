import RadialGradient
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Sign test for a gradient-coupled periodic curvature model

We test both signs σ in the last term of arXiv:2106.07595v2, Eq. (36).
Use Eʳ = r², Eφ = b, p = -2r Kᵣ, k = Kφ, π = Pφ. The sign in the
displayed equation corresponds to σ = -1. We use its Eqs. (2)-(4) for
the canonical brackets and radial constraint. The quantifiers concern
this specific effective Hamiltonian, without a quantum representation.
-/
noncomputable section
namespace Radial.Polymer
open Gradient Real

/-- t=λ², F=sin²(λk)/λ², c=cos²(λk), g=sin(λk)cos(λk)/λ.
V and Vf are the potential and its derivative. v1 is the dot of v. -/
structure Param where
  r : ℝ
  t : ℝ
  F : ℝ
  c : ℝ
  g : ℝ
  V : ℝ
  Vf : ℝ
  v1 : ℝ

variable (a : Param) (σ : ℝ) (j : Jet) (N M : Lapse)

def factor : ℝ := 1 + a.t * a.r ^ 2 * j.u ^ 2
def beta : ℝ := a.c * factor a j

/-- The radial Hamiltonian in the paper's variables, per ds. Only
the sign of the last term is variable. -/
def H : ℝ :=
  -(1 + a.F) / (2 * a.r) + j.P * a.g * factor a j +
  a.c * (3 * a.r * j.u ^ 2 / 2 + a.r ^ 2 * j.u1 +
    j.T ^ 2 / (2 * a.r) + a.r ^ 3 * j.w ^ 2 / 2) +
  a.r * a.V + σ * a.t * a.g * a.r ^ 2 * j.u * j.T * j.w

def Q : ℝ := -a.r * j.u ^ 2 / 2 + j.T ^ 2 / (2 * a.r) + a.r ^ 3 * j.w ^ 2 / 2

/-- Subtract the spatial derivative of c r² u. Its dependence on k
generates a new term 2t g r² u v. -/
def h : ℝ :=
  -(1 + a.F) / (2 * a.r) + a.r * a.V + j.P * a.g * factor a j +
  a.c * Q a j + a.t * a.g * a.r ^ 2 * j.u * (2 * j.v + σ * j.T * j.w)

def data : Data where
  h := h a σ j
  hr := (1 + a.F) / (2 * a.r ^ 2) + a.V +
    2 * j.P * a.g * a.t * a.r * j.u ^ 2 +
    a.c * (-j.u ^ 2 / 2 - j.T ^ 2 / (2 * a.r ^ 2) + 3 * a.r ^ 2 * j.w ^ 2 / 2) +
    2 * a.t * a.g * a.r * j.u * (2 * j.v + σ * j.T * j.w)
  hk := -a.g / a.r + j.P * (2 * a.c - 1) * factor a j - 2 * a.t * a.g * Q a j +
    a.t * (2 * a.c - 1) * a.r ^ 2 * j.u * (2 * j.v + σ * j.T * j.w)
  hf := a.r * a.Vf
  hP := a.g * factor a j
  hT := a.c * j.T / a.r + σ * a.t * a.g * a.r ^ 2 * j.u * j.w
  hu := 2 * j.P * a.g * a.t * a.r ^ 2 * j.u - a.c * a.r * j.u +
    a.t * a.g * a.r ^ 2 * (2 * j.v + σ * j.T * j.w)
  hv := 2 * a.t * a.g * a.r ^ 2 * j.u
  hw := a.c * a.r ^ 3 * j.w + σ * a.t * a.g * a.r ^ 2 * j.u * j.T
  l := a.c * a.r ^ 2
  lr := 2 * a.c * a.r
  lk := -2 * a.t * a.g * a.r ^ 2
  huDot :=
    2 * a.t * ((j.P1 * a.g + j.P * (2 * a.c - 1) * j.v) * a.r ^ 2 * j.u +
      j.P * a.g * (2 * a.r * j.u ^ 2 + a.r ^ 2 * j.u1)) +
    2 * a.t * a.g * j.v * a.r * j.u - a.c * (j.u ^ 2 + a.r * j.u1) +
    a.t * (((2 * a.c - 1) * j.v * a.r ^ 2 + 2 * a.g * a.r * j.u) *
      (2 * j.v + σ * j.T * j.w) +
      a.g * a.r ^ 2 * (2 * a.v1 + σ * (j.T1 * j.w + j.T * j.w1)))
  hvDot := 2 * a.t * ((2 * a.c - 1) * j.v * a.r ^ 2 * j.u +
    a.g * (2 * a.r * j.u ^ 2 + a.r ^ 2 * j.u1))
  hwDot :=
    (-2 * a.t * a.g * j.v * a.r ^ 3 + 3 * a.c * a.r ^ 2 * j.u) * j.w +
    a.c * a.r ^ 3 * j.w1 +
    σ * a.t * (((2 * a.c - 1) * j.v * a.r ^ 2 + 2 * a.g * a.r * j.u) * j.u * j.T +
      a.g * a.r ^ 2 * (j.u1 * j.T + j.u * j.T1))
  hPDot := (2 * a.c - 1) * j.v * factor a j +
    2 * a.t * a.g * (a.r * j.u ^ 3 + a.r ^ 2 * j.u * j.u1)

theorem original : density (data a σ j) j = H a σ j := by
  simp only [density, data, lDot, h, H, Q]
  ring

theorem cancel : (data a σ j).hv = -(data a σ j).lk * j.u := by
  simp only [data]
  ring

theorem bracket :
    pb (grad (data a σ j) j N) (grad (data a σ j) j M) +
      currentDot (data a σ j) j N M =
    wedge N M * coefficient (data a σ j) j :=
  Gradient.normal_normal _ _ N M (cancel a σ j)

/-- The positive mixed term gives the full deformed shift off shell,
including all radial gradients. -/
theorem positive_coefficient (hr : a.r ≠ 0) (hc : a.c ^ 2 + a.t * a.g ^ 2 = a.c) :
    coefficient (data a 1 j) j = beta a j * a.r ^ 2 * momentum j := by
  simp only [coefficient, data, Q, beta, factor, momentum]
  field_simp
  linear_combination a.r * (2 * (1 + a.t * a.r ^ 2 * j.u ^ 2) * (j.P * j.u + j.v) +
    (1 + 2 * a.t * a.r ^ 2 * j.u ^ 2) * j.T * j.w) * hc

/-- Even at a stationary areal radius the mixed term contributes to the
variation. Evaluating the density alone there would miss the obstruction. -/
theorem stationary (hu : j.u = 0) (hc : a.c ^ 2 + a.t * a.g ^ 2 = a.c) :
    coefficient (data a σ j) j =
      beta a j * a.r ^ 2 * momentum j +
      (σ - 1) * a.t * a.g ^ 2 * a.r ^ 2 * j.T * j.w := by
  simp only [coefficient, data, beta, factor, momentum, hu, mul_zero, zero_mul, add_zero,
    zero_add, zero_pow (by decide : 2 ≠ 0)]
  field_simp
  linear_combination a.r ^ 2 * (2 * j.v + j.T * j.w) * hc

/-- An off-shell bracket with this β determines the sign uniquely
whenever the correction is active. -/
theorem sign_iff (hr : a.r ≠ 0) (hc : a.c ^ 2 + a.t * a.g ^ 2 = a.c)
    (ht : a.t ≠ 0) (hg : a.g ≠ 0) :
    (∀ y : Jet, coefficient (data a σ y) y = beta a y * a.r ^ 2 * momentum y) ↔ σ = 1 := by
  constructor
  · intro hσ
    let y : Jet := ⟨0,1,0,-1,1,0,0,0,0⟩
    have e := stationary a σ y rfl hc
    rw [hσ y] at e
    simpa [y, ht, hr, hg, sub_eq_zero] using e.symm
  · rintro rfl y
    exact positive_coefficient a y hr hc

def periodic (r ell k V Vf v1 : ℝ) : Param :=
  ⟨r, ell ^ 2, (Real.sin (ell * k) / ell) ^ 2, Real.cos (ell * k) ^ 2,
    Real.sin (ell * k) * Real.cos (ell * k) / ell, V, Vf, v1⟩

theorem trig_identity (r ell k V Vf v1 : ℝ) (hl : ell ≠ 0) :
    let y := periodic r ell k V Vf v1
    y.c ^ 2 + y.t * y.g ^ 2 = y.c := by
  simp only [periodic]
  field_simp
  linear_combination Real.cos (ell * k) ^ 2 * Real.sin_sq_add_cos_sq (ell * k)

/-- Apply Eq. (42) of the preprint to the scalar-coupled Einstein
density. With f=sin(ell k)/ell, d=f′ and e=f″, the new density b/d
changes the spatial derivative to d times the old one. In particular
the second derivative of r becomes d(e v u + d u₁). The normalization
here includes the prefactor d in Eq. (44), so the displayed expression
has a regular algebraic extension even where the transformation fails. -/
def scaledClassical (r V f d e : ℝ) : ℝ :=
  -(1 + f ^ 2) / (2 * r) + r * V + (d * j.P) * f +
  3 * r * (d * j.u) ^ 2 / 2 + r ^ 2 * d * (e * j.v * j.u + d * j.u1) +
  (d * j.T) ^ 2 / (2 * r) + r ^ 3 * (d * j.w) ^ 2 / 2

/-- The shift in Eq. (44) cancels the term proportional to v and
produces the positive mixed scalar coupling. -/
theorem recombination (r ell k V Vf v1 : ℝ) (hr : r ≠ 0) (he : ell ≠ 0) :
    let f := sin (ell * k) / ell
    let d := cos (ell * k)
    let e := -ell * sin (ell * k)
    scaledClassical j r V f d e - r ^ 2 * j.u * d * e * momentum j =
      H (periodic r ell k V Vf v1) 1 j := by
  simp only [scaledClassical, momentum, periodic, H, factor]
  field_simp
  ring

#print axioms recombination
#print axioms original
#print axioms bracket
#print axioms positive_coefficient
#print axioms stationary
#print axioms sign_iff
#print axioms trig_identity

end Radial.Polymer
