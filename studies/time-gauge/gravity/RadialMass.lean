import RadialCalculus
import RadialClock

/-!
# Radial mass balance in two local labels

Away from a zero of cos(λk), the regular change of variables in
Radial.Polymer gives a classical Misner–Sharp mass. The expression,
its balance law and its response to the gauge generators are algebraically
regular even at that zero. A metric interpretation requires the regular
branch. All brackets here are classical.
-/
noncomputable section
namespace Radial.Mass
open Gradient Polymer Clock

variable (a : Param) (j : Jet) (N : Lapse) (S : Shift)

/-- m = r(1 + F - c r²u²)/2 in G=1 units. -/
def mass : ℝ := a.r * (1 + a.F - a.c * a.r ^ 2 * j.u ^ 2) / 2

/-- Total variation in the three arguments r,k,u. -/
def differential (dr dk du : ℝ) : ℝ :=
  (1 + a.F - 3 * a.c * a.r ^ 2 * j.u ^ 2) / 2 * dr +
  a.r * a.g * factor a j * dk - a.c * a.r ^ 3 * j.u * du

theorem mass_derivative {a : ℝ → Param} {j : ℝ → Jet} {x : ℝ} {z : Tangent}
    (hc : Curve a j x z) :
    HasDerivAt (fun y => mass (a y) (j y)) (differential (a x) (j x) z.r z.k z.u) x := by
  have h := (hc.par.c.fun_mul (hc.par.r.fun_pow 2)).fun_mul (hc.u.fun_pow 2)
  convert (hc.par.r.fun_mul ((hc.par.F.const_add 1).sub h)).div_const 2 using 1
  simp only [differential, factor, Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.sub_apply]
  ring

def spatial : ℝ := differential a j j.u j.v j.u1

/-- Variations obtained from the canonical gradients. The rate of u=ṙ
is the spatial derivative of δr with the variation of b subtracted. -/
def response : ℝ :=
  let d := data a 1 j
  let X := grad d j N
  let Y := gradD j S
  differential a j (X.p + Y.p) (X.b + Y.b)
    (N.d * d.hP + N.n * d.hPDot + S.d * j.u + S.s * j.u1 + j.u * (X.k + Y.k))

/-- Coefficients of δr and δφ in the on-shell mass variation. -/
def radial : ℝ := a.r ^ 2 * a.V + a.c * (j.T ^ 2 - a.r ^ 4 * j.w ^ 2) / 2
def scalar : ℝ := a.r * (a.c * a.r ^ 3 * j.u * j.w - a.g * j.T)

theorem balance (hr : a.r ≠ 0) :
    spatial a j =
      radial a j * j.u + scalar a j * j.w -
      a.r * j.u * H a 1 j + a.r * a.g * factor a j * momentum j := by
  simp only [spatial, differential, H, momentum, factor, radial, scalar]
  field_simp
  ring

theorem tangential :
    response a j N S = response a j N ⟨0,0⟩ + S.s * spatial a j := by
  simp only [response, differential, spatial, gradD]
  ring

/-- This identity retains both constraint terms, so no gauge or
constraint equation is required in its derivation. -/
theorem normal (hr : a.r ≠ 0) (hc : a.c ^ 2 + a.t * a.g ^ 2 = a.c) :
    response a j N ⟨0,0⟩ =
      radial a j * (rates a j N.n 0).1 + scalar a j * (rates a j N.n 0).2 -
      N.n * a.c * a.r ^ 3 * j.u * factor a j * momentum j := by
  simp only [response, differential, grad, gradD, data, rates, h, lDot, factor, Q, momentum,
    radial, scalar]
  field_simp
  linear_combination -(2 * N.n * a.r ^ 3 * j.u *
    (2 * (1 + a.t * a.r ^ 2 * j.u ^ 2) * (j.P * j.u + j.v + j.T * j.w) - j.T * j.w)) * hc

theorem on_shell (hr : a.r ≠ 0) (hc : a.c ^ 2 + a.t * a.g ^ 2 = a.c)
    (hD : momentum j = 0) (hH : H a 1 j = 0) :
    response a j N S =
      radial a j * (rates a j N.n S.s).1 + scalar a j * (rates a j N.n S.s).2 := by
  rw [tangential, normal _ _ _ hr hc, balance _ _ hr, hH, hD]
  simp only [rates]
  ring

/-- At fixed areal radius the mass change per unit scalar reading is
independent of the lapse and shift jets used to implement the change. -/
theorem fixed_radius (hr : a.r ≠ 0) (hc : a.c ^ 2 + a.t * a.g ^ 2 = a.c)
    (hD : momentum j = 0) (hH : H a 1 j = 0)
    (h : rates a j N.n S.s = (0,1)) : response a j N S = scalar a j := by
  rw [on_shell a j N S hr hc hD hH, h]
  simp

#print axioms mass_derivative
#print axioms balance
#print axioms normal
#print axioms on_shell
#print axioms fixed_radius

end Radial.Mass
