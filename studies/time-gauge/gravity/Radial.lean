import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Radial constraint algebra with a local scalar

On an oriented radial patch put G = 1, r = √Eˣ > 0, p = -r Kₓ = -2r Kᵣ,
k = Kφ and b = Eφ > 0. The canonical pairs are (r,p), (k,b), (φ,π).
A dot below means d/ds = (1/b) d/dx, with ds = b dx. The metric
is dx² b²/r² + r² dΩ². We keep the original lapse and shift fixed
under variation. Normalizing all densities by b is bookkeeping only.

This is variational calculus on spatial jets. No field equation, quantum
commutator, or vanishing boundary term is built into the brackets.
-/
noncomputable section
namespace Radial

/-- Value and three partial derivatives of a function of (r,k,φ), at a point. -/
structure Coeff where
  val : ℝ
  dr : ℝ
  dk : ℝ
  df : ℝ

/-- Gravity coefficients g,a, the matter kinetic, mixed and gradient coefficients
A,Z,B, and the areal radius. Coefficients may vary with all three scalars. -/
structure Model where
  r : ℝ
  g : Coeff
  a : Coeff
  A : Coeff
  Z : Coeff
  B : Coeff

/-- Normalized local data. P=p/b, T=π/b, u=ṙ, v=ḱ, w=φ̇. A suffix 1
denotes a dot. No derivative of v is needed in the calculation. -/
structure Jet where
  P : ℝ
  T : ℝ
  u : ℝ
  v : ℝ
  w : ℝ
  P1 : ℝ
  T1 : ℝ
  u1 : ℝ
  w1 : ℝ

/-- Lapse, first and second normalized spatial derivatives. -/
structure Lapse where
  n : ℝ
  d : ℝ
  dd : ℝ

/-- S=bU and its normalized derivative for the original shift U. -/
structure Shift where
  s : ℝ
  d : ℝ

/-- Components of a variation δr,δp/b,δk,δb/b,δφ,δπ/b and
the normalized spatial derivatives of δr,δk,δφ using the original b. -/
structure Variation where
  r : ℝ
  p : ℝ
  k : ℝ
  b : ℝ
  f : ℝ
  t : ℝ
  r1 : ℝ
  k1 : ℝ
  f1 : ℝ

/-- Euler derivatives in the same order as the canonical pairs.
The derivatives against scalars are divided by b. -/
structure Grad where
  r : ℝ
  p : ℝ
  k : ℝ
  b : ℝ
  f : ℝ
  t : ℝ

def Grad.pair (X : Grad) (z : Variation) : ℝ :=
  X.r * z.r + X.p * z.p + X.k * z.k + X.b * z.b + X.f * z.f + X.t * z.t

/-- Canonical Poisson bracket density per ds. -/
def pb (X Y : Grad) : ℝ :=
  X.r * Y.p - X.p * Y.r + X.k * Y.b - X.b * Y.k + X.f * Y.t - X.t * Y.f

variable (m : Model) (j : Jet) (N M : Lapse) (S U : Shift) (z : Variation)

def Coeff.dot (c : Coeff) (j : Jet) : ℝ := c.dr * j.u + c.dk * j.v + c.df * j.w
def Coeff.vary (c : Coeff) (z : Variation) : ℝ := c.dr * z.r + c.dk * z.k + c.df * z.f

/-- Quadratic scalar momentum and gradient term, or its coefficient derivative. -/
def quad (d : Coeff → ℝ) : ℝ :=
  d m.A * j.T ^ 2 + 2 * d m.Z * j.T * j.w + d m.B * j.w ^ 2

def velocity : ℝ := m.A.val * j.T + m.Z.val * j.w
def flux : ℝ := m.Z.val * j.T + m.B.val * j.w

def fluxDot : ℝ :=
  m.Z.dot j * j.T + m.Z.val * j.T1 + m.B.dot j * j.w + m.B.val * j.w1

/-- Diffeomorphism density per b², so D[U] is the integral of S·momentum over ds. -/
def momentum : ℝ := j.P * j.u + j.v + j.T * j.w

/-- Hamiltonian density per b, retaining the second spatial derivative
r (r u)̇ from the radial spin connection. -/
def hamiltonian : ℝ :=
  j.P * m.g.val + m.a.val + quad m j Coeff.val / 2 +
  m.r * j.u ^ 2 / 2 + m.r * (j.u ^ 2 + m.r * j.u1)

/-- After one integration by parts, the smeared density is N h₀ - Ṅ r² u. -/
def h₀ : ℝ := j.P * m.g.val + m.a.val + quad m j Coeff.val / 2 - m.r * j.u ^ 2 / 2

def h₀Dot : ℝ :=
  j.P1 * m.g.val + j.P * m.g.dot j + m.a.dot j +
  quad m j (fun c => c.dot j) / 2 + velocity m j * j.T1 + flux m j * j.w1 -
  j.u ^ 3 / 2 - m.r * j.u * j.u1

/-- Dot of the boundary term N r² u. -/
def boundaryDot : ℝ :=
  N.d * m.r ^ 2 * j.u + N.n * (2 * m.r * j.u ^ 2 + m.r ^ 2 * j.u1)

theorem first_order :
    N.n * hamiltonian m j =
    N.n * h₀ m j - N.d * m.r ^ 2 * j.u + boundaryDot m j N := by
  unfold hamiltonian h₀ boundaryDot
  ring

/-- Euler derivatives of the Hamiltonian. Their first-variation identity is below. -/
def gradH : Grad where
  r := N.n * (j.P * m.g.dr + m.a.dr + quad m j Coeff.dr / 2 +
    j.u ^ 2 / 2 + m.r * j.u1) + N.d * m.r * j.u + N.dd * m.r ^ 2
  p := N.n * m.g.val
  k := N.n * (j.P * m.g.dk + m.a.dk + quad m j Coeff.dk / 2)
  b := N.n * (m.a.val - quad m j Coeff.val / 2 + m.r * j.u ^ 2 / 2) +
    N.d * m.r ^ 2 * j.u
  f := N.n * (j.P * m.g.df + m.a.df + quad m j Coeff.df / 2 - fluxDot m j) -
    N.d * flux m j
  t := N.n * velocity m j

def gradD : Grad where
  r := -(S.d * j.P + S.s * j.P1)
  p := S.s * j.u
  k := -S.d
  b := S.s * j.v
  f := -(S.d * j.T + S.s * j.T1)
  t := S.s * j.w

/-- Direct variation of the first-order integrand, including changes of ds
and of all normalized derivatives, expressed per original ds. -/
def varyH : ℝ :=
  N.n * (z.p * m.g.val + j.P * m.g.vary z + z.b * m.a.val + m.a.vary z +
    quad m j (fun c => c.vary z) / 2 + velocity m j * z.t + flux m j * z.f1 -
    z.b * quad m j Coeff.val / 2 - z.r * j.u ^ 2 / 2 -
    m.r * j.u * z.r1 + z.b * m.r * j.u ^ 2 / 2) -
  N.d * (2 * m.r * z.r * j.u + m.r ^ 2 * z.r1 - z.b * m.r ^ 2 * j.u)

def varyD : ℝ :=
  S.s * (z.p * j.u + j.P * z.r1 + z.b * j.v + z.k1 + z.t * j.w + j.T * z.f1)

/-- Dot of -(N r u + Ṅ r²) δr + N flux δφ. -/
def greenHDot : ℝ :=
  -(N.d * m.r * j.u + N.n * (j.u ^ 2 + m.r * j.u1) +
    N.dd * m.r ^ 2 + N.d * 2 * m.r * j.u) * z.r -
  (N.n * m.r * j.u + N.d * m.r ^ 2) * z.r1 +
  (N.d * flux m j + N.n * fluxDot m j) * z.f + N.n * flux m j * z.f1

/-- Dot of S(P δr + δk + T δφ). -/
def greenDDot : ℝ :=
  S.d * (j.P * z.r + z.k + j.T * z.f) +
  S.s * (j.P1 * z.r + j.P * z.r1 + z.k1 + j.T1 * z.f + j.T * z.f1)

theorem first_variation_H :
    varyH m j N z = (gradH m j N).pair z + greenHDot m j N z := by
  simp only [varyH, gradH, Grad.pair, greenHDot, quad, Coeff.vary]
  ring

theorem first_variation_D :
    varyD j S z = (gradD j S).pair z + greenDDot j S z := by
  simp only [varyD, gradD, Grad.pair, greenDDot]
  ring

/-- The two spatial deformations close pointwise, with no improvement term. -/
theorem shift_shift :
    pb (gradD j S) (gradD j U) = (S.s * U.d - U.s * S.d) * momentum j := by
  simp only [pb, gradD, momentum]
  ring

/-- Boundary current for the mixed bracket. -/
def hdCurrent : ℝ :=
  N.n * S.s * h₀ m j + (N.n * m.r * j.u + N.d * m.r ^ 2) * S.s * j.u -
  N.n * flux m j * S.s * j.w

def hdDot : ℝ :=
  (N.d * S.s + N.n * S.d) * h₀ m j + N.n * S.s * h₀Dot m j +
  (N.d * m.r * j.u + N.n * (j.u ^ 2 + m.r * j.u1) +
   N.dd * m.r ^ 2 + N.d * 2 * m.r * j.u) * S.s * j.u +
  (N.n * m.r * j.u + N.d * m.r ^ 2) * (S.d * j.u + S.s * j.u1) -
  (N.d * flux m j + N.n * fluxDot m j) * S.s * j.w -
  N.n * flux m j * (S.d * j.w + S.s * j.w1)

/-- A radial shift differentiates the lapse, modulo the displayed current. -/
theorem normal_shift :
    pb (gradH m j N) (gradD j S) =
    -(S.s * N.d) * hamiltonian m j + hdDot m j N S := by
  simp only [pb, gradH, gradD, hamiltonian, hdDot, h₀, h₀Dot, Coeff.dot, quad, flux, velocity]
  ring

def wedge : ℝ := N.n * M.d - M.n * N.d
def wedgeDot : ℝ := N.n * M.dd - M.n * N.dd

def hhCurrent : ℝ := m.r ^ 2 * m.g.val * wedge N M

def hhDot : ℝ :=
  (2 * m.r * j.u * m.g.val + m.r ^ 2 * m.g.dot j) * wedge N M +
  m.r ^ 2 * m.g.val * wedgeDot N M

/-- Exact deviation from a single deformed shift with coefficient β. -/
def defect (β : ℝ) : ℝ :=
  m.r ^ 2 * (m.g.dk - β) * (j.P * j.u + j.v) +
  j.u * (m.r * m.g.val + m.r ^ 2 * (m.g.dr + m.a.dk + quad m j Coeff.dk / 2)) +
  m.r ^ 2 * m.g.df * j.w + velocity m j * flux m j - β * m.r ^ 2 * j.T * j.w

/-- Two local time displacements produce a spatial displacement with coefficient
β qˣˣ, plus the exact possible obstruction and a total spatial derivative. -/
theorem normal_normal (β : ℝ) :
    pb (gradH m j N) (gradH m j M) =
    wedge N M * (β * m.r ^ 2 * momentum j + defect m j β) - hhDot m j N M := by
  simp only [pb, gradH, momentum, wedge, defect, hhDot, wedgeDot, Coeff.dot]
  ring

#print axioms first_order
#print axioms first_variation_H
#print axioms first_variation_D
#print axioms shift_shift
#print axioms normal_shift
#print axioms normal_normal

end Radial
