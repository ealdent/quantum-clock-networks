import Radial

/-!
# Allowing the gravitational gradients to change

In this file the first order integrand per ds is N h - Ṅ l u with
h = h(r,k,φ,P,T,u,v,w) and l = l(r,k). This includes terms coupling the
radial gradient to matter. We use hᵥ = -lₖ u, as occurs when the initial
density h + (l u)̇ has no v dependence. Spatial derivatives of hᵤ, hᵥ,
h_w and h_P are kept separate to display the cancellations.
-/
noncomputable section
namespace Radial.Gradient

/-- Values, partial derivatives of h and l, and the four needed spatial derivatives. -/
structure Data where
  h : ℝ
  hr : ℝ
  hk : ℝ
  hf : ℝ
  hP : ℝ
  hT : ℝ
  hu : ℝ
  hv : ℝ
  hw : ℝ
  l : ℝ
  lr : ℝ
  lk : ℝ
  huDot : ℝ
  hvDot : ℝ
  hwDot : ℝ
  hPDot : ℝ

variable (d : Data) (j : Jet) (N M : Lapse) (S : Shift) (z : Variation)

def lDot : ℝ := d.lr * j.u + d.lk * j.v

/-- The initial density, prior to subtracting the total derivative. -/
def density : ℝ := d.h + lDot d j * j.u + d.l * j.u1

/-- Variation per original ds, with the original bare lapse fixed. -/
def vary : ℝ :=
  N.n * (z.b * d.h + d.hr * z.r + d.hk * z.k + d.hf * z.f +
    d.hP * (z.p - z.b * j.P) + d.hT * (z.t - z.b * j.T) +
    d.hu * (z.r1 - z.b * j.u) + d.hv * (z.k1 - z.b * j.v) +
    d.hw * (z.f1 - z.b * j.w)) -
  N.d * ((d.lr * z.r + d.lk * z.k) * j.u + d.l * (z.r1 - z.b * j.u))

def grad : Grad where
  r := N.n * (d.hr - d.huDot) + N.d * (lDot d j - d.lr * j.u - d.hu) + N.dd * d.l
  p := N.n * d.hP
  k := N.n * (d.hk - d.hvDot) - N.d * (d.lk * j.u + d.hv)
  b := N.n * (d.h - j.P * d.hP - j.T * d.hT - j.u * d.hu - j.v * d.hv - j.w * d.hw) +
    N.d * d.l * j.u
  f := N.n * (d.hf - d.hwDot) - N.d * d.hw
  t := N.n * d.hT

/-- Dot of (N hᵤ - Ṅ l) δr + N hᵥ δk + N h_w δφ. -/
def greenDot : ℝ :=
  (N.d * d.hu + N.n * d.huDot - N.dd * d.l - N.d * lDot d j) * z.r +
  (N.n * d.hu - N.d * d.l) * z.r1 +
  (N.d * d.hv + N.n * d.hvDot) * z.k + N.n * d.hv * z.k1 +
  (N.d * d.hw + N.n * d.hwDot) * z.f + N.n * d.hw * z.f1

theorem first_variation : vary d j N z = (grad d j N).pair z + greenDot d j N z := by
  simp only [vary, grad, Grad.pair, greenDot]
  ring

/-- Dot of N S (h - hᵤ u - hᵥ v - h_w w) + Ṅ l S u, with the
terms involving the derivatives of u, v and w already cancelled. -/
def hdDot : ℝ :=
  (N.d * S.s + N.n * S.d) * (d.h - d.hu * j.u - d.hv * j.v - d.hw * j.w) +
  N.n * S.s * (d.hr * j.u + d.hk * j.v + d.hf * j.w + d.hP * j.P1 +
    d.hT * j.T1 - d.huDot * j.u - d.hvDot * j.v - d.hwDot * j.w) +
  (N.dd * d.l + N.d * lDot d j) * S.s * j.u + N.d * d.l * (S.d * j.u + S.s * j.u1)

theorem normal_shift :
    pb (grad d j N) (gradD j S) = -(S.s * N.d) * density d j + hdDot d j N S := by
  simp only [pb, grad, gradD, density, hdDot, lDot]
  ring

/-- The coefficient in the normal bracket after adding the derivative
of l h_P (N Ṁ - M Ṅ). The derivative of the lapse-independent part of the
Euler derivative against r cancels identically, as does that against φ. -/
def coefficient : ℝ :=
  (d.lr * j.u + d.hu) * d.hP + d.l * (d.hPDot + (d.hk - d.hvDot) * j.u) +
  d.hw * d.hT

def current : ℝ := d.l * d.hP * wedge N M
def currentDot : ℝ :=
  (lDot d j * d.hP + d.l * d.hPDot) * wedge N M + d.l * d.hP * wedgeDot N M

theorem normal_normal (hv : d.hv = -d.lk * j.u) :
    pb (grad d j N) (grad d j M) + currentDot d j N M = wedge N M * coefficient d j := by
  simp only [pb, grad, coefficient, currentDot, wedge, wedgeDot, hv]
  ring

#print axioms first_variation
#print axioms normal_shift
#print axioms normal_normal

end Radial.Gradient
