import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spherical vacuum gravity in 3+1 dimensions

K = Kuchař, gr-qc/9403003. V = Varadarajan, gr-qc/0011071.
Begin with the spherically reduced ADM Lagrangian, K (22). All radial data are
real. The proofs concern local densities and differentiable radial fields.
The global symplectic transformations and boundary conditions require separate
arguments. See Schwarzschild-notes.md for conventions and scope.
-/

noncomputable section

namespace Schwarzschild

/-- Values and radial derivatives at one sphere. L is Λ. P and Q are the
    original ADM momenta conjugate to Λ and R, respectively. -/
structure ADM where
  L : ℝ
  R : ℝ
  Lr : ℝ
  Rr : ℝ
  Rrr : ℝ
  P : ℝ
  Pr : ℝ
  Q : ℝ

namespace ADM

variable (q : ADM)

/-- Regular spatial metric. No condition on the Schwarzschild factor F. -/
def Regular : Prop := 0 < q.L ∧ 0 < q.R

/-- The spatial-curvature contribution to K (32). -/
def potential : ℝ :=
  q.R * q.Rrr / q.L - q.R * q.Rr * q.Lr / q.L ^ 2 +
    q.Rr ^ 2 / (2 * q.L) - q.L / 2

/-- K (32) and (33). -/
def H : ℝ := -q.Q * q.P / q.R + q.L * q.P ^ 2 / (2 * q.R ^ 2) + q.potential
def D : ℝ := q.Q * q.Rr - q.L * q.Pr

/-- K (22), evaluated on the velocities after subtracting the shift terms
    (Λ Nʳ)' and R' Nʳ. -/
def lagrangian (N vL vR : ℝ) : ℝ :=
  -(q.R * vL * vR + q.L * vR ^ 2 / 2) / N - N * q.potential

/-- Differentiate with respect to both velocities, K (23) and (24). -/
theorem momenta (N vL vR : ℝ) :
    HasDerivAt (fun t => q.lagrangian N t vR) (-q.R * vR / N) vL ∧
    HasDerivAt (fun t => q.lagrangian N vL t) (-(q.L * vR + q.R * vL) / N) vR := by
  constructor
  · refine ((((((hasDerivAt_id' vL).const_mul q.R).mul_const vR).add_const
        (q.L * vR ^ 2 / 2)).neg.div_const N).sub_const (N * q.potential)).congr_deriv ?_
    ring
  · refine (((((hasDerivAt_id' vR).const_mul (q.R * vL)).fun_add
        ((((hasDerivAt_id' vR).fun_pow 2).const_mul q.L).div_const 2)).neg.div_const N).sub_const
          (N * q.potential)).congr_deriv ?_
    ring

/-- Legendre transform before dropping the radial derivative (Λ P Nʳ)'.
    The shift S and its derivative Sr are independent local data. -/
theorem legendre (h : q.Regular) (N S Sr vL vR : ℝ) (hn : N ≠ 0)
    (hp : q.P = -q.R * vR / N) (hq : q.Q = -(q.L * vR + q.R * vL) / N) :
    q.P * (vL + q.Lr * S + q.L * Sr) + q.Q * (vR + q.Rr * S) -
      q.lagrangian N vL vR =
    N * q.H + S * q.D + ((q.Lr * q.P + q.L * q.Pr) * S + q.L * q.P * Sr) := by
  unfold H D lagrangian
  rw [hp, hq]
  field_simp [h.2.ne']
  ring

/-- Normalized spatial and momentum data and K (81), (82). -/
def x : ℝ := q.Rr / q.L
def y : ℝ := q.P / q.R
def F : ℝ := q.x ^ 2 - q.y ^ 2
def mass : ℝ := q.P ^ 2 / (2 * q.R) - q.R * q.Rr ^ 2 / (2 * q.L ^ 2) + q.R / 2

theorem mass_factor (h : q.Regular) : q.F = 1 - 2 * q.mass / q.R := by
  unfold F x y mass
  field_simp [h.1.ne', h.2.ne']
  ring

/-- Differential of the mass on a variation of (Λ,R,R',P). -/
def dMass (dL dR dRr dP : ℝ) : ℝ :=
  q.P * dP / q.R - q.P ^ 2 * dR / (2 * q.R ^ 2) -
  dR * q.Rr ^ 2 / (2 * q.L ^ 2) - q.R * q.Rr * dRr / q.L ^ 2 +
  q.R * q.Rr ^ 2 * dL / q.L ^ 3 + dR / 2

def massPrime : ℝ := q.dMass q.Lr q.Rr q.Rrr q.Pr

/-- K (114), including at F = 0. -/
theorem mass_identity (h : q.Regular) :
    q.massPrime = -(q.x * q.H + q.y * (q.D / q.L)) := by
  unfold massPrime dMass x y H D potential
  field_simp [h.1.ne', h.2.ne']
  ring

end ADM

/-- Radial fields. All derivatives below are derivatives of real functions. -/
structure Slice where
  L : ℝ → ℝ
  R : ℝ → ℝ
  P : ℝ → ℝ
  Q : ℝ → ℝ

namespace Slice

variable (s : Slice) (r : ℝ)

def jet : ADM :=
  ⟨s.L r, s.R r, deriv s.L r, deriv s.R r, deriv (deriv s.R) r,
    s.P r, deriv s.P r, s.Q r⟩

structure RegularAt : Prop where
  metric : (s.jet r).Regular
  dL : DifferentiableAt ℝ s.L r
  dR : DifferentiableAt ℝ s.R r
  ddR : DifferentiableAt ℝ (deriv s.R) r
  dP : DifferentiableAt ℝ s.P r

def mass (t : ℝ) := (s.jet t).mass

/-- Product and quotient rules connect the local expression to a derivative. -/
theorem mass_derivative (h : s.RegularAt r) :
    HasDerivAt s.mass (s.jet r).massPrime r := by
  have hl : s.L r ≠ 0 := h.metric.1.ne'
  have hr : s.R r ≠ 0 := h.metric.2.ne'
  refine ((((h.dP.hasDerivAt.fun_pow 2).fun_div (h.dR.hasDerivAt.const_mul 2)
    (by exact mul_ne_zero two_ne_zero hr)).fun_sub
    ((h.dR.hasDerivAt.fun_mul (h.ddR.hasDerivAt.fun_pow 2)).fun_div
      ((h.dL.hasDerivAt.fun_pow 2).const_mul 2)
      (by exact mul_ne_zero two_ne_zero (pow_ne_zero 2 hl)))).fun_add
        (h.dR.hasDerivAt.div_const 2)).congr_deriv ?_
  dsimp [ADM.massPrime, ADM.dMass, jet]
  field_simp
  ring

theorem mass_first_integral (h : s.RegularAt r) :
    HasDerivAt s.mass (-((s.jet r).x * (s.jet r).H +
      (s.jet r).y * ((s.jet r).D / (s.jet r).L))) r :=
  (s.mass_derivative r h).congr_deriv ((s.jet r).mass_identity h.metric)

/-- A solution on the entire line has one mass even across horizons. -/
theorem mass_constant (reg : ∀ t, s.RegularAt t)
    (vac : ∀ t, (s.jet t).H = 0 ∧ (s.jet t).D = 0) (a b : ℝ) :
    s.mass a = s.mass b := by
  apply is_const_of_deriv_eq_zero (fun t => (s.mass_derivative t (reg t)).differentiableAt) _ a b
  intro t
  rw [(s.mass_first_integral t (reg t)).deriv, (vac t).1, (vac t).2]
  ring

end Slice

namespace ADM

variable (q : ADM)

/-- K (80), (90), (145). The curvature-coordinate formulas involving 1/F
    are used only with a proof that F differs from zero. -/
def Tr : ℝ := -q.L * q.y / q.F
def PT : ℝ := -q.massPrime
def wedge : ℝ :=
  (q.Lr * q.P + q.L * q.Pr) * (q.R * q.Rr) -
    q.L * q.P * (q.Rr ^ 2 + q.R * q.Rrr)
def piR : ℝ :=
  q.Q - q.L * q.P / (2 * q.R) -
    (q.L * q.P / (2 * q.R) + q.wedge / (q.R * q.L ^ 2)) / q.F

/-- The numerator of the transformed radial momentum extends to F = 0. -/
def radialNumerator : ℝ := q.y * q.H + q.x * (q.D / q.L)

theorem time_momentum (h : q.Regular) : q.PT = q.x * q.H + q.y * (q.D / q.L) := by
  rw [PT, q.mass_identity h, neg_neg]

/-- Derive K (91) from the independent expression K (90). -/
theorem radial_momentum (h : q.Regular) (hf : q.F ≠ 0) :
    q.F * q.piR = q.radialNumerator := by
  unfold piR radialNumerator wedge H D potential x y
  field_simp [h.1.ne', h.2.ne']
  unfold F x y
  field_simp [h.1.ne', h.2.ne']
  ring

theorem Rr_eq (h : q.Regular) : q.Rr = q.L * q.x := by
  unfold x
  field_simp [h.1.ne']

/-- The tangent (T',R') and the oriented unit normal (x/F,-y) have
    squared norms Λ² and -1 and zero inner product for diag(-F,1/F).
    The normal followed by the tangent has determinant Λ. -/
theorem lorentz_frame (h : q.Regular) (hf : q.F ≠ 0) :
    (-q.F * q.Tr ^ 2 + q.Rr ^ 2 / q.F = q.L ^ 2) ∧
    (-q.F * (q.x / q.F) ^ 2 + (-q.y) ^ 2 / q.F = -1) ∧
    (-q.F * (q.x / q.F) * q.Tr + (-q.y) * q.Rr / q.F = 0) ∧
    (q.x / q.F * q.Rr - (-q.y) * q.Tr = q.L) := by
  rw [q.Rr_eq h, Tr]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;> unfold F <;> ring

/-- Invert the constraint map without dividing by R' or by P. -/
theorem projections (h : q.Regular) (hf : q.F ≠ 0) :
    q.H = q.x / q.F * q.PT - q.y * q.piR ∧
    q.D = q.Tr * q.PT + q.Rr * q.piR := by
  have e := q.radial_momentum h hf
  rw [radialNumerator] at e
  rw [q.time_momentum h, Tr, q.Rr_eq h]
  constructor
  · apply mul_left_cancel₀ hf
    rw [mul_sub, ← mul_assoc, mul_div_cancel₀ _ hf, mul_left_comm q.F q.y, e]
    unfold F
    ring
  · apply mul_left_cancel₀ hf
    rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hf, mul_left_comm q.F (q.L * q.x), e]
    unfold F
    field_simp [h.1.ne']
    ring

/-- The change of lapse and shift is a pointwise identity of densities. -/
theorem generator (h : q.Regular) (hf : q.F ≠ 0) (N S : ℝ) :
    N * q.H + S * q.D =
    (N * (q.x / q.F) + S * q.Tr) * q.PT + (-N * q.y + S * q.Rr) * q.piR := by
  rw [(q.projections h hf).1, (q.projections h hf).2]
  ring

/-- K (119)-(120). No exterior-region sign restriction on F. -/
theorem curvature_iff (h : q.Regular) (hf : q.F ≠ 0) :
    q.H = 0 ∧ q.D = 0 ↔ q.massPrime = 0 ∧ q.piR = 0 := by
  constructor
  · rintro ⟨hH, hD⟩
    refine ⟨by rw [q.mass_identity h, hH, hD]; ring, ?_⟩
    apply (mul_eq_zero.mp _).resolve_left hf
    rw [q.radial_momentum h hf, radialNumerator, hH, hD]
    ring
  · rintro ⟨hm, hp⟩
    rw [(q.projections h hf).1, (q.projections h hf).2, PT, hm, hp]
    constructor <;> ring

/-- K (80) has no finite solution at a non-bifurcate horizon. -/
theorem no_finite_Tr (h : q.Regular) (hf : q.F = 0) (hp : q.P ≠ 0) :
    ¬ ∃ t : ℝ, q.F * t = -q.L * q.y := by
  rintro ⟨t, ht⟩
  rw [hf, zero_mul] at ht
  exact mul_ne_zero (neg_ne_zero.mpr h.1.ne') (div_ne_zero hp h.2.ne') ht.symm

/-- Just clearing denominators loses a constraint. This regular jet has
    F = 0, M = 1/2 and both numerators zero, yet H = 1/2 and D = -1/2. -/
theorem horizon_loss : ∃ z : ADM, z.Regular ∧ z.F = 0 ∧ z.mass = 1 / 2 ∧
    z.massPrime = 0 ∧ z.radialNumerator = 0 ∧ z.H = 1 / 2 ∧ z.D = -(1 / 2) := by
  refine ⟨⟨1, 1, 0, 1, 0, 1, 1 / 2, 0⟩, ?_⟩
  norm_num [Regular, F, x, y, mass, massPrime, dMass, radialNumerator, H, D, potential]

end ADM

/-- V (27), (31), (35)-(37). The derivative entries are verified for
    actual fields in Slice.kruskal_derivatives below. -/
structure Kruskal where
  M : ℝ
  ρ : ℝ
  U : ℝ
  V : ℝ
  Ur : ℝ
  Vr : ℝ
  PU : ℝ
  PV : ℝ

namespace Kruskal

/-- Half the coefficient of the quadratic term in V (36). -/
def c (m ρ : ℝ) := ρ ^ 2 * Real.exp ρ / (4 * m ^ 2)

/-- The positive factor in the radial line element -Ω dU dV. -/
def omega (m ρ : ℝ) := 16 * m ^ 2 / (ρ * Real.exp ρ)

variable (k : Kruskal)

def D : ℝ := k.PU * k.Ur + k.PV * k.Vr
def LH : ℝ := k.PV * k.Vr - k.PU * k.Ur - 2 * c k.M k.ρ * k.PU * k.PV
def L₁ : ℝ := -k.Vr + c k.M k.ρ * k.PU
def L₂ : ℝ := k.Ur + c k.M k.ρ * k.PV

def Metric (L : ℝ) : Prop := L ^ 2 = omega k.M k.ρ * k.L₁ * k.L₂

/-- V (84), (85) without dividing by U, V or either momentum. -/
theorem null_split :
    k.LH - k.D = -2 * k.L₂ * k.PU ∧ k.LH + k.D = -2 * k.L₁ * k.PV := by
  unfold LH D L₁ L₂
  constructor <;> ring

theorem factors_ne {L : ℝ} (hl : L ≠ 0) (hg : k.Metric L) : k.L₁ ≠ 0 ∧ k.L₂ ≠ 0 := by
  have h : omega k.M k.ρ * k.L₁ * k.L₂ ≠ 0 := hg ▸ pow_ne_zero 2 hl
  exact ⟨right_ne_zero_of_mul (left_ne_zero_of_mul h), right_ne_zero_of_mul h⟩

/-- The equivalence holds also on either horizon and at their intersection. -/
theorem null_iff {L : ℝ} (hl : L ≠ 0) (hg : k.Metric L) :
    k.LH = 0 ∧ k.D = 0 ↔ k.PU = 0 ∧ k.PV = 0 := by
  constructor
  · rintro ⟨hH, hD⟩
    obtain ⟨ha, hb⟩ := k.factors_ne hl hg
    obtain ⟨hu, hv⟩ := k.null_split
    rw [hH, hD, sub_zero] at hu
    rw [hH, hD, add_zero] at hv
    exact ⟨(mul_eq_zero.mp hu.symm).resolve_left (mul_ne_zero (by norm_num) hb),
      (mul_eq_zero.mp hv.symm).resolve_left (mul_ne_zero (by norm_num) ha)⟩
  · rintro ⟨hu, hv⟩
    simp [LH, D, hu, hv]

/-- The off-shell generator keeps the quadratic term. -/
def generator (L N S p u : ℝ) : ℝ :=
  N / L * (u * k.Vr - p * k.Ur - 2 * c k.M k.ρ * p * u) +
    S * (p * k.Ur + u * k.Vr)

/-- At zero momenta the first variation is exactly the normal/tangential
    displacement paired with an arbitrary momentum variation (p,u).
    A change of Λ itself can be included by the product rule since LH = 0. -/
theorem generator_derivative (L N S p u : ℝ) :
    HasDerivAt (fun t => k.generator L N S (t * p) (t * u))
      ((S - N / L) * k.Ur * p + (S + N / L) * k.Vr * u) 0 := by
  have hp := (hasDerivAt_id' (0 : ℝ)).mul_const p
  have hu := (hasDerivAt_id' (0 : ℝ)).mul_const u
  refine (((((hu.mul_const k.Vr).fun_sub (hp.mul_const k.Ur)).fun_sub
    ((hp.const_mul (2 * c k.M k.ρ)).fun_mul hu)).const_mul (N / L)).fun_add
      (((hp.mul_const k.Ur).fun_add (hu.mul_const k.Vr)).const_mul S)).congr_deriv ?_
  ring

/-- On the constraint surface the radial tangent is spacelike and the
    oriented unit normal is (-U'/Λ,V'/Λ) for the metric -Ω dU dV. -/
theorem lorentz_frame {L : ℝ} (hl : L ≠ 0) (hg : k.Metric L)
    (vac : k.LH = 0 ∧ k.D = 0) :
    -omega k.M k.ρ * k.Ur * k.Vr = L ^ 2 ∧
    -omega k.M k.ρ * (-k.Ur / L) * (k.Vr / L) = -1 ∧
    -(omega k.M k.ρ / 2) * ((-k.Ur / L) * k.Vr + k.Ur * (k.Vr / L)) = 0 ∧
    k.Ur ≠ 0 ∧ k.Vr ≠ 0 := by
  obtain ⟨hu, hv⟩ := (k.null_iff hl hg).mp vac
  have ht : -omega k.M k.ρ * k.Ur * k.Vr = L ^ 2 := by
    rw [hg, L₁, L₂, hu, hv]
    ring
  have hn : -omega k.M k.ρ * k.Ur * k.Vr ≠ 0 := by rw [ht]; exact pow_ne_zero 2 hl
  refine ⟨ht, ?_, ?_, right_ne_zero_of_mul (left_ne_zero_of_mul hn), right_ne_zero_of_mul hn⟩
  · field_simp
    linear_combination -ht
  · ring

end Kruskal

namespace ADM

variable (q : ADM)

def rho := q.R / (2 * q.mass)

/-- Positive null scale factors. In V (69)-(77) they give
    Λ₁ = -Λ b/(4M), Λ₂ = -Λ a/(4M). Their ratio fixes the boost. -/
structure Scales (a b : ℝ) : Prop where
  regular : q.Regular
  mass_pos : 0 < q.mass
  a_pos : 0 < a
  b_pos : 0 < b
  product : a * b = q.rho * Real.exp q.rho

def PU (a : ℝ) := 2 * q.mass * (q.H - q.D / q.L) / a
def PV (b : ℝ) := 2 * q.mass * (q.H + q.D / q.L) / b

/-- Reconstruct the two null directions from the ADM data, V (69), (70),
    (84)-(87). Only M, Λ, R and the two positive scales are denominators. -/
def kruskal (a b : ℝ) : Kruskal where
  M := q.mass
  ρ := q.rho
  U := -a * (q.x - q.y)
  V := b * (q.x + q.y)
  Ur := -q.L * a / (4 * q.mass) - Kruskal.c q.mass q.rho * q.PV b
  Vr := q.L * b / (4 * q.mass) + Kruskal.c q.mass q.rho * q.PU a
  PU := q.PU a
  PV := q.PV b

variable {a b : ℝ}

theorem rho_factor (h : q.Regular) (hm : 0 < q.mass) :
    q.rho * q.F = q.rho - 1 := by
  rw [q.mass_factor h, rho]
  field_simp [h.2.ne']

theorem kruskal_radius (s : q.Scales a b) :
    -(q.kruskal a b).U * (q.kruskal a b).V = (q.rho - 1) * Real.exp q.rho := by
  calc
    _ = a * b * q.F := by dsimp [kruskal, F]; ring
    _ = _ := by rw [s.product, ← q.rho_factor s.regular s.mass_pos]; ring

theorem horizon_iff (s : q.Scales a b) :
    q.F = 0 ↔ (q.kruskal a b).U = 0 ∨ (q.kruskal a b).V = 0 := by
  rw [← mul_eq_zero]
  have e : (q.kruskal a b).U * (q.kruskal a b).V = -(a * b) * q.F := by
    dsimp [kruskal, F]
    ring
  rw [e, mul_eq_zero, or_iff_right (neg_ne_zero.mpr (mul_ne_zero s.a_pos.ne' s.b_pos.ne'))]

theorem null_factors (a b : ℝ) :
    (q.kruskal a b).L₁ = -q.L * b / (4 * q.mass) ∧
    (q.kruskal a b).L₂ = -q.L * a / (4 * q.mass) := by
  dsimp [Kruskal.L₁, Kruskal.L₂, kruskal]
  constructor <;> ring

theorem kruskal_metric (s : q.Scales a b) : (q.kruskal a b).Metric q.L := by
  rw [Kruskal.Metric, (q.null_factors a b).1, (q.null_factors a b).2]
  change q.L ^ 2 = Kruskal.omega q.mass q.rho * _ * _
  rw [Kruskal.omega, ← s.product]
  field_simp [s.a_pos.ne', s.b_pos.ne', s.mass_pos.ne']
  ring

/-- V (33)-(34) after multiplying out F. In particular V (38) has the
    right local mass derivative even at U = V = 0. -/
theorem scaled_momenta (s : q.Scales a b) :
    (q.kruskal a b).V * q.PV b - (q.kruskal a b).U * q.PU a = 4 * q.mass * q.PT ∧
    (q.kruskal a b).V * q.PV b + (q.kruskal a b).U * q.PU a =
      4 * q.mass * q.radialNumerator := by
  rw [q.time_momentum s.regular]
  dsimp [kruskal, PU, PV, radialNumerator]
  constructor <;> field_simp [s.a_pos.ne', s.b_pos.ne'] <;> ring

/-- Recover both ADM constraint densities, with the quadratic term included
    in the scalar constraint. No equation of motion is assumed. -/
theorem kruskal_projections (s : q.Scales a b) :
    (q.kruskal a b).LH = q.L * q.H ∧ (q.kruskal a b).D = q.D := by
  obtain ⟨hu, hv⟩ := (q.kruskal a b).null_split
  rw [(q.null_factors a b).2] at hu
  rw [(q.null_factors a b).1] at hv
  have u : -2 * (-q.L * a / (4 * q.mass)) * (q.kruskal a b).PU = q.L * q.H - q.D := by
    change -2 * _ * q.PU a = _
    unfold PU
    field_simp [s.regular.1.ne', s.mass_pos.ne', s.a_pos.ne']
    ring
  have v : -2 * (-q.L * b / (4 * q.mass)) * (q.kruskal a b).PV = q.L * q.H + q.D := by
    change -2 * _ * q.PV b = _
    unfold PV
    field_simp [s.regular.1.ne', s.mass_pos.ne', s.b_pos.ne']
    ring
  rw [u] at hu
  rw [v] at hv
  constructor <;> linarith only [hu, hv]

theorem kruskal_iff (s : q.Scales a b) :
    q.H = 0 ∧ q.D = 0 ↔ (q.kruskal a b).PU = 0 ∧ (q.kruskal a b).PV = 0 := by
  rw [← (q.kruskal a b).null_iff s.regular.1.ne' (q.kruskal_metric s),
    (q.kruskal_projections s).1, (q.kruskal_projections s).2, mul_eq_zero,
    or_iff_right s.regular.1.ne']

/-- Off the constraint surface the same lapse and shift multiply the same
    densities in the two charts. -/
theorem kruskal_generator (s : q.Scales a b) (N S : ℝ) :
    N * q.H + S * q.D = (q.kruskal a b).generator q.L N S (q.PU a) (q.PV b) := by
  change _ = N / q.L * (q.kruskal a b).LH + S * (q.kruskal a b).D
  rw [(q.kruskal_projections s).1, (q.kruskal_projections s).2, ← mul_assoc,
    div_mul_cancel₀ _ s.regular.1.ne']

end ADM

/-! ### Constructing radial Kruskal fields

The logarithmic derivatives of the scale factors below replace the singular
Killing time gradient. They use the sum and difference of the two ADM densities.
Their sum is the logarithmic derivative of ρ exp ρ. -/

namespace ADM

variable (q : ADM)

def dx := (q.Rrr * q.L - q.Rr * q.Lr) / q.L ^ 2
def dy := (q.Pr * q.R - q.P * q.Rr) / q.R ^ 2

def rateA :=
  (q.Q + q.L * (q.x - q.y) / 2 +
    q.rho * (q.x + q.y) * (q.L / 2 + (q.rho + 1) * (q.H + q.D / q.L))) / q.R

def rateB :=
  (-q.Q + q.L * (q.x + q.y) / 2 +
    q.rho * (q.x - q.y) * (q.L / 2 + (q.rho + 1) * (q.H - q.D / q.L))) / q.R

theorem rate_sum (h : q.Regular) :
    q.rateA + q.rateB =
      (1 + q.rho) * (q.L * q.x + 2 * q.rho * q.PT) / q.R := by
  rw [q.time_momentum h, rateA, rateB]
  ring

theorem null_slopes (h : q.Regular) :
    q.dx - q.dy = (q.H + q.D / q.L - q.Q * (q.x - q.y) +
      q.L * (1 - (q.x - q.y) ^ 2) / 2) / q.R ∧
    q.dx + q.dy = (q.H - q.D / q.L + q.Q * (q.x + q.y) +
      q.L * (1 - (q.x + q.y) ^ 2) / 2) / q.R := by
  unfold dx dy x y H D potential
  constructor <;> field_simp [h.1.ne', h.2.ne'] <;> ring

/-- The only cancellation used here is ρ (x - y)(x + y) = ρ - 1.
    It is valid without cancelling either (x - y) or (x + y). -/
theorem null_rates (h : q.Regular) (hm : 0 < q.mass) :
    q.rateA * (q.x - q.y) + (q.dx - q.dy) =
      (q.L * q.rho / 2 + q.rho ^ 2 * (q.H + q.D / q.L)) / q.R ∧
    q.rateB * (q.x + q.y) + (q.dx + q.dy) =
      (q.L * q.rho / 2 + q.rho ^ 2 * (q.H - q.D / q.L)) / q.R := by
  have e := q.rho_factor h hm
  unfold F at e
  rw [(q.null_slopes h).1, (q.null_slopes h).2, rateA, rateB]
  constructor
  · rw [div_mul_eq_mul_div, ← add_div]
    congr 1
    linear_combination (q.L / 2 + (q.rho + 1) * (q.H + q.D / q.L)) * e
  · rw [div_mul_eq_mul_div, ← add_div]
    congr 1
    linear_combination (q.L / 2 + (q.rho + 1) * (q.H - q.D / q.L)) * e

theorem null_gradient {a b : ℝ} (s : q.Scales a b) :
    (q.kruskal a b).Ur = -a * (q.rateA * (q.x - q.y) + (q.dx - q.dy)) ∧
    (q.kruskal a b).Vr = b * (q.rateB * (q.x + q.y) + (q.dx + q.dy)) := by
  have hc : q.rho ^ 2 * Real.exp q.rho = q.rho * (a * b) := by rw [s.product]; ring
  obtain ⟨hu, hv⟩ := q.null_rates s.regular s.mass_pos
  rw [hu, hv]
  dsimp only [kruskal, Kruskal.c, PU, PV]
  rw [hc, rho]
  constructor <;> field_simp [s.a_pos.ne', s.b_pos.ne', s.mass_pos.ne', s.regular.2.ne'] <;> ring

end ADM

namespace Slice

variable (s : Slice) (c r : ℝ)

/-- c fixes the boost at r = 0. We make no choice of clock at infinity. -/
def a := Real.exp (c + ∫ t in (0 : ℝ)..r, (s.jet t).rateA)
def b := (s.jet r).rho * Real.exp (s.jet r).rho / s.a c r
def chart := (s.jet r).kruskal (s.a c r) (s.b c r)

theorem scales (h : s.RegularAt r) (hm : 0 < s.mass r) :
    (s.jet r).Scales (s.a c r) (s.b c r) := by
  have ha : 0 < s.a c r := Real.exp_pos _
  have hr : 0 < (s.jet r).rho := div_pos h.metric.2 (mul_pos two_pos hm)
  exact ⟨h.metric, hm, ha, div_pos (mul_pos hr (Real.exp_pos _)) ha,
    mul_div_cancel₀ _ ha.ne'⟩

theorem a_derivative (hc : Continuous (fun t => (s.jet t).rateA)) :
    HasDerivAt (s.a c) (s.a c r * (s.jet r).rateA) r := by
  have hd := intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable 0 r) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  exact (hd.const_add c).exp

theorem rho_derivative (h : s.RegularAt r) (hm : 0 < s.mass r) :
    HasDerivAt (fun t => (s.jet t).rho)
      ((s.jet r).rho * ((s.jet r).L * (s.jet r).x +
        2 * (s.jet r).rho * (s.jet r).PT) / (s.jet r).R) r := by
  refine (h.dR.hasDerivAt.fun_div ((s.mass_derivative r h).const_mul 2)
    (mul_ne_zero two_ne_zero hm.ne')).congr_deriv ?_
  let q := s.jet r
  change (q.Rr * (2 * q.mass) - q.R * (2 * q.massPrime)) / (2 * q.mass) ^ 2 =
    q.rho * (q.L * q.x + 2 * q.rho * q.PT) / q.R
  rw [q.Rr_eq h.metric, ADM.rho, ADM.PT]
  have hM : q.mass ≠ 0 := hm.ne'
  have hR : q.R ≠ 0 := h.metric.2.ne'
  field_simp
  ring

theorem b_derivative (h : s.RegularAt r) (hm : 0 < s.mass r)
    (hc : Continuous (fun t => (s.jet t).rateA)) :
    HasDerivAt (s.b c) (s.b c r * (s.jet r).rateB) r := by
  have ha := (s.scales c r h hm).a_pos.ne'
  have hr := s.rho_derivative r h hm
  refine ((hr.fun_mul hr.exp).fun_div (s.a_derivative c r hc) ha).congr_deriv ?_
  have e := (s.jet r).rate_sum h.metric
  rw [show (s.jet r).rateB = (1 + (s.jet r).rho) *
    ((s.jet r).L * (s.jet r).x + 2 * (s.jet r).rho * (s.jet r).PT) /
    (s.jet r).R - (s.jet r).rateA by linarith only [e], b]
  field_simp [h.metric.2.ne']

/-- The radial Kruskal derivatives arise by differentiating the reconstructed
    coordinates. This includes the mass variation away from the constraints. -/
theorem kruskal_derivatives (h : s.RegularAt r) (hm : 0 < s.mass r)
    (hc : Continuous (fun t => (s.jet t).rateA)) :
    HasDerivAt (fun t => (s.chart c t).U) (s.chart c r).Ur r ∧
    HasDerivAt (fun t => (s.chart c t).V) (s.chart c r).Vr r := by
  have hx : HasDerivAt (fun t => (s.jet t).x) (s.jet r).dx r :=
    h.ddR.hasDerivAt.fun_div h.dL.hasDerivAt h.metric.1.ne'
  have hy : HasDerivAt (fun t => (s.jet t).y) (s.jet r).dy r :=
    h.dP.hasDerivAt.fun_div h.dR.hasDerivAt h.metric.2.ne'
  obtain ⟨hu, hv⟩ := (s.jet r).null_gradient (s.scales c r h hm)
  constructor
  · refine ((s.a_derivative c r hc).neg.fun_mul (hx.fun_sub hy)).congr_deriv ?_
    rw [chart, hu, Pi.neg_apply]
    ring
  · refine ((s.b_derivative c r h hm hc).fun_mul (hx.fun_add hy)).congr_deriv ?_
    rw [chart, hv]
    ring

/-- The scalar field (M²)' has the integrand in V (38). -/
theorem mass_square_derivative (h : s.RegularAt r) (hm : 0 < s.mass r) :
    HasDerivAt (fun t => s.mass t ^ 2)
      (((s.chart c r).U * (s.chart c r).PU - (s.chart c r).V * (s.chart c r).PV) / 2) r := by
  refine ((s.mass_derivative r h).fun_pow 2).congr_deriv ?_
  have e := ((s.jet r).scaled_momenta (s.scales c r h hm)).1
  unfold ADM.PT at e
  rw [chart, mass]
  dsimp only [ADM.kruskal] at e ⊢
  norm_num
  linear_combination e / 2

/-- One pointwise conclusion for a regular slice, including a nonzero
    derivative in each null direction at every on-shell horizon. -/
theorem vacuum_kruskal (h : s.RegularAt r) (hm : 0 < s.mass r)
    (hc : Continuous (fun t => (s.jet t).rateA)) :
    ((s.jet r).H = 0 ∧ (s.jet r).D = 0) ↔
    ((s.chart c r).PU = 0 ∧ (s.chart c r).PV = 0 ∧
      deriv (fun t => (s.chart c t).U) r < 0 ∧ 0 < deriv (fun t => (s.chart c t).V) r) := by
  have sc := s.scales c r h hm
  have e := (s.jet r).kruskal_iff sc
  obtain ⟨hu, hv⟩ := s.kruskal_derivatives c r h hm hc
  rw [hu.deriv, hv.deriv, chart, e]
  constructor
  · rintro ⟨hp, hq⟩
    refine ⟨hp, hq, ?_, ?_⟩
    · change -(s.jet r).L * s.a c r / (4 * (s.jet r).mass) -
        Kruskal.c _ _ * ((s.jet r).kruskal (s.a c r) (s.b c r)).PV < 0
      rw [hq, mul_zero, sub_zero, neg_mul, neg_div]
      exact neg_neg_of_pos (div_pos (mul_pos h.metric.1 sc.a_pos) (mul_pos (by norm_num) hm))
    · change 0 < (s.jet r).L * s.b c r / (4 * (s.jet r).mass) +
        Kruskal.c _ _ * ((s.jet r).kruskal (s.a c r) (s.b c r)).PU
      rw [hp, mul_zero, add_zero]
      exact div_pos (mul_pos h.metric.1 sc.b_pos) (mul_pos (by norm_num) hm)
  · exact fun hh => ⟨hh.1, hh.2.1⟩

end Slice

/-! ### Domain and overlap of the two charts -/

namespace ADM

variable (q : ADM) {a b : ℝ}

/-- R > 0 gives UV < 1 directly from V (31). -/
theorem inside_domain (s : q.Scales a b) :
    (q.kruskal a b).U * (q.kruskal a b).V < 1 := by
  have hp : 0 < q.rho := div_pos s.regular.2 (mul_pos two_pos s.mass_pos)
  have e := mul_lt_mul_of_pos_right (Real.add_one_lt_exp (neg_ne_zero.mpr hp.ne'))
    (Real.exp_pos q.rho)
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at e
  linarith only [e, q.kruskal_radius s]

/-- On the overlap with Kuchař's chart the derivative of log|V/U|
    contains the extra term from V (29), including off shell. -/
theorem time_overlap (s : q.Scales a b) (hf : q.F ≠ 0) :
    (q.kruskal a b).Vr / (q.kruskal a b).V - (q.kruskal a b).Ur / (q.kruskal a b).U =
      q.Tr / (2 * q.mass) - q.rho * q.piR / q.mass := by
  have he : (q.x + q.y) * (q.x - q.y) = q.F := by unfold F; ring
  have hxy := he.symm ▸ hf
  have hu : q.x - q.y ≠ 0 := right_ne_zero_of_mul hxy
  have hv : q.x + q.y ≠ 0 := left_ne_zero_of_mul hxy
  obtain ⟨h₁, h₂⟩ := q.null_gradient s
  obtain ⟨h₃, h₄⟩ := q.null_rates s.regular s.mass_pos
  have hp : q.piR = q.radialNumerator / q.F :=
    (eq_div_iff hf).mpr ((mul_comm _ q.F).trans (q.radial_momentum s.regular hf))
  rw [h₁, h₂, h₃, h₄, hp, Tr, radialNumerator, rho, ← he]
  dsimp only [kruskal]
  field_simp [s.a_pos.ne', s.b_pos.ne', s.mass_pos.ne', s.regular.2.ne']
  ring

end ADM

theorem Slice.scaled_time (s : Slice) (c r : ℝ)
    (h : s.RegularAt r) (hm : 0 < s.mass r) (hc : Continuous (fun t => (s.jet t).rateA))
    (hf : (s.jet r).F ≠ 0) :
    HasDerivAt (fun t => Real.log (s.chart c t).V - Real.log (s.chart c t).U)
      ((s.jet r).Tr / (2 * s.mass r) - (s.jet r).rho * (s.jet r).piR / s.mass r) r := by
  obtain ⟨hu, hv⟩ := s.kruskal_derivatives c r h hm hc
  have sc := s.scales c r h hm
  have hn : ¬ ((s.chart c r).U = 0 ∨ (s.chart c r).V = 0) :=
    mt ((s.jet r).horizon_iff sc).mpr hf
  exact ((hv.log (not_or.mp hn).2).fun_sub (hu.log (not_or.mp hn).1)).congr_deriv
    ((s.jet r).time_overlap sc hf)

/-! ### Curvature-coordinate Liouville identity -/

/-- Half the logarithm of the absolute ratio (u+v)/(u-v). Real.log on
    negative inputs is the logarithm of the absolute value. -/
def rapidity (u v : ℝ) := (Real.log (u + v) - Real.log (u - v)) / 2
def dRapidity (u v du dv : ℝ) := (u * dv - v * du) / (u ^ 2 - v ^ 2)

theorem rapidity_derivative {u v : ℝ → ℝ} {du dv t : ℝ}
    (hu : HasDerivAt u du t) (hv : HasDerivAt v dv t) (h : u t ^ 2 - v t ^ 2 ≠ 0) :
    HasDerivAt (fun s => rapidity (u s) (v s)) (dRapidity (u t) (v t) du dv) t := by
  rw [sq_sub_sq] at h
  refine ((((hu.fun_add hv).log (left_ne_zero_of_mul h)).fun_sub
    ((hu.fun_sub hv).log (right_ne_zero_of_mul h))).div_const 2).congr_deriv ?_
  rw [dRapidity, sq_sub_sq]
  field_simp [left_ne_zero_of_mul h, right_ne_zero_of_mul h]
  ring

/-- First variations of K (94)'s generating density v - u η and of its
    flux w η, with η the rapidity. -/
theorem generating_derivatives {u v w : ℝ → ℝ} {du dv dw t : ℝ}
    (hu : HasDerivAt u du t) (hv : HasDerivAt v dv t) (hw : HasDerivAt w dw t)
    (h : u t ^ 2 - v t ^ 2 ≠ 0) :
    HasDerivAt (fun s => v s - u s * rapidity (u s) (v s))
      (dv - (du * rapidity (u t) (v t) + u t * dRapidity (u t) (v t) du dv)) t ∧
    HasDerivAt (fun s => w s * rapidity (u s) (v s))
      (dw * rapidity (u t) (v t) + w t * dRapidity (u t) (v t) du dv) t := by
  have he := rapidity_derivative hu hv h
  exact ⟨hv.fun_sub (hu.fun_mul he), hw.fun_mul he⟩

namespace ADM

variable (q : ADM)

theorem rapidity_gap (h : q.Regular) :
    (q.R * q.Rr) ^ 2 - (q.L * q.P) ^ 2 = q.R ^ 2 * q.L ^ 2 * q.F := by
  unfold F x y
  field_simp [h.1.ne', h.2.ne']

/-- K (94), pointwise, with u = RR', v = ΛP and w = R δR. The two
    terms on the right are δ(v - u η) and (w η)'. Mixed variations use
    δ(R') = (δR)'. No assertion is made about endpoint contributions. -/
theorem local_liouville (h : q.Regular) (hf : q.F ≠ 0) (dL dR dRr dP : ℝ) :
    let u := q.R * q.Rr
    let v := q.L * q.P
    let du := dR * q.Rr + q.R * dRr
    let dv := dL * q.P + q.L * dP
    let ur := q.Rr ^ 2 + q.R * q.Rrr
    let vr := q.Lr * q.P + q.L * q.Pr
    q.P * dL + q.Q * dR - (-q.Tr) * q.dMass dL dR dRr dP - q.piR * dR =
      (dv - (du * rapidity u v + u * dRapidity u v du dv)) +
        (du * rapidity u v + q.R * dR * dRapidity u v ur vr) := by
  dsimp only [dRapidity, Tr, y, piR, dMass, wedge]
  rw [q.rapidity_gap h]
  field_simp [h.1.ne', h.2.ne']
  unfold F x y
  field_simp [h.1.ne', h.2.ne']
  ring

end ADM

/-! ### Regular Liouville identity in the null variables -/

/-- A smooth one-form on (R,M,x,y,z), evaluated on (dx,dy,dz).
    Here z = (log b - log a)/2. -/
def primitive (R M x y dx dy dz : ℝ) :=
  (R ^ 2 / 2 + R * M) * (x * dy - y * dx) - 2 * M ^ 2 * dz

/-- Variation of the evaluation of the one-form. The last three slots
    contain mixed derivatives. -/
def dPrimitive (R M x y dx dy dz vR vM vx vy mx my mz : ℝ) :=
  ((R + M) * vR + R * vM) * (x * dy - y * dx) +
    (R ^ 2 / 2 + R * M) * (vx * dy + x * my - vy * dx - y * mx) -
    (4 * M * vM * dz + 2 * M ^ 2 * mz)

theorem primitive_derivative {R M x y X Y Z : ℝ → ℝ} {vR vM vx vy mx my mz t : ℝ}
    (hr : HasDerivAt R vR t) (hm : HasDerivAt M vM t)
    (hx : HasDerivAt x vx t) (hy : HasDerivAt y vy t)
    (hX : HasDerivAt X mx t) (hY : HasDerivAt Y my t) (hZ : HasDerivAt Z mz t) :
    HasDerivAt (fun s => primitive (R s) (M s) (x s) (y s) (X s) (Y s) (Z s))
      (dPrimitive (R t) (M t) (x t) (y t) (X t) (Y t) (Z t) vR vM vx vy mx my mz) t := by
  refine (((((hr.fun_pow 2).div_const 2).fun_add (hr.fun_mul hm)).fun_mul
    ((hx.fun_mul hY).fun_sub (hy.fun_mul hX))).fun_sub
      (((hm.fun_pow 2).const_mul 2).fun_mul hZ)).congr_deriv ?_
  unfold dPrimitive
  ring

namespace ADM

variable (q : ADM)

/-- Use normalized independent variations vL,vR,vx,vy, inducing
    vP = y vR + R vy and vR' = x vL + Λ vx. -/
def varyM (vR vx vy : ℝ) := (1 - q.F) * vR / 2 - q.R * (q.x * vx - q.y * vy)
def varyScale (vR vM : ℝ) := (1 + q.rho) / 2 * (vR / q.R - vM / q.mass)
def boostPrime := (q.rateB - q.rateA) / 2

def varyU (a vR vx vy vz : ℝ) :=
  -a * (vx - vy + (q.x - q.y) * (q.varyScale vR (q.varyM vR vx vy) - vz))
def varyV (b vR vx vy vz : ℝ) :=
  b * (vx + vy + (q.x + q.y) * (q.varyScale vR (q.varyM vR vx vy) + vz))

theorem variation_mass (h : q.Regular) (vL vR vx vy : ℝ) :
    q.dMass vL vR (q.x * vL + q.L * vx) (q.y * vR + q.R * vy) = q.varyM vR vx vy := by
  unfold dMass varyM F x y
  field_simp [h.1.ne', h.2.ne']
  ring

theorem normalized_data (h : q.Regular) :
    q.H = q.R * q.dx - q.Q * q.y + q.L * (q.x ^ 2 + q.y ^ 2 - 1) / 2 ∧
    q.D / q.L = q.Q * q.x - q.L * q.x * q.y - q.R * q.dy ∧
    q.massPrime = q.varyM (q.L * q.x) q.dx q.dy ∧
    q.mass = q.R * (1 - q.F) / 2 := by
  unfold H D potential dx dy massPrime dMass varyM mass F x y
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp [h.1.ne', h.2.ne'] <;> ring

theorem boost_rate :
    q.boostPrime = -(q.Q + q.L * q.y * (q.rho - 1) / 2 +
      q.rho * (q.rho + 1) * q.radialNumerator) / q.R := by
  unfold boostPrime rateA rateB radialNumerator
  ring

/-- The boost variation is conjugate to the radial derivative of M². -/
theorem null_pairing {a b : ℝ} (s : q.Scales a b) (vR vx vy vz : ℝ) :
    q.PU a * q.varyU a vR vx vy vz + q.PV b * q.varyV b vR vx vy vz =
    4 * q.mass * ((q.D / q.L) * vx + q.H * vy +
      q.radialNumerator * q.varyScale vR (q.varyM vR vx vy) + q.PT * vz) := by
  rw [q.time_momentum s.regular, radialNumerator, PU, PV, varyU, varyV]
  field_simp [s.a_pos.ne', s.b_pos.ne']
  ring

theorem scale_terms (h : q.Regular) (hm : 0 < q.mass) (vR vM : ℝ) :
    4 * q.mass * (q.radialNumerator * q.varyScale vR vM - vM * q.boostPrime) =
    (2 - q.F) * q.radialNumerator * vR +
      (2 * (1 - q.F) * q.Q + q.L * q.y * q.F) * vM := by
  rw [q.boost_rate, varyScale, rho, q.mass_factor h]
  field_simp [h.2.ne']
  ring

/-- The antisymmetric variation of the polynomial part of the primitive. -/
theorem primitive_identity (h : q.Regular) (vR vx vy mx my mz : ℝ) :
    q.Q * vR - q.L * (q.y * vR + q.R * vy) -
    4 * q.mass * (q.D / q.L * vx + q.H * vy) -
    ((2 - q.F) * q.radialNumerator * vR +
      (2 * (1 - q.F) * q.Q + q.L * q.y * q.F) * q.varyM vR vx vy) =
    dPrimitive q.R q.mass q.x q.y q.dx q.dy 0 vR (q.varyM vR vx vy) vx vy mx my mz -
    dPrimitive q.R q.mass q.x q.y vx vy 0 q.Rr q.massPrime q.dx q.dy mx my mz := by
  obtain ⟨hh, hd, hp, hm⟩ := q.normalized_data h
  rw [radialNumerator, hh, hd, q.Rr_eq h, hp, hm]
  unfold dPrimitive varyM F
  ring

/-- A local Liouville identity for the regular Kruskal reconstruction.
    Old minus new canonical density is the variation of ΛP + primitive(∂r)
    minus the radial derivative of primitive(δ). The same mixed derivatives
    enter both evaluations. This statement has no inverse powers of F. -/
theorem null_liouville {a b : ℝ} (s : q.Scales a b) (vL vR vx vy vz mx my mz : ℝ) :
    q.P * vL + q.Q * vR -
      (q.PU a * q.varyU a vR vx vy vz + q.PV b * q.varyV b vR vx vy vz) =
    (q.P * vL + q.L * (q.y * vR + q.R * vy) +
      dPrimitive q.R q.mass q.x q.y q.dx q.dy q.boostPrime
        vR (q.varyM vR vx vy) vx vy mx my mz) -
    dPrimitive q.R q.mass q.x q.y vx vy vz q.Rr q.massPrime q.dx q.dy mx my mz := by
  rw [q.null_pairing s, PT]
  have e := q.primitive_identity s.regular vR vx vy mx my mz
  have f := q.scale_terms s.regular s.mass_pos vR (q.varyM vR vx vy)
  unfold dPrimitive at e ⊢
  linear_combination e - f

end ADM

/-! ### Variations of the null coordinates -/

/-- Logarithm of the common scale √(ρ exp ρ). -/
def logScale (R M : ℝ) := (Real.log (R / (2 * M)) + R / (2 * M)) / 2
def boost (a b : ℝ) := (Real.log b - Real.log a) / 2

namespace ADM

variable (q : ADM)

theorem scales_exp {a b : ℝ} (s : q.Scales a b) :
    Real.exp (logScale q.R q.mass - boost a b) = a ∧
    Real.exp (logScale q.R q.mass + boost a b) = b := by
  have hr : 0 < q.rho := div_pos s.regular.2 (mul_pos two_pos s.mass_pos)
  have e := congrArg Real.log s.product
  rw [Real.log_mul s.a_pos.ne' s.b_pos.ne', Real.log_mul hr.ne' (Real.exp_ne_zero _),
    Real.log_exp] at e
  change Real.exp ((Real.log q.rho + q.rho) / 2 - boost a b) = a ∧
    Real.exp ((Real.log q.rho + q.rho) / 2 + boost a b) = b
  rw [← e, boost]
  constructor
  · convert Real.exp_log s.a_pos using 2
    ring
  · convert Real.exp_log s.b_pos using 2
    ring

/-- The logarithmic scale variation follows from varying R and M. -/
theorem scale_derivative {a b : ℝ} (s : q.Scales a b)
    {R M : ℝ → ℝ} {t vR vM : ℝ} (hR : R t = q.R) (hM : M t = q.mass)
    (hr : HasDerivAt R vR t) (hm : HasDerivAt M vM t) :
    HasDerivAt (fun u => logScale (R u) (M u)) (q.varyScale vR vM) t := by
  have h₁ : M t ≠ 0 := hM.symm ▸ s.mass_pos.ne'
  have h₂ : R t ≠ 0 := hR.symm ▸ s.regular.2.ne'
  have hd := hr.fun_div (hm.const_mul 2) (mul_ne_zero two_ne_zero h₁)
  refine (((hd.log (div_ne_zero h₂ (mul_ne_zero two_ne_zero h₁))).fun_add hd).div_const 2).congr_deriv ?_
  rw [hR, hM, varyScale, rho]
  field_simp [s.mass_pos.ne', s.regular.2.ne']

/-- Derive the variations used in the regular Liouville formula from curves
    in the normalized data. Only the boost variation is left free. -/
theorem null_variations {a b : ℝ} (s : q.Scales a b)
    {R M x y z : ℝ → ℝ} {t vR vx vy vz : ℝ}
    (hR : R t = q.R) (hM : M t = q.mass) (hx : x t = q.x) (hy : y t = q.y)
    (hz : z t = boost a b) (dr : HasDerivAt R vR t)
    (dm : HasDerivAt M (q.varyM vR vx vy) t)
    (dx : HasDerivAt x vx t) (dy : HasDerivAt y vy t) (dz : HasDerivAt z vz t) :
    HasDerivAt (fun u => -Real.exp (logScale (R u) (M u) - z u) * (x u - y u))
      (q.varyU a vR vx vy vz) t ∧
    HasDerivAt (fun u => Real.exp (logScale (R u) (M u) + z u) * (x u + y u))
      (q.varyV b vR vx vy vz) t := by
  have hd := q.scale_derivative s hR hM dr dm
  obtain ⟨ha, hb⟩ := q.scales_exp s
  constructor
  · refine ((hd.fun_sub dz).exp.neg.fun_mul (dx.fun_sub dy)).congr_deriv ?_
    simp only [Pi.neg_apply, hR, hM, hx, hy, hz, ha, varyU]
    ring
  · refine ((hd.fun_add dz).exp.fun_mul (dx.fun_add dy)).congr_deriv ?_
    simp only [hR, hM, hx, hy, hz, hb, varyV]
    ring

end ADM

theorem Slice.boost_derivative (s : Slice) (c r : ℝ)
    (h : s.RegularAt r) (hm : 0 < s.mass r) (hc : Continuous (fun t => (s.jet t).rateA)) :
    HasDerivAt (fun t => boost (s.a c t) (s.b c t)) (s.jet r).boostPrime r := by
  have sc := s.scales c r h hm
  refine ((((s.b_derivative c r h hm hc).log sc.b_pos.ne').fun_sub
    ((s.a_derivative c r hc).log sc.a_pos.ne')).div_const 2).congr_deriv ?_
  rw [mul_div_cancel_left₀ _ sc.b_pos.ne', mul_div_cancel_left₀ _ sc.a_pos.ne']
  rfl

/-! ### Finite-interval boundary terms and the generator variation -/

/-- Normalized variation fields. For a two-parameter family their x,y,z
    derivatives are the mixed derivatives used by the local formula. -/
structure Variation where
  L : ℝ → ℝ
  R : ℝ → ℝ
  x : ℝ → ℝ
  y : ℝ → ℝ
  z : ℝ → ℝ

namespace Variation

variable (v : Variation) (s : Slice) (c r : ℝ)

/-- Endpoint one-form. -/
def flux :=
  let q := s.jet r
  primitive q.R q.mass q.x q.y (v.x r) (v.y r) (v.z r)

/-- Old minus new Liouville density minus the variation of the generating
    density. This is a local expression in the indicated fields. -/
def remainder :=
  let q := s.jet r
  let vp := q.y * v.R r + q.R * v.y r
  let vm := q.varyM (v.R r) (v.x r) (v.y r)
  let vu := q.varyU (s.a c r) (v.R r) (v.x r) (v.y r) (v.z r)
  let vv := q.varyV (s.b c r) (v.R r) (v.x r) (v.y r) (v.z r)
  q.P * v.L r + q.Q * v.R r -
    ((s.chart c r).PU * vu + (s.chart c r).PV * vv) -
    (q.P * v.L r + q.L * vp + dPrimitive q.R q.mass q.x q.y q.dx q.dy q.boostPrime
      (v.R r) vm (v.x r) (v.y r) (deriv v.x r) (deriv v.y r) (deriv v.z r))

theorem flux_derivative (h : s.RegularAt r) (hm : 0 < s.mass r)
    (hvx : DifferentiableAt ℝ v.x r) (hvy : DifferentiableAt ℝ v.y r)
    (hvz : DifferentiableAt ℝ v.z r) :
    HasDerivAt (fun t => -v.flux s t) (v.remainder s c r) r := by
  have hx : HasDerivAt (fun t => (s.jet t).x) (s.jet r).dx r :=
    h.ddR.hasDerivAt.fun_div h.dL.hasDerivAt h.metric.1.ne'
  have hy : HasDerivAt (fun t => (s.jet t).y) (s.jet r).dy r :=
    h.dP.hasDerivAt.fun_div h.dR.hasDerivAt h.metric.2.ne'
  have hr : HasDerivAt (fun t => (s.jet t).R) (s.jet r).Rr r := h.dR.hasDerivAt
  have hd := primitive_derivative hr (s.mass_derivative r h) hx hy
    hvx.hasDerivAt hvy.hasDerivAt hvz.hasDerivAt
  refine hd.fun_neg.congr_deriv ?_
  have e := (s.jet r).null_liouville (s.scales c r h hm) (v.L r) (v.R r) (v.x r)
    (v.y r) (v.z r) (deriv v.x r) (deriv v.y r) (deriv v.z r)
  dsimp only [remainder, Slice.chart, Slice.mass, ADM.kruskal]
  rw [e]
  ring

/-- A finite radial interval needs just the two endpoint terms, without a
    horizon excision. No limit at either spatial infinity is taken. -/
theorem finite_boundary (l u : ℝ)
    (h : ∀ t ∈ Set.uIcc l u, s.RegularAt t ∧ 0 < s.mass t ∧
      DifferentiableAt ℝ v.x t ∧ DifferentiableAt ℝ v.y t ∧ DifferentiableAt ℝ v.z t)
    (hi : IntervalIntegrable (v.remainder s c) MeasureTheory.volume l u) :
    (∫ t in l..u, v.remainder s c t) = v.flux s l - v.flux s u := by
  have hd : ∀ t ∈ Set.uIcc l u, HasDerivAt (fun t => -v.flux s t) (v.remainder s c t) t := by
    intro t ht
    obtain ⟨ha, hm, hx, hy, hz⟩ := h t ht
    exact v.flux_derivative s c t ha hm hx hy hz
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  ring

end Variation

/-- The full first variation at zero momentum also allows Λ, the quadratic
    coefficient, and the coordinate gradients to vary. -/
theorem generator_first_variation {L C u v p q : ℝ → ℝ} {t dL dC du dv dp dq : ℝ}
    (N S : ℝ) (hl : 0 < L t) (hp : p t = 0) (hq : q t = 0)
    (hL : HasDerivAt L dL t) (hC : HasDerivAt C dC t)
    (hu : HasDerivAt u du t) (hv : HasDerivAt v dv t)
    (hP : HasDerivAt p dp t) (hQ : HasDerivAt q dq t) :
    HasDerivAt (fun r => N / L r * (q r * v r - p r * u r - C r * p r * q r) +
      S * (p r * u r + q r * v r))
      ((S - N / L t) * u t * dp + (S + N / L t) * v t * dq) t := by
  have h₁ := hP.fun_mul hu
  have h₂ := hQ.fun_mul hv
  have h₃ := (hC.fun_mul hP).fun_mul hQ
  refine ((((hasDerivAt_const t N).fun_div hL hl.ne').fun_mul
    ((h₂.fun_sub h₁).fun_sub h₃)).fun_add ((h₁.fun_add h₂).const_mul S)).congr_deriv ?_
  rw [hp, hq]
  ring

/-! ### A vacuum slice crossing the future horizon -/

/-- A flat spatial slice with R = exp(2r), Λ = R', P = Q = exp(r).
    This chart covers the single-ended region R > 0, with 2M = 1. -/
def infall : Slice :=
  ⟨fun r => 2 * Real.exp r ^ 2, fun r => Real.exp r ^ 2, Real.exp, Real.exp⟩

namespace infall

def data (u : ℝ) : ADM := ⟨2 * u ^ 2, u ^ 2, 4 * u ^ 2, 2 * u ^ 2, 4 * u ^ 2, u, u, u⟩

theorem radius (r : ℝ) : HasDerivAt infall.R (2 * Real.exp r ^ 2) r := by
  refine ((Real.hasDerivAt_exp r).fun_pow 2).congr_deriv ?_
  ring

theorem radial (r : ℝ) : HasDerivAt infall.L (4 * Real.exp r ^ 2) r := by
  refine ((radius r).const_mul 2).congr_deriv ?_
  ring

theorem radius_prime : deriv infall.R = infall.L := funext fun r => (radius r).deriv

theorem jet_eq (r : ℝ) : infall.jet r = data (Real.exp r) := by
  unfold Slice.jet
  rw [radius_prime, (radial r).deriv, show deriv infall.P r = Real.exp r from
    (Real.hasDerivAt_exp r).deriv]
  rfl

theorem regular (r : ℝ) : infall.RegularAt r := by
  refine ⟨?_, (radial r).differentiableAt, (radius r).differentiableAt, ?_,
    (Real.hasDerivAt_exp r).differentiableAt⟩
  · rw [jet_eq]
    dsimp [ADM.Regular, data]
    constructor <;> positivity
  · rw [radius_prime]
    exact (radial r).differentiableAt

theorem vacuum (r : ℝ) :
    (infall.jet r).H = 0 ∧ (infall.jet r).D = 0 ∧ infall.mass r = 1 / 2 := by
  rw [Slice.mass, jet_eq]
  dsimp [ADM.H, ADM.potential, ADM.D, ADM.mass, data]
  refine ⟨?_, ?_, ?_⟩ <;> (try field_simp [Real.exp_ne_zero]) <;> ring

theorem rate_continuous : Continuous (fun t => (infall.jet t).rateA) := by
  have rate : (fun t => (infall.jet t).rateA) = fun t => 1 + Real.exp t ^ 2 + Real.exp t := by
    funext t
    obtain ⟨h, d, m⟩ := vacuum t
    unfold Slice.mass at m
    rw [ADM.rateA, h, d, ADM.rho, m, jet_eq]
    dsimp [ADM.x, ADM.y, data]
    field_simp [Real.exp_ne_zero]
    ring
  rw [rate]
  exact (continuous_const.add (Real.continuous_exp.pow 2)).add Real.continuous_exp

/-- The same differentiable solution crosses U = 0 transversely from the
    interior to the exterior as the radial label increases. V stays positive. -/
theorem crossing (c r : ℝ) :
    (infall.chart c r).PU = 0 ∧ (infall.chart c r).PV = 0 ∧
    deriv (fun t => (infall.chart c t).U) r < 0 ∧ 0 < deriv (fun t => (infall.chart c t).V) r ∧
    (0 < (infall.chart c r).U ↔ r < 0) ∧ ((infall.chart c r).U = 0 ↔ r = 0) ∧
    ((infall.chart c r).U < 0 ↔ 0 < r) ∧ 0 < (infall.chart c r).V := by
  obtain ⟨h, d, m⟩ := vacuum r
  have hm : 0 < infall.mass r := by rw [m]; norm_num
  obtain ⟨p, q, u, v⟩ := (infall.vacuum_kruskal c r (regular r) hm rate_continuous).mp ⟨h, d⟩
  have sc := infall.scales c r (regular r) hm
  have ha := div_pos sc.a_pos (Real.exp_pos r)
  have hu : (infall.chart c r).U = infall.a c r / Real.exp r * (1 - Real.exp r) := by
    rw [Slice.chart, jet_eq]
    dsimp [ADM.kruskal, ADM.x, ADM.y, data]
    field_simp [Real.exp_ne_zero]
    ring
  refine ⟨p, q, u, v, ?_, ?_, ?_, ?_⟩
  · rw [hu, mul_pos_iff_of_pos_left ha, sub_pos, Real.exp_lt_one_iff]
  · rw [hu, mul_eq_zero, or_iff_right ha.ne', sub_eq_zero, eq_comm, Real.exp_eq_one_iff]
  · rw [hu, ← mul_zero (infall.a c r / Real.exp r), mul_lt_mul_iff_right₀ ha, sub_neg, Real.one_lt_exp_iff, mul_zero]
  · rw [Slice.chart, jet_eq]
    apply mul_pos sc.b_pos
    dsimp [ADM.x, ADM.y, data]
    positivity

end infall

#print axioms ADM.momenta
#print axioms ADM.legendre
#print axioms ADM.mass_factor
#print axioms ADM.mass_identity
#print axioms Slice.mass_first_integral
#print axioms Slice.mass_constant
#print axioms ADM.radial_momentum
#print axioms ADM.lorentz_frame
#print axioms ADM.generator
#print axioms ADM.curvature_iff
#print axioms ADM.no_finite_Tr
#print axioms ADM.horizon_loss
#print axioms Kruskal.null_iff
#print axioms Kruskal.generator_derivative
#print axioms Kruskal.lorentz_frame
#print axioms ADM.kruskal_radius
#print axioms ADM.horizon_iff
#print axioms ADM.kruskal_metric
#print axioms ADM.scaled_momenta
#print axioms ADM.kruskal_projections
#print axioms ADM.kruskal_iff
#print axioms ADM.kruskal_generator
#print axioms Slice.kruskal_derivatives
#print axioms Slice.mass_square_derivative
#print axioms Slice.vacuum_kruskal
#print axioms ADM.inside_domain
#print axioms Slice.scaled_time
#print axioms generating_derivatives
#print axioms ADM.local_liouville
#print axioms primitive_derivative
#print axioms ADM.variation_mass
#print axioms ADM.null_variations
#print axioms Slice.boost_derivative
#print axioms ADM.null_liouville
#print axioms Variation.finite_boundary
#print axioms generator_first_variation
#print axioms infall.vacuum
#print axioms infall.crossing

end Schwarzschild
