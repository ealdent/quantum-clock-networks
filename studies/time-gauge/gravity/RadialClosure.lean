import Radial
import Mathlib.Tactic.LinearCombination

/-!
# Which radial deformations support a dynamical scalar?

Closure here is the *local* equality for every jet, after restoring the
explicit current. It is an off-shell test. It is stronger than asking
for one integrated equality on a particular solution or lapse pair.
-/
noncomputable section
namespace Radial

variable (m : Model) (β : ℝ)

/-- At this spatial jet the bracket gives the proposed metric shift for
all lapse jets, up to the fixed boundary current derived in `Radial`. -/
def AtJet (j : Jet) : Prop :=
  ∀ N M : Lapse, pb (gradH m j N) (gradH m j M) + hhDot m j N M =
    wedge N M * (β * m.r ^ 2 * momentum j)

def Closes : Prop := ∀ j : Jet, AtJet m β j

/-- Restriction to vanishing scalar momentum and spatial gradient. -/
def Vacuum : Prop := ∀ j : Jet, j.T = 0 → j.w = 0 → AtJet m β j

theorem atJet_iff (j : Jet) : AtJet m β j ↔ defect m j β = 0 := by
  constructor
  · intro h
    have t := h ⟨1, 0, 0⟩ ⟨0, 1, 0⟩
    rw [normal_normal m j _ _ β, sub_add_cancel] at t
    simpa [wedge] using t
  · intro h N M
    rw [normal_normal m j _ _ β, h, add_zero, sub_add_cancel]

theorem closes_iff_defect : Closes m β ↔ ∀ j, defect m j β = 0 :=
  forall_congr' (atJet_iff m β)

private def test (u v t w : ℝ) : Jet := ⟨0,t,u,v,w,0,0,0,0⟩

/-- Shift coefficient and relation between the two curvature terms. -/
structure Gravity : Prop where
  speed : m.g.dk = β
  radial : m.r * m.g.val + m.r ^ 2 * (m.g.dr + m.a.dk) = 0

theorem vacuum_iff (hr : m.r ≠ 0) : Vacuum m β ↔ Gravity m β := by
  constructor
  · intro h
    have h₁ := (atJet_iff m β _).mp (h (test 0 1 0 0) rfl rfl)
    have h₂ := (atJet_iff m β _).mp (h (test 1 0 0 0) rfl rfl)
    constructor
    · simpa [defect, test, flux, velocity, hr, sub_eq_zero] using h₁
    · simpa [defect, test, flux, velocity, quad] using h₂
  · intro h j ht hw
    apply (atJet_iff m β j).mpr
    simp [defect, ht, hw, quad, h.speed, h.radial, velocity, flux]

/-- The matching conditions for a general quadratic local scalar.
No coefficient is assumed independent of angular curvature k. -/
structure Compatible : Prop extends Gravity m β where
  scalar : m.g.df = 0
  mixed : m.Z.val = 0
  matchSpeed : m.A.val * m.B.val = β * m.r ^ 2
  kinetic : m.A.dk = 0
  crossTerm : m.Z.dk = 0
  gradient : m.B.dk = 0

theorem compatible_suffices (h : Compatible m β) : Closes m β := by
  apply (closes_iff_defect m β).mpr
  intro j
  simp only [defect, quad, flux, velocity, h.speed, h.kinetic, h.crossTerm, h.gradient,
    h.mixed, h.scalar, sub_self, zero_mul, mul_zero, add_zero, zero_add, zero_div, h.radial]
  linear_combination j.T * j.w * h.matchSpeed

/-- Necessary and sufficient for one common bracket, at a fixed value of
(r,k,φ). A scalar with nonzero momentum coefficient cannot be used to
repair a curvature-dependent gravity speed by adjusting A, Z or B with k. -/
theorem closure_iff (hr : m.r ≠ 0) (ha : m.A.val ≠ 0) :
    Closes m β ↔ Compatible m β := by
  refine ⟨fun h => ?_, compatible_suffices m β⟩
  have grav := (vacuum_iff m β hr).mp (fun j _ _ => h j)
  have hd := (closes_iff_defect m β).mp h
  have mixed : m.Z.val = 0 := by
    simpa [defect, test, flux, velocity, ha] using hd (test 0 0 1 0)
  have scalar : m.g.df = 0 := by
    simpa [defect, test, flux, velocity, mixed, hr] using hd (test 0 0 0 1)
  have balance : m.A.val * m.B.val = β * m.r ^ 2 := by
    simpa [defect, test, flux, velocity, mixed, scalar, sub_eq_zero] using hd (test 0 0 1 1)
  have coef (t w : ℝ) : quad m (test 1 0 t w) Coeff.dk = 0 := by
    have h₁ := hd (test 1 0 t w)
    have h₀ := hd (test 0 0 t w)
    apply mul_left_cancel₀ (pow_ne_zero 2 hr)
    simp only [defect, velocity, flux, test] at h₁ h₀
    unfold test
    linear_combination 2 * h₁ - 2 * h₀ - 2 * grav.radial
  have A : m.A.dk = 0 := by simpa [quad, test] using coef 1 0
  have B : m.B.dk = 0 := by simpa [quad, test] using coef 0 1
  have Z : m.Z.dk = 0 := by simpa [quad, test, A, B] using coef 1 1
  exact ⟨grav, scalar, mixed, balance, A, Z, B⟩

/-- In particular, a scalar with strictly positive kinetic and gradient
coefficients cannot follow a zero or negative deformation factor. -/
theorem positive_speed (hr : m.r ≠ 0) (ha : 0 < m.A.val) (hb : 0 < m.B.val)
    (h : Closes m β) : 0 < β := by
  have t := (closure_iff m β hr ha.ne').mp h
  exact pos_of_mul_pos_left (t.matchSpeed ▸ mul_pos ha hb : 0 < β * m.r ^ 2)
    (sq_nonneg m.r)

/-- Keep all data except ḱ and the second radial derivative, which can
always be chosen to solve the two constraints at this point. -/
def constrained (j : Jet) : Jet :=
  { j with
    v := -(j.P * j.u + j.T * j.w)
    u1 := -(j.P * m.g.val + m.a.val + quad m j Coeff.val / 2 +
      3 * m.r * j.u ^ 2 / 2) / m.r ^ 2 }

theorem constrained_jet (hr : m.r ≠ 0) (j : Jet) :
    momentum (constrained m j) = 0 ∧ hamiltonian m (constrained m j) = 0 ∧
    defect m (constrained m j) m.g.dk = defect m j m.g.dk := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [momentum, constrained]
    ring
  · simp only [hamiltonian, constrained, quad]
    field_simp
    ring
  · simp [defect, constrained, quad, velocity, flux]

/-- A necessary local test for the bracket to be any regular linear
combination of the constraints after adding the same divergence. -/
def Weak : Prop :=
  ∀ j : Jet, momentum j = 0 → hamiltonian m j = 0 →
    ∀ N M : Lapse, pb (gradH m j N) (gradH m j M) + hhDot m j N M = 0

/-- Even testing only jets satisfying both constraints forces the full
off-shell bracket with β=∂ₖg. This concerns pointwise jets, without
assuming that any chosen jet extends to a global solution. -/
theorem weak_iff (hr : m.r ≠ 0) : Weak m ↔ Closes m m.g.dk := by
  constructor
  · intro h
    apply (closes_iff_defect m _).mpr
    intro j
    obtain ⟨hd, hh, he⟩ := constrained_jet m hr j
    rw [← he]
    apply (atJet_iff m _ _).mp
    intro N M
    rw [h _ hd hh N M, hd, mul_zero, mul_zero]
  · intro h j hd _ N M
    rw [h j N M, hd, mul_zero, mul_zero]

#print axioms constrained_jet
#print axioms weak_iff
#print axioms atJet_iff
#print axioms vacuum_iff
#print axioms closure_iff
#print axioms positive_speed

end Radial
