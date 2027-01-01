import ADMMomentum

/-! # The off-shell normal bracket in 3+1 dimensions

There are two independent discrepancies from the metric shift. One
multiplies the gradient of the trace momentum per unit volume. The
other measures mismatch of the scalar and gravitational principal parts.
-/
noncomputable section
namespace ADM
open Finset
variable {R : Type} [CommRing R] [Algebra ℝ R] {C : Chart R}

theorem average_const (L : Integral C) (x : ℝ) (f : R) :
    L.avg (constR R x * f) = x * L.avg f := by
  rw [constR, ← Algebra.smul_def, map_smul, smul_eq_mul]

namespace Metric
variable (g : Metric C) (z : State R) (p : Coupling) (L : Integral C) (N M : R)

def metricShift : Vec R := applyVec g.b (wedge C N M)

def traceTest : ℝ := L.avg (dot (wedge C N M) (g.traceGradient z))
def matterTest : ℝ :=
  L.avg (z.ρ * dot (wedge C N M) (applyVec g.b (grad C z.φ)))

/-- The exact canonical bracket, including both possible residuals.
No constraints, gauge conditions, or symmetry reductions are imposed. -/
theorem bracket :
    g.canonicalBracket z p L N M =
      g.D z L (g.metricShift N M) +
        2 * (1 - 2 * p.lam) * g.traceTest z L N M +
        (p.A * p.B - 1) * g.matterTest z L N M := by
  rw [bracket_current, gravity_current, dot_sub, dot_mul, dot_mul,
    metricShift, shift, traceTest, matterTest,
    ← average_const, ← average_const, ← map_add, ← map_add]
  congr 1
  simp only [constR, map_sub, map_one, map_ofNat, map_mul]
  ring

/-- Arbitrary potential, arbitrary cosmological term. The condition
AB=1 allows a constant rescaling of the canonical scalar. -/
theorem einstein (hl : p.lam = 1/2) (hs : p.A * p.B = 1) :
    g.canonicalBracket z p L N M = g.D z L (g.metricShift N M) := by
  rw [bracket, hl, hs]
  ring

/-- The weak test uses both constraints for every smearing. -/
def Constrained : Prop :=
  (∀ n : R, g.H z p L n = 0) ∧ (∀ U : Vec R, g.D z L U = 0)

theorem constraints_suffice (hh : g.energy z p = 0)
    (hd : (2 : R) • g.divP z.P = z.ρ • applyVec g.b (grad C z.φ)) :
    g.Constrained z p L := by
  constructor
  · intro n
    simp only [H, hh, mul_zero, map_zero]
  · intro U
    let X := applyVec g.q U
    have e : applyVec g.b X = U := funext (sum_hit _ _ g.inverse U)
    have h := g.shift z L X
    rw [e] at h
    rw [h, neg_mul, ← dot_mul, ← dot_mul, hd, neg_add_cancel, map_zero]

theorem weak (hl : p.lam = 1/2) (hs : p.A * p.B = 1) (hz : g.Constrained z p L) :
    g.canonicalBracket z p L N M = 0 := by
  rw [einstein _ _ _ _ _ _ hl hs, hz.2]

end Metric
#print axioms Metric.bracket
#print axioms Metric.einstein
#print axioms Metric.constraints_suffice
#print axioms Metric.weak
end ADM
