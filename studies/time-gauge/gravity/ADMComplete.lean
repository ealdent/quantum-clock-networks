import ADMCharacteristics
import ADMGeometry
import ADMScalar
import ADMBridge

/-!
# Unreduced general relativity with a local scalar on the smooth three-torus

The spatial metric can have arbitrary off-diagonal entries, the lapse
can vary in all three coordinates, and the scalar potential is any
smooth real function. All three brackets are derived before imposing
the constraints. The necessity test has its own, narrower hypotheses.
-/
noncomputable section
namespace ADM.Torus
open TorusSpace Metric
open scoped ContDiff
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 650000

def evaluate (F : ℝ → ℝ) (h : ContDiff ℝ ∞ F) (φ : R) : R :=
  ⟨fun x => F (eval x φ), h.comp (smooth φ), fun i x => congrArg F (periodic φ i x)⟩

def scalarData (P : Tensor R) (hs : Sym P) (φ ρ : R) (F : ℝ → ℝ) (h : ContDiff ℝ ∞ F) :
    State R :=
  ⟨P,hs,φ,ρ,evaluate F h φ,evaluate (deriv F) (contDiff_infty_iff_deriv.mp h).2 φ⟩

theorem chain_rule (P : Tensor R) (hs : Sym P) (φ ρ : R) (F : ℝ → ℝ) (h : ContDiff ℝ ∞ F) :
    LocalPotential chart (scalarData P hs φ ρ F h) := by
  intro i
  apply eval_ext
  intro x
  rw [map_mul]
  have a := hasDerivAt_axis i φ x 0
  have b := hasDerivAt_axis i (evaluate F h φ) x 0
  have e := b.unique (((contDiff_infty_iff_deriv.mp h).1 _).hasDerivAt.comp 0 a)
  simp only [zero_smul, add_zero] at e
  exact e

/-- All fields are arbitrary smooth periodic fields of the indicated
symmetries. Positive determinant suffices for the calculation and includes
every positive definite spatial metric. No scalar clock is gauge-fixed. -/
theorem adm (q P : Tensor R) (hq : Sym q) (hp : PositiveDet q) (hP : Sym P)
    (φ ρ : R) (F : ℝ → ℝ) (h : ContDiff ℝ ∞ F) (Λ : ℝ) (N M : R) (U V : Vec R) :
    let g := geometry q hq hp
    let z := scalarData P hP φ ρ F h
    let p := minimal Λ
    g.shiftBracket z cell U V = g.D z cell (chart.br U V) ∧
    g.mixedBracket z p U cell N = -g.H z p cell (chart.dir U N) ∧
    g.canonicalBracket z p cell N M = g.D z cell (g.metricShift N M) ∧
    g.acceleration z p = pair g.b (jac chart (grad chart φ)) + g.lowerOrder z p :=
  let g := geometry q hq hp
  let z := scalarData P hP φ ρ F h
  let a := g.deformation_algebra z (minimal Λ) U cell N M
    (chain_rule P hP φ ρ F h) rfl (one_mul _) V
  ⟨a.1,a.2.1,a.2.2,g.unit_cone z (minimal Λ) (one_mul _)⟩

/-- In this two-parameter test, weak consistency for free matter
already implies the full metric shift and the scalar principal term
with unit speed. -/
theorem necessary (p : Coupling) (hΛ : p.Λ = 0) (ht : 1/3 < p.lam) (hw : Weak p) :
    Strong p ∧ ∀ (g : Metric chart) (z : State R),
      g.acceleration z p = pair g.b (jac chart (grad chart z.φ)) + g.lowerOrder z p := by
  have hc := (weak_iff p hΛ ht).mp hw
  exact ⟨(strong_iff p).mpr hc, fun g z => g.unit_cone z p hc.2⟩

#print axioms chain_rule
#print axioms adm
#print axioms necessary
end ADM.Torus
