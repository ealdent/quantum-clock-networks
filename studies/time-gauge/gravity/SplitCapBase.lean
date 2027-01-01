import SplitUnit
import SplitFinite
import SplitTotal
import SplitGaussianPulseBase

/-! # Symmetric ADM normals on one sequence of finite occupation cutoffs -/
noncomputable section
namespace ADM.Split.Finite
open SplitWick TorusSpace Filter
open SplitWick.Wave.Cube (Frequency)
open SplitADM (Slot normal)
open Moment (CellPoly speed variance)
open scoped InnerProductSpace Topology
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1050000
set_option maxRecDepth 3000
attribute [local irreducible] SplitADM.kinetic SplitADM.potential Moment.cell Moment.A

/-- The underlying occupation sets are common to all lapse functions. -/
def normalCut (f : R) (j : ℕ) : Grid.Op Frequency Slot :=
  FiniteCut.compress (FiniteCut.cutoff j) (W.action (normal f) j)

theorem symmetric (f : R) : Energy.Symmetric (normalCut f) :=
  FiniteCut.symmetric FiniteCut.cutoff (W.symmetric _)

theorem converges (f : R) : Wave.Converges (normalCut f) (W.form (normal f)) := by
  intro u v
  refine (W.converges (normal f) u v).congr' ?_
  filter_upwards [FiniteCut.eventually_action (normal f) v] with j hj
  exact congrArg (Grid.gram u) hj.symm

theorem power_eq (f : R) (k : ℕ) (v : CellPoly) :
    ∀ᶠ j in atTop, ((Recovery.rescale speed (normalCut f) j)^k) v =
      ((Recovery.rescale speed (W.action (normal f)) j)^k) v := by
  filter_upwards [FiniteCut.eventually_power (normal f) k v] with j hj
  simp only [Recovery.rescale,normalCut,smul_pow,LinearMap.smul_apply,hj]

theorem gaussian (f : R) :
    Recovery.GaussianMoments (Recovery.rescale speed (normalCut f)) (variance f) := by
  intro k u v
  refine (Moment.normal_limit f k u v).congr' ?_
  filter_upwards [power_eq f k v] with j hj
  exact congrArg (Grid.gram u) hj.symm

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {J : CellPoly → H} {v : H} {f : R} {τ : ℕ → ℝ} {t : ℝ}

/-- Unitary finite-cutoff evolution with arbitrary scalar energy subtraction. -/
def evolution (J : CellPoly → H) (f : R) (e : ℕ → ℝ) (j : ℕ) :=
  FiniteCut.flow J (FiniteCut.cutoff j) (W.action (normal f) j) (e j)

theorem generates (hJ : Recovery.Realizes J) (f : R) (e : ℕ → ℝ) :
    Recovery.Generates J (normalCut f) e (evolution J f e) :=
  FiniteCut.generates hJ (W.symmetric (normal f)) FiniteCut.cutoff e

#print axioms normalCut
#print axioms symmetric
#print axioms converges
#print axioms power_eq
#print axioms gaussian
#print axioms evolution
#print axioms generates
end ADM.Split.Finite
