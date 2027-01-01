import SplitCapJoint

/-! # Finite-rank ADM generators as bounded operators -/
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

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {J : CellPoly → H}

/-- The unshifted operator on every Hilbert vector, extended by zero off the common sector. -/
def generator (J : CellPoly → H) (f : R) (j : ℕ) : Slice.Pair.Op H :=
  FiniteCut.bounded J (FiniteCut.cutoff j) (W.action (normal f) j)

theorem generator_test (hJ : Recovery.Realizes J) (f : R) (j : ℕ) (u : CellPoly) :
    generator J f j (J u) = J (normalCut f j u) :=
  FiniteCut.bounded_test hJ _ _ _

theorem generator_finite (hJ : Recovery.Realizes J) (f : R) (j : ℕ) :
    FiniteDimensional ℂ (LinearMap.range (generator J f j).toLinearMap) :=
  FiniteCut.finite_rank hJ _ _

theorem generator_rank (hJ : Recovery.Realizes J) (f : R) (j : ℕ) :
    Module.finrank ℂ (LinearMap.range (generator J f j).toLinearMap) ≤
      (FiniteCut.cutoff j).card := FiniteCut.rank_bound hJ _ _

theorem generator_self [CompleteSpace H] (hJ : Recovery.Realizes J) (f : R) (j : ℕ) :
    IsSelfAdjoint (generator J f j) :=
  FiniteCut.bounded_self hJ (FiniteCut.cutoff j) (W.symmetric (normal f) j)

theorem derivative [CompleteSpace H] (J : CellPoly → H) (f : R) (e : ℕ → ℝ) (j : ℕ) (x : H) :
    HasDerivAt (fun t => evolution J f e j t x)
      (-Complex.I • (generator J f j x - (e j:ℂ) • x)) 0 :=
  FiniteCut.flow_derivative _ _ _ _ _

def normalized (J : CellPoly → H) (f : R) (j : ℕ) : Slice.Pair.Op H :=
  (speed j:ℂ)⁻¹ • generator J f j

def operators (J : CellPoly → H) (l : List R) (j : ℕ) : Slice.Pair.Op H :=
  (l.map fun f => normalized J f j).prod

theorem normalized_test (hJ : Recovery.Realizes J) (f : R) (j : ℕ) (u : CellPoly) :
    normalized J f j (J u) = J (scaled f j u) := by
  rw [normalized,ContinuousLinearMap.smul_apply,generator_test hJ,scaled,Recovery.rescale,
    LinearMap.smul_apply]
  exact (map_smul (FiniteCut.embedding hJ) _ _).symm

theorem operators_test (hJ : Recovery.Realizes J) (l : List R) (j : ℕ) (u : CellPoly) :
    operators J l j (J u) = J (product l j u) := by
  induction l with
  | nil => rfl
  | cons f l ih =>
    change normalized J f j (operators J l j (J u)) = J (scaled f j (product l j u))
    rw [ih,normalized_test hJ]

/-- Ordered joint moments of the actual bounded Hamiltonians in both slots. -/
theorem operators_limit (hJ : Recovery.Realizes J) (l m : List R) (u v : CellPoly) :
    Tendsto (fun j => ⟪operators J l j (J u),operators J m j (J v)⟫_ℂ) atTop
      (𝓝 (Moment.joint (l.reverse ++ m) * ⟪J u,J v⟫_ℂ)) := by
  simp only [operators_test hJ,hJ.inner]
  exact ordered_pair l m u v

/-- A commutator at this scale tends to zero strongly on embedded polynomials,
including with fixed ordered products on both sides. -/
theorem operators_commutator (hJ : Recovery.Realizes J) (l r : List R)
    (f g : R) (v : CellPoly) :
    Tendsto (fun j => (operators J l j *
      (normalized J f j * normalized J g j - normalized J g j * normalized J f j) *
        operators J r j) (J v)) atTop (𝓝 0) := by
  refine (commutator_strong hJ l r f g v).congr' ?_
  filter_upwards with j
  simp only [ContinuousLinearMap.mul_apply,ContinuousLinearMap.sub_apply,map_sub,
    operators_test hJ,normalized_test hJ,Module.End.mul_apply,LinearMap.sub_apply]
  exact map_sub (FiniteCut.embedding hJ) _ _

#print axioms generator
#print axioms generator_test
#print axioms generator_finite
#print axioms generator_rank
#print axioms generator_self
#print axioms derivative
#print axioms normalized
#print axioms operators
#print axioms normalized_test
#print axioms operators_test
#print axioms operators_limit
#print axioms operators_commutator
end ADM.Split.Finite
