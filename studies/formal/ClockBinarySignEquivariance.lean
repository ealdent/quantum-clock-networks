import Formal.ClockBinarySignMaximum

/-!
The binary optimum inherits every ordinary symmetry of
the signed matrix. A symmetry that reverses the signed
matrix instead exchanges the two effects, even on the
kernel. No nondegeneracy assumption enters.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.BinarySign
open Readout Resonance Register Offset Apparatus Grouped

open Reservoir BinaryStates Selection
open scoped ComplexConjugate
variable {Z J : Type} [Fintype Z] [Fintype J] [DecidableEq J]
variable {A T U : Operator Z} {D : Mat Z} {a : ℝ} {v : Z → ℂ}

variable (B : Reservoir.Basis A J)

theorem ext (h : ∀ j, T (B.vec j) = U (B.vec j)) : T = U := by
  apply LinearMap.ext
  intro v
  have p := B.full v
  rw [expand_eq] at p
  rw [← p,map_sum,map_sum]
  exact sum_congr rfl fun i _ => by rw [map_smul,map_smul,h i]

theorem preserves (g : U * A = A * U) : U * test B = test B * U := by
  apply ext B
  intro j
  have p : Eigen A (B.energy j) (U (B.vec j)) := by
    change (A * U) _ = _
    rw [← g,Module.End.mul_apply,show A (B.vec j) = _ from B.eigen j,map_smul]
  rw [Module.End.mul_apply,Module.End.mul_apply,acts B p,acts B (B.eigen j),map_smul]

theorem reverses (g : A * U = -(U * A)) : test B * U = U * (1 - test B) := by
  apply ext B
  intro j
  have p : Eigen A (-B.energy j) (U (B.vec j)) := by
    change (A * U) _ = _
    rw [g,LinearMap.neg_apply,Module.End.mul_apply,show A (B.vec j) = _ from B.eigen j,
      map_smul,Complex.ofReal_neg,neg_smul]
  rw [Module.End.mul_apply,Module.End.mul_apply,acts B p,reverse,
    Complex.ofReal_sub,Complex.ofReal_one,sub_smul,one_smul,LinearMap.sub_apply,
    Module.End.one_apply,acts B (B.eigen j),map_sub,map_smul]

theorem commutes (h : D.IsHermitian) (g : U * op D = op D * U) :
    U * choice h = choice h * U := preserves (energyBasis (symmetric h)) g

theorem complementary (h : D.IsHermitian) (g : op D * U = -(U * op D)) :
    choice h * U = U * (1-choice h) := reverses (energyBasis (symmetric h)) g

theorem commutes_matrix (h : D.IsHermitian) {L : Mat Z} (g : Commute L D) :
    Commute L (mat (choice h)) := by
  have e : op L * op D = op D * op L := by
    apply LinearMap.ext
    intro v
    change Matrix.toLin' L (Matrix.toLin' D v) = Matrix.toLin' D (Matrix.toLin' L v)
    rw [← Matrix.toLin'_mul_apply,g.eq,Matrix.toLin'_mul_apply]
  change _ * _ = _ * _
  have r := congrArg mat (commutes h e)
  unfold mat op at *
  rwa [LinearMap.toMatrix'_mul,LinearMap.toMatrix'_mul,LinearMap.toMatrix'_toLin'] at r

end ClockNetwork.BinarySign
