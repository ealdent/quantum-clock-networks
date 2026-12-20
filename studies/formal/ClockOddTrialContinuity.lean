import Formal.ClockOddTrialSource

/-!
For every fixed setting the probability varies continuously with the source. The centering phase cancels exactly.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.OddTrial
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open Filter Topology
open scoped Matrix ComplexConjugate
open UnitaryClock (Model)
variable {X : Type} [Fintype X] {U : Mat X} {C : Model U} {x : X → ℂ}
variable {A B J : Type} {data : A × Bool → ClockTrials.Table J} {q : B → J × ℝ} {f : A → X → ℂ}
variable {t δ : ℝ}

theorem wave (C : Model U) (t : ℝ) :
    Continuous (fun x => OddLag.wave (OddLag.weight C x) C.F t) := by
  unfold OddLag.wave OddLag.weight Matrix.mulVec dotProduct
  refine continuous_finset_sum _ fun i _ => Continuous.mul ?_ continuous_const
  apply Complex.continuous_ofReal.comp
  apply Complex.continuous_normSq.comp
  exact continuous_finset_sum _ fun j _ => continuous_const.mul (continuous_apply j)

theorem value (C : Model U) (t : ℝ) :
    Continuous (fun x => OddProbe.value C x t) := by
  simp only [OddProbe.value,OddFlip.levels,OddProbe.triangle,OddPower.triangle]
  exact ((wave C _).mul (wave C _)).mul (wave C _).star

theorem meter (C : Model U) (σ b : Bool) (t : ℝ) :
    Continuous (fun x => response C id (x,σ) b t) := by
  have h := value C (if σ then t else -t)
  cases b <;> simp only [response,id_eq,OddProbe.target,Bool.false_eq_true,if_false,if_true]
  · exact (continuous_const.add (continuous_const.mul
      (Complex.continuous_re.comp h))).div_const _
  exact continuous_const.add ((Complex.continuous_im.comp h).div_const _)

theorem continuous (C : Model U) (σ : Bool) :
    Continuous (fun x => response C id (x,σ)) :=
  continuous_pi fun b => continuous_pi fun t => meter C σ b t

end ClockNetwork.OddTrial
