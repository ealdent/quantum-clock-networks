import Formal.ClockTwinCompassQubit
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Basic

/-!
A finite sum of differences under left translations on a compact group has a nonpositive value at one common group element. The translations may be unrelated across summands.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.TwinMinimum
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection
open BinarySign (op mat)
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open UnitaryClock (Model)
open ShellSign (Allowed)
open scoped Matrix ComplexOrder MatrixOrder Kronecker ComplexConjugate Matrix.Norms.Frobenius
variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
variable {U : Mat X} {V : Mat Y} {C : Model U} {B : Model V}
variable {x : X → ℂ} {y : Y → ℂ}
variable {d : I → ℝ} {l : J → ℝ} {t s a b : ℝ}
open MeasureTheory Measure

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G]

def Difference (f : G → ℝ) :=
  ∃ h : G → ℝ, Continuous h ∧ ∃ u : G, ∀ g, f g = h g - h (u*g)

theorem minimum (f : I → G → ℝ) (d : ∀ i, Difference (f i)) :
    ∃ g, ∑ i, f i g ≤ 0 := by
  letI : MeasurableSpace G := borel _
  letI : BorelSpace G := ⟨rfl⟩
  let K : TopologicalSpace.PositiveCompacts G := ⟨⟨Set.univ,isCompact_univ⟩,by simp⟩
  let μ : Measure G := haarMeasure K
  haveI : IsProbabilityMeasure μ := ⟨haarMeasure_self⟩
  have con (i : I) : Continuous (f i) := by
    obtain ⟨h,c,u,e⟩ := d i
    rw [funext e]
    exact c.sub (c.comp (continuous_const.mul continuous_id))
  have ok {h : G → ℝ} (c : Continuous h) : Integrable h μ :=
    c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have z (i : I) : ∫ g, f i g ∂μ = 0 := by
    obtain ⟨h,c,u,e⟩ := d i
    simp only [e]
    rw [integral_sub (g:=fun v => h (u*v)) (ok c) (ok (c.comp (continuous_const.mul continuous_id))),
      integral_mul_left_eq_self,sub_self]
  have q : Continuous (fun g => ∑ i, f i g) := continuous_finset_sum _ fun i _ => con i
  obtain ⟨g,_,r⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty q.continuousOn
  refine ⟨g,?_⟩
  have a := integral_mono (integrable_const (∑ i, f i g)) (ok q)
    (fun v => r (Set.mem_univ v))
  rw [integral_const,integral_finset_sum _ (fun i _ => ok (con i))] at a
  simpa [Measure.real,z] using a

end ClockNetwork.TwinMinimum
