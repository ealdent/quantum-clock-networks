import SplitMixedLapse
import SplitMixedSmooth
import SplitRoundLift

/-! # The defect cannot be uniformly small on bounded smooth vacuum data and positive lapses -/
noncomputable section
namespace ADM.Split.MixTest
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open SplitADM Repeat Transport
open Dispersion (Axial)
open AxialData
variable {n : ℕ} {L B : Stencil n} {a : Cell n → ℝ}

open KernelMove (D0)
open PointDD (localShift)
open CrossTest (slice layer)
open AxialLie (axisUnit)

def initial (u : R) := AxialData.smooth 1 u 0 1

def Admissible (u f : R) : Prop :=
  Longitudinal u ∧ (∀ x, |eval x u| ≤ 1/2) ∧
  (∀ x, 1 ≤ eval x f ∧ eval x f ≤ 3)

theorem bounded_lift (hB : B 1 = 0) :
    ∃ u f : R, Admissible u f ∧ Binary (sample n u) ∧
      |channel B| ≤ |cost B (sample n u) f| := by
  let m := response B (sample n (sn 0))
  let a := sample n (cs 0)
  have ha : Axial a := shape_long.grid n
  have ht : ∀ x, |a x| ≤ 1 := by
    intro x
    simp only [a, sample,cs_eval]
    exact Real.abs_cos_le_one _
  have hx := binary_chosen m a
  obtain ⟨u,hu,hs,hw⟩ := RoundLift.lift (axial_chosen m ha) hx
  obtain ⟨f,hf,hm⟩ := positive_test (signed_bound hw) B (chooseLevels m a)
  rw [signed_cost hB hx hs] at hm
  refine ⟨u,f,⟨hu,hw,hf⟩,hs.symm ▸ hx,?_⟩
  rw [hs]
  exact (rounding m ht).trans hm

theorem regular (h : Dual L B) :
    ∃ u f : R, Admissible u f ∧ Binary (sample n u) ∧
      generator L (restrict n (initial u)) = 0 ∧
      |channel B| ≤ |poisson (generator L) ((normal f).grid n) (restrict n (initial u))| ∧
      |channel B| ≤ |poisson (generator L) ((Laplace.normalEdge f).grid n) (restrict n (initial u))| := by

  obtain ⟨u,f,had,hb,hc⟩ := bounded_lift h.conserve
  refine ⟨u,f,had,hb,?_⟩
  rw [initial,RoundLift.restrict_eq (a:=sample n u) rfl,
    generator_flat h.one (flat_data _ _ _ _),centered h,edge h]
  exact ⟨rfl,hc,hc⟩

theorem Admissible.constraints {u f : R} (h : Admissible u f) :
    (∀ x i j, |eval x (momentum (initial u) i j)| ≤ 1) ∧
    (∀ g, Torus.flat.H (state (initial u)) (minimal 0) Torus.cell g = 0) ∧
    (∀ X, Torus.flat.D (state (initial u)) Torus.cell X = 0) ∧
    (∀ m, OnGrid (restrict m (initial u))) :=
  ⟨RoundLift.momentum_bound h.2.1,RoundLift.vacuum h.1⟩

#print axioms bounded_lift
#print axioms regular
#print axioms Admissible.constraints

end ADM.Split.MixTest
