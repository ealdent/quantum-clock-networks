import GowdyArealHilbertFibre
import GowdyArealSum

/-! # Superpositions of log scales and their conjugate translations -/
noncomputable section
namespace ADM.Gowdy.ArealHilbert
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open History MeasureTheory
open Weyl (Time)
open Physical (fixed Sector)
open Real
open scoped InnerProductSpace

variable (e : Sign)

open ArealFree
open ArealMass (M)

def onScale (l : ℝ) : Dynamics Fibre where
  U := unitary e l
  self := self e l
  comp := comp e l
  joint := by
    have h : Continuous (fun z : ℝ × ℝ × Fibre => (l,z)) :=
      continuous_const.prodMk continuous_id
    have c := (joint e).comp h
    exact c

def family : ArealSum.Family Fibre := ⟨onScale e,joint e⟩

abbrev Full := Kin Fibre

def dynamics : Dynamics Full := (family e).combine

theorem direct_ae (a b : ℝ) (x : Full) :
    ⇑((dynamics e).U a b x) =ᵐ[volume] fun l => unitary e l a b (x l) :=
  (family e).combine_ae a b x

theorem density_ae (a b : ℝ) (x : Full) :
    ∀ᵐ l ∂(volume : Measure ℝ), ‖(dynamics e).U a b x l‖ = ‖x l‖ :=
  (family e).norm_ae a b x

theorem joint_density (a b : ℝ) (x : Full) :
    ∀ᵐ l ∂(volume : Measure ℝ), ∀ᵐ p ∂(volume : Measure ℝ),
      ‖(dynamics e).U a b x l p‖ = ‖x l p‖ := by
  filter_upwards [direct_ae e a b x] with l hl
  filter_upwards [fibre_ae e l a b (x l)] with p hp
  have hh := congrArg (fun y : Fibre => y p) hl
  have hem := congrArg norm (hh.trans hp)
  refine hem.trans ?_
  exact (norm_smul _ _).trans ((congrArg (fun c => c *
    ‖waves e (time l a) (time l b) (x l p)‖) (Weyl.phase_norm _)).trans
      ((one_mul _).trans ((waves e (time l a) (time l b)).norm_map _)))

theorem scale_translate_ae (a b d : ℝ) (x : Full) :
    ⇑((dynamics e).U b a (shift d ((dynamics e).U a b x))) =ᵐ[volume]
      fun l => unitary e l b a (unitary e (l-d) a b (x (l-d))) :=
  (family e).shift_ae a b d x

#print axioms direct_ae
#print axioms density_ae
#print axioms joint_density
#print axioms scale_translate_ae

end ADM.Gowdy.ArealHilbert
