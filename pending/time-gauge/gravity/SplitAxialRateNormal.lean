import SplitAxialRateVariation
import SplitAxialRateMean

/-! # The normal area rate at a flat metric for arbitrary lattice momentum -/
noncomputable section
namespace ADM.Split.AxialData
open SplitLimit TorusSpace Finset SplitADM Repeat
open scoped BigOperators
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1100000
set_option maxRecDepth 3000
variable {n : ℕ}

namespace Flat
variable {z : Raw n} (hz : Flat z)
include hz

private theorem coord_with (U : E) (hU : ∀ w : Raw n, Flat w → ∀ s, read w s U = 0)
    (f : R) (x : Cell n) (i : I) :
    count n * coord ((lapse kinetic U f).grid n) (x,(i,i),true) z =
      (2 * momentumAt z x i i - diag (momentumAt z x)) * sample n f x := by
  apply coord_of_increment _ _ _ _ _ (sample n f x / 2)
  intro t y
  rw [lapse, read_mul, read_coeff, read_add, hU _ (hz.varyP x i t), add_zero,
    (hz.varyP x i t).read_kinetic, momentum_varyP, read_mul, read_coeff, read_add,
    hU _ hz, add_zero, hz.read_kinetic]
  by_cases h : y = x
  · subst y
    rw [if_pos rfl, if_pos rfl, kinetic_increment, sample]
    ring
  rw [if_neg h, if_neg h, add_zero]

theorem coord_normal (f : R) (x : Cell n) (i : I) :
    count n * coord ((normal f).grid n) (x,(i,i),true) z =
      (2 * momentumAt z x i i - diag (momentumAt z x)) * sample n f x :=
  hz.coord_with potential (fun _ h => h.read_potential) f x i

theorem coord_normalEdge (f : R) (x : Cell n) (i : I) :
    count n * coord ((Laplace.normalEdge f).grid n) (x,(i,i),true) z =
      (2 * momentumAt z x i i - diag (momentumAt z x)) * sample n f x :=
  hz.coord_with (Dispersion.potentialWith Laplace.secondEdge)
    (fun _ h => h.read_potentialEdge) f x i

theorem area_normal (f : R) (x : Cell n) :
    poisson (area x) ((normal f).grid n) z = -momentumAt z x 0 0 * sample n f x := by
  rw [hz.area_poisson, mul_add, hz.coord_normal, hz.coord_normal, diag, Fin.sum_univ_three]
  ring

theorem area_normalEdge (f : R) (x : Cell n) :
    poisson (area x) ((Laplace.normalEdge f).grid n) z =
      -momentumAt z x 0 0 * sample n f x := by
  rw [hz.area_poisson, mul_add, hz.coord_normalEdge, hz.coord_normalEdge, diag,
    Fin.sum_univ_three]
  ring

end Flat

theorem area_normal_general (p : ℝ) (v a b : Cell n → ℝ) (t : ℝ) (f : R) (x : Cell n) :
    poisson (area x) ((normal f).grid n) (general p v a b t) = -t * p * sample n f x := by
  rw [(flat_general p v a b t).area_normal, momentumAt_general, neg_mul t p]
  rfl

theorem area_normalEdge_general (p : ℝ) (v a b : Cell n → ℝ) (t : ℝ)
    (f : R) (x : Cell n) :
    poisson (area x) ((Laplace.normalEdge f).grid n) (general p v a b t) =
      -t * p * sample n f x := by
  rw [(flat_general p v a b t).area_normalEdge, momentumAt_general, neg_mul t p]
  rfl

theorem area_normal (p : ℝ) (a b : Cell n → ℝ) (t : ℝ) (f : R) (x : Cell n) :
    poisson (area x) ((normal f).grid n) (data p a b t) = -t * p * sample n f x :=
  area_normal_general p _ a b t f x

theorem area_normalEdge (p : ℝ) (a b : Cell n → ℝ) (t : ℝ) (f : R) (x : Cell n) :
    poisson (area x) ((Laplace.normalEdge f).grid n) (data p a b t) = -t * p * sample n f x :=
  area_normalEdge_general p _ a b t f x

#print axioms Flat.coord_normal
#print axioms Flat.coord_normalEdge
#print axioms Flat.area_normal
#print axioms Flat.area_normalEdge
#print axioms area_normal_general
#print axioms area_normalEdge_general
#print axioms area_normal
#print axioms area_normalEdge

end ADM.Split.AxialData
