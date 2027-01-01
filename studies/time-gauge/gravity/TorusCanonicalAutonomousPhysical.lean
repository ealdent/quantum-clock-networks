import TorusCanonicalAutonomousPadding
/-! # Compress the program-blind record to the physical sector -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Autonomous
open Filter Set Successive Trigger
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick.Infinite (neutral End)
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 750000

variable {ι κ : Type} {A : ι → Type} [Fintype ι] [∀ i, Fintype (A i)]
open ContinuousLinearMap (adjoint)

variable [Fintype κ] (m : Program A κ)
variable {τ : Type} (label : ∀ j, A j → τ)

def physical (o : τ) : Book A →L[ℂ] Book A := sector m * mask label o * sector m

theorem physical_inner (o : τ) (x y : Book A) :
    ⟪x,physical m label o y⟫_ℂ = ⟪sector m x,mask label o (sector m y)⟫_ℂ :=
  ((sector_projection m).isSelfAdjoint.isSymmetric x (mask label o (sector m y))).symm

theorem physical_self (o : τ) : IsSelfAdjoint (physical m label o) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  change ⟪sector m (mask label o (sector m x)),y⟫_ℂ = ⟪x,physical m label o y⟫_ℂ
  rw [physical_inner]
  exact ((sector_projection m).isSelfAdjoint.isSymmetric _ _).trans
    ((mask_self label o).isSymmetric _ _)

theorem physical_positive (o : τ) (x : Book A) : 0 ≤ (⟪x,physical m label o x⟫_ℂ).re := by
  rw [physical_inner,mask_born]
  refine Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ?_
  split <;> positivity

theorem physical_commute (o : τ) : Commute (physical m label o) (constraint m) := by
  refine ContinuousLinearMap.ext fun x => ?_
  change sector m (mask label o (sector m (constraint m x))) =
    constraint m (sector m (mask label o (sector m x)))
  rw [zero_sector,map_zero,map_zero,sector_zero]

theorem physical_total [Fintype τ] : ∑ o, physical m label o = sector m := by
  unfold physical
  rw [← Finset.sum_mul,← Finset.mul_sum,mask_total,mul_one]
  exact ContinuousLinearMap.ext fun z => sector_fix m (sector_zero m z)

theorem physical_born (o : τ) {x : Book A} (hx : constraint m x = 0) :
    (⟪x,physical m label o x⟫_ℂ).re = (⟪x,mask label o x⟫_ℂ).re := by
  rw [physical_inner,sector_fix m hx]

#print axioms physical_inner
#print axioms physical_self
#print axioms physical_positive
#print axioms physical_commute
#print axioms physical_total
#print axioms physical_born

end ADM.Quantum.Osgood.Quadratic.Canonical.Autonomous
