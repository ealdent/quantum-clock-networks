import TorusCanonicalAutonomousKernel
/-! # The terminal register defines physical record effects directly -/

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

/-- Orthogonal projection defined solely by the propagation constraint. -/
def sector : Book A →L[ℂ] Book A := (LinearMap.ker (constraint m)).starProjection

theorem sector_projection : IsStarProjection (sector m) :=
  isStarProjection_starProjection (U:=LinearMap.ker (constraint m))

theorem sector_fix {z : Book A} (hz : constraint m z = 0) : sector m z = z :=
  Submodule.starProjection_eq_self_iff.mpr hz

theorem sector_zero (z : Book A) : constraint m (sector m z) = 0 :=
  (LinearMap.ker (constraint m)).starProjection_apply_mem z

private theorem reverse_zero {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] {X Y : F →L[ℂ] F} (hx : IsSelfAdjoint X) (hy : IsSelfAdjoint Y)
    (hz : X * Y = 0) : Y * X = 0 := by
  simpa only [star_mul,hx.star_eq,hy.star_eq,star_zero] using congrArg star hz

theorem zero_sector (z : Book A) : sector m (constraint m z) = 0 := by
  have he : constraint m * sector m = 0 := ContinuousLinearMap.ext (sector_zero m)
  exact DFunLike.congr_fun (reverse_zero (constraint_self m) (sector_projection m).isSelfAdjoint he) z

/-- Descent of the marked record amplitude to the zero sector. All
normalization is by the fixed number of program layers, never by the
probability of a particular outcome or of a timely branch. -/
def extract (i : ι) : Book A →L[ℂ] Bank (A i) :=
  (factor ι)⁻¹ • (PiLp.proj 2 (𝕜:=ℂ) (fun j => Bank (A j)) i).comp (sector m)

def portAmplitude (i : ι) (o : A i) : Book A →L[ℂ] System :=
  (PiLp.proj 2 (𝕜:=ℂ) (fun _ : A i => System) o).comp (extract m i)

def effect (i : ι) (o : A i) : Book A →L[ℂ] Book A :=
  (adjoint (portAmplitude m i o)).comp (portAmplitude m i o)

theorem extract_at (i : ι) (z : Book A) :
    extract m i z = (factor ι)⁻¹ • sector m z i := rfl

theorem amplitude_at (i : ι) (o : A i) (z : Book A) :
    portAmplitude m i o z = extract m i z o := rfl

theorem effect_self (i : ι) (o : A i) : IsSelfAdjoint (effect m i o) := by
  unfold IsSelfAdjoint effect
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint]

theorem effect_born (i : ι) (o : A i) (z : Book A) :
    (⟪z,effect m i o z⟫_ℂ).re = ‖portAmplitude m i o z‖^2 := by
  rw [effect,ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_right]
  exact inner_self_eq_norm_sq (𝕜:=ℂ) _

theorem effect_nonnegative (i : ι) (o : A i) (z : Book A) : 0 ≤ (⟪z,effect m i o z⟫_ℂ).re := by
  rw [effect_born]
  exact sq_nonneg _

theorem effect_zero (i : ι) (o : A i) : effect m i o * constraint m = 0 := by
  refine ContinuousLinearMap.ext fun z => ?_
  rw [ContinuousLinearMap.mul_apply,effect,ContinuousLinearMap.comp_apply,amplitude_at,
    extract_at,zero_sector,PiLp.zero_apply,smul_zero,PiLp.zero_apply,map_zero]
  rfl

theorem effect_commute (i : ι) (o : A i) : Commute (effect m i o) (constraint m) := by
  exact (effect_zero m i o).trans
    (reverse_zero (effect_self m i o) (constraint_self m) (effect_zero m i o)).symm

#print axioms sector_projection
#print axioms sector_fix
#print axioms sector_zero
#print axioms zero_sector
#print axioms extract_at
#print axioms amplitude_at
#print axioms effect_self
#print axioms effect_born
#print axioms effect_nonnegative
#print axioms effect_zero
#print axioms effect_commute

end ADM.Quantum.Osgood.Quadratic.Canonical.Autonomous
