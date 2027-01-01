import GowdyVolumeSubtractDomain

/-! # Equality propagates through time averages

The deficit in a half-line probability at any fixed positive action is
a positive quadratic form. Its null space is a closed linear subspace.
This observation passes exact equality to regularized packets. -/
noncomputable section
namespace ADM.Gowdy.VolumeSubtract
open History Filter Set MeasureTheory
open ADM.Quantum.TorusUnitary
open VolumeProp VolumeFlow
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1000000
set_option maxRecDepth 2800

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

open ArealFourier (fourier)

private theorem mass_add (c : ℝ) (x y : Kin E) :
    mass c (x+y) + mass c (x-y) = 2 * (mass c x + mass c y) := by
  simpa only [mass,map_add,map_sub,sq] using
    parallelogram_law_with_norm ℂ (left c (fourier x)) (left c (fourier y))

private theorem mass_smul (c : ℝ) (a : ℂ) (x : Kin E) :
    mass c (a • x) = ‖a‖^2 * mass c x := by
  rw [mass,mass,map_smul,map_smul,norm_smul,mul_pow]

private def unchanged (c h : ℝ) (hh : 0 ≤ h) : Submodule ℂ (Kin E) where
  carrier := {x | mass c (run h x) = mass c x}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change mass c (run h x) = mass c x at hx
    change mass c (run h y) = mass c y at hy
    refine le_antisymm (mass_le hh c (x+y)) ?_
    have he := mass_add c (run h x) (run h y)
    rw [← map_add,← map_sub,hx,hy] at he
    linarith only [he,mass_add c x y,mass_le hh c (x-y)]
  smul_mem' := by
    intro a x hx
    change mass c (run h x) = mass c x at hx
    change mass c (run h (a • x)) = mass c (a • x)
    rw [map_smul,mass_smul,mass_smul,hx]

private theorem unchanged_closed (c h : ℝ) (hh : 0 ≤ h) :
    IsClosed (unchanged (E := E) c h hh : Set (Kin E)) := by
  have hc : Continuous (mass (E := E) c) :=
    ((left c).continuous.comp fourier.continuous).norm.pow 2
  exact isClosed_eq (hc.comp (run h).continuous) hc

/-- If the mass agrees at the endpoints, averaging halfway still yields
constant mass throughout the second half. -/
theorem slab_still {s : ℝ} (hs : 0 < s) (c : ℝ) (x : Kin E)
    (he : mass c (run (s+s) x) = mass c x) (h : ℝ) (hh : h ∈ Icc 0 s) :
    mass c (run h (slab s x)) = mass c (slab s x) := by
  let W := unchanged (E := E) c h hh.1
  haveI : CompleteSpace W := (unchanged_closed c h hh.1).completeSpace_coe
  change slab s x ∈ W
  rw [← Submodule.starProjection_eq_self_iff,slab,
    ← W.starProjection.intervalIntegral_comp_comm ((run_cont x).intervalIntegrable 0 s)]
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le hs.le] at hr
  apply Submodule.starProjection_eq_self_iff.mpr
  change mass c (run h (run r x)) = mass c (run r x)
  rw [← run_add]
  refine le_antisymm (mass_antitone c x (le_add_of_nonneg_left hh.1)) ?_
  exact (mass_le hr.1 c x).trans (he.symm.le.trans
    (mass_antitone c x (add_le_add hh.2 hr.2)))

#print axioms slab_still

end ADM.Gowdy.VolumeSubtract
