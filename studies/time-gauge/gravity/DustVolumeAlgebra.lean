import DustKernel
import HJTilt

/-!
# Total volume on spatially invariant polynomial data

The operator and all of its powers below act on the spatial kernel. The
calculation of the commutators uses identities of wave functions, before
any choice of a norm.
-/

noncomputable section
namespace ADM.Quantum.Dust
open TorusSpace Wheeler Wheeler.Positivity
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 850000

theorem volume_preserves {p : Wave} (h : p ∈ spatialKernel) :
    volumeMultiplier p ∈ spatialKernel := by
  apply mem_spatialKernel.mpr
  intro X
  have e := LinearMap.congr_fun (HJ.D_volume_mult X) p
  rw [HJ.br_apply, mem_spatialKernel.mp h X, map_zero, sub_zero, LinearMap.zero_apply] at e
  exact e

def reducedVolume : Module.End ℂ spatialKernel :=
  volumeMultiplier.restrict (fun _ h => volume_preserves h)

theorem reducedVolume_apply (p : spatialKernel) :
    (reducedVolume p).val = volumeMultiplier p.val := rfl

theorem reducedVolume_injective : Function.Injective reducedVolume := by
  intro x y h
  apply Subtype.ext
  apply Subtype.ext
  funext z
  have e := congrArg (fun p : spatialKernel => p.val.val z) h
  change (HJ.mult metric.v x.val).val z = (HJ.mult metric.v y.val).val z at e
  rw [HJ.mult_apply, HJ.mult_apply] at e
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (volume_nonzero z)) e

def volumePower (n : ℕ) := (reducedVolume ^ n) spatialSeed

theorem volumePower_zero : volumePower 0 = spatialSeed := by rw [volumePower, pow_zero]; rfl

theorem volumePower_succ (n : ℕ) : volumePower (n+1) = reducedVolume (volumePower n) := by
  rw [volumePower, pow_succ', Module.End.mul_apply]
  rfl

theorem volumePower_apply (n : ℕ) (z : Q) :
    (volumePower n).val.val z = (region.calculus.value z metric.v : ℂ) ^ n := by
  induction n with
  | zero => rw [pow_zero, volumePower_zero]; exact HJ.seed_apply z
  | succ n ih =>
    rw [volumePower_succ, reducedVolume_apply]
    change (HJ.mult metric.v (volumePower n).val).val z = _
    rw [HJ.mult_apply, ih, pow_succ']

theorem volumePower_ne (n : ℕ) : volumePower n ≠ 0 := by
  intro h
  have e := volumePower_apply n (flat 0)
  rw [h] at e
  exact pow_ne_zero n (Complex.ofReal_ne_zero.mpr (volume_nonzero _)) e.symm

variable (u : Interaction) (Λ : ℝ)

/-- The potential commutes with multiplication, for every interaction. -/
private theorem kinetic_only :
    HJ.br (H u Λ 1) (HJ.mult metric.v) = HJ.br (HJ.gravK 1) (HJ.mult metric.v) := by
  rw [HJ.H_base, HJ.br, HJ.br, add_mul, mul_add, HJ.mult_comm]
  abel

theorem reduced_comm_apply (p : spatialKernel) :
    (comm (reducedH u Λ) reducedVolume p).val =
      HJ.br (H u Λ 1) (HJ.mult metric.v) p.val := rfl

theorem reduced_comm_seed :
    comm (reducedH u Λ) reducedVolume spatialSeed = 0 := by
  apply Subtype.ext
  rw [reduced_comm_apply, kinetic_only]
  exact HJ.gravK_mul 1 metric.v

theorem reduced_double :
    comm (W := ↥spatialKernel) (comm (W := ↥spatialKernel) (reducedH u Λ) reducedVolume) reducedVolume =
      (3/4 : ℂ) • reducedVolume := by
  have e := HJ.H_double_volume 0 1
  rw [HJ.H_br, smeared_one, ← kinetic_only u Λ] at e
  apply LinearMap.ext
  intro p
  apply Subtype.ext
  exact LinearMap.congr_fun e p.val

/-- Unbounded real eigenvalues of the commutator on actual nonzero
polynomial waves. The eigenvectors are the successive volume powers. -/
theorem volume_eigen (n : ℕ) :
    comm (reducedH u Λ) reducedVolume (volumePower n) =
      (((3/4 : ℝ) * n : ℝ) : ℂ) • volumePower n := by
  induction n with
  | zero => simpa only [volumePower_zero, Nat.cast_zero, mul_zero, Complex.ofReal_zero,
      zero_smul] using reduced_comm_seed u Λ
  | succ n ih =>
    have e := LinearMap.congr_fun (reduced_double u Λ) (volumePower n)
    rw [comm_apply, ih, map_smul, LinearMap.smul_apply] at e
    rw [volumePower_succ, sub_eq_iff_eq_add.mp e, ← add_smul, Nat.cast_succ,
      mul_add, mul_one, Complex.ofReal_add, add_comm]
    simp only [Complex.ofReal_div, Complex.ofReal_ofNat]

#print axioms volume_preserves
#print axioms reducedVolume_injective
#print axioms volumePower_apply
#print axioms volumePower_ne
#print axioms reduced_comm_apply
#print axioms reduced_comm_seed
#print axioms reduced_double
#print axioms volume_eigen
end ADM.Quantum.Dust
