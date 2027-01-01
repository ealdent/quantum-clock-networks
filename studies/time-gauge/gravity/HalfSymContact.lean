import HalfLapseContact

/-!
# Central operator identity for the half-density lapse

The nested bracket is a scalar multiple of the identity on all waves.
All three volume smearings and the two normal smearings may be different.
-/
noncomputable section
namespace ADM.Quantum.Half
open TorusSpace Wheeler HJ Weight
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 830000

def coef (N : R) : ℝ := (9/32:ℝ) * avg (N^2)

theorem coef_pos {N : R} (hN : N ≠ 0) : 0 < coef N :=
  mul_pos (by norm_num) (lapse_square_pos hN)

variable (u : Interaction) (Λ : ℝ) (N M f g h : R)

def C (u : Interaction) (Λ : ℝ) (N : R) := br (halfH u Λ N) (mult metric.v)

theorem halfH_br (a : L) : br (halfH u Λ N) (mult a) = br (halfK N) (mult a) := by
  rw [halfH_base,br,br,add_mul,mul_add,mult_comm]
  abel

theorem C_seed : C u Λ N seed = 0 := by
  rw [C,halfH_br,br_apply,mult_seed,halfK_seed,halfK_atom,map_zero,sub_zero]

theorem br_VV :
    br (br (halfH u Λ N) (mult (smearedVolume f))) (mult (smearedVolume g)) =
      (3/4:ℂ) • mult (smearedHalf (N*f*g)) := by
  rw [halfH_br,halfK_double]
  apply LinearMap.ext
  intro p
  apply Subtype.ext
  funext z
  simp only [LinearMap.smul_apply,Submodule.coe_smul_of_tower,Pi.smul_apply,
    smul_eq_mul,mult_apply,halfGamma_volume]
  push_cast
  ring

theorem br_VY :
    br (br (halfH u Λ N) (mult (smearedVolume f))) (mult (smearedHalf g)) =
      ((3/8:ℂ) * (avg (N*f*g):ℂ)) • (1 : Module.End ℂ Wave) := by
  rw [halfH_br,halfK_double]
  apply LinearMap.ext
  intro p
  apply Subtype.ext
  funext z
  simp only [LinearMap.smul_apply,Submodule.coe_smul_of_tower,Pi.smul_apply,
    smul_eq_mul,mult_apply,halfGamma_volume_half,Module.End.one_apply]
  push_cast
  ring

theorem nested_smeared :
    br (br (halfH u Λ N) (mult (smearedVolume f)))
        (br (br (halfH u Λ M) (mult (smearedVolume g))) (mult (smearedVolume h))) =
      ((9/32:ℂ) * (avg (N*f*(M*g*h)):ℂ)) • (1 : Module.End ℂ Wave) := by
  rw [br_VV]
  have e (A B : Module.End ℂ Wave) (r : ℂ) : br A (r • B) = r • br A B := by
    apply LinearMap.ext
    intro p
    rw [br_apply,LinearMap.smul_apply,LinearMap.smul_apply,map_smul,LinearMap.smul_apply,
      br_apply,_root_.smul_sub]
  rw [e,br_VY,smul_smul]
  congr 1
  ring

theorem C_volume : br (C u Λ N) (mult metric.v) = (3/4:ℂ) • mult (smearedHalf N) := by
  simpa only [smeared_one,mul_one] using br_VV u Λ N 1 1

theorem nested : br (C u Λ N) (br (C u Λ N) (mult metric.v)) =
    (coef N : ℂ) • (1 : Module.End ℂ Wave) := by
  simpa only [C,smeared_one,mul_one,coef,pow_two,Complex.ofReal_mul,Complex.ofReal_div,
    Complex.ofReal_ofNat] using nested_smeared u Λ N N 1 1 1

theorem C_sq_volume : C u Λ N (C u Λ N (atom metric.v)) = (coef N : ℂ) • seed := by
  have e := congrArg (fun A : Module.End ℂ Wave => A seed) (nested u Λ N)
  simpa only [br_apply,C_seed,mult_seed,map_zero,sub_zero,LinearMap.smul_apply,
    Module.End.one_apply] using e

#print axioms coef_pos
#print axioms halfH_br
#print axioms C_seed
#print axioms br_VV
#print axioms br_VY
#print axioms nested_smeared
#print axioms C_volume
#print axioms nested
#print axioms C_sq_volume
end ADM.Quantum.Half
