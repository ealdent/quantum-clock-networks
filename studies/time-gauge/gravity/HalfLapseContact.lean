import HalfLapseBrackets
import HalfLapseOperators

/-!
# Contacts of the two volume powers

Varying the lapse weight changes which products give a constant.
The computations below use arbitrary independent smooth smearings.
-/
noncomputable section
namespace ADM.Quantum.Half
open TorusSpace Wheeler HJ Weight
set_option synthInstance.maxHeartbeats 195000
set_option maxHeartbeats 950000
variable (N f h : R) (z : Q)

theorem halfGamma_half :
    region.calculus.value z (halfGamma N (smearedHalf f) (smearedHalf h)) =
      (-3/32:ℝ) * region.calculus.value z (lapse (N*f*h)) := by
  rw [halfGamma_at,smearedHalf_gamma]
  change _ = (-3/32:ℝ) * avg (region.read z (lapse (N*f*h)))
  rw [read_lapse]
  congr 2
  ring

theorem halfGamma_volume :
    region.calculus.value z (halfGamma N (smearedVolume f) (smearedVolume h)) =
      (-3/8:ℝ) * region.calculus.value z (smearedHalf (N*f*h)) := by
  rw [halfGamma_at,normal,gamma_volume,volume_value]
  change _ = (-3/8:ℝ) * avg (region.read z (smearedHalf (N*f*h)))
  rw [smearedHalf,map_mul (region.read z),Region.read_const,← factor_volume,
    map_mul (region.read z),read_v]
  congr 2
  ring

private theorem mixed_density :
    N * region.read z factor * f * (h * halfWeight z) * (g z).v =
      (1/2:ℝ) • (N*f*h) := by
  rw [factor_eq,halfWeight,Algebra.smul_def]
  change _ = half R * (N*f*h)
  calc
    _ = (half R * (N*f*h)) * (region.read z halfDensityInv ^ 2 * (g z).v) := by ring
    _ = _ := by rw [inv_sq_volume,mul_one]

theorem halfGamma_volume_half :
    region.calculus.value z (halfGamma N (smearedVolume f) (smearedHalf h)) =
      (-3/16:ℝ) * avg (N*f*h) := by
  rw [halfGamma,((localNormal _ _ _).sym z).on_atom]
  change pairing (region.mom z (smearedVolume f))
    ((kernel (region.read z (lapse N))).A z (region.mom z (smearedHalf h))) = _
  rw [read_lapse,kernel_pairing,volume_mom,smearedHalf_mom,unpack_pack,unpack_pack,
    Symbol.test,volume_pair,mixed_density,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  change (-3/8:ℝ) * ((1/2:ℝ) * avg (N*f*h)) = _
  ring

theorem halfK_half :
    halfK N (mult (smearedHalf f) (atom (smearedHalf h))) =
      (3/16:ℂ) • atom (lapse (N*f*h)) := by
  rw [halfK_product]
  apply Subtype.ext
  funext q
  simp only [Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,atom_apply,halfGamma_half]
  push_cast
  ring

theorem halfK_volume :
    halfK N (mult (smearedVolume f) (atom (smearedVolume h))) =
      (3/4:ℂ) • atom (smearedHalf (N*f*h)) := by
  rw [halfK_product]
  apply Subtype.ext
  funext q
  simp only [Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,atom_apply,halfGamma_volume]
  push_cast
  ring

theorem halfK_volume_half :
    halfK N (mult (smearedVolume f) (atom (smearedHalf h))) =
      ((3/8:ℂ) * (avg (N*f*h):ℂ)) • seed := by
  rw [halfK_product]
  apply Subtype.ext
  funext q
  simp only [Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,atom_apply,
    halfGamma_volume_half,seed_apply,mul_one]
  push_cast
  ring

/-- A two-step identity from the volume test. Even a sign-changing
nonzero lapse yields a strictly positive real coefficient. -/
theorem iterated_volume :
    halfK N (mult metric.v (halfK N (mult metric.v (atom metric.v)))) =
      ((9/32:ℂ) * (avg (N^2):ℂ)) • seed := by
  have a := halfK_volume N 1 1
  have b := halfK_volume_half N 1 N
  rw [smeared_one,mul_one,mul_one] at a
  rw [smeared_one,mul_one,← pow_two] at b
  rw [a,map_smul,map_smul,b,smul_smul]
  congr 1
  ring

def wholeK (N : R) := localK (region.constant N * metric.w)
def wholeU (u : Interaction) (Λ : ℝ) (N : R) :=
  region.constant N * metric.w * energyDensity u Λ

theorem wholeH_base (u : Interaction) (Λ : ℝ) :
    wholeH u Λ N = wholeK N + mult (wholeU u Λ N) := localH_base u Λ _

theorem wholeH_seed (u : Interaction) (Λ : ℝ) :
    wholeH u Λ N seed = atom (wholeU u Λ N) := by
  have e : wholeK N seed = 0 := by
    apply Subtype.ext
    funext q
    rw [wholeK,localK_at,gravK_seed]
  rw [wholeH_base,LinearMap.add_apply,e,zero_add,mult_seed]

theorem wholeK_volume :
    wholeK N (mult (smearedVolume f) (atom (smearedVolume h))) =
      ((3/4:ℂ) * (avg (N*f*h):ℂ)) • seed := by
  apply Subtype.ext
  funext q
  rw [wholeK,localK_at,map_mul,Region.read_const,read_w]
  have e := gravK_mul_atom (N*(g q).w) (smearedVolume f) (smearedVolume h)
  rw [br_apply,gravK_atom,map_zero,sub_zero] at e
  rw [e]
  have v : N*(g q).w*f*h*(g q).v = N*f*h := by
    calc
      _ = (N*f*h) * ((g q).v * (g q).w) := by ring
      _ = _ := by rw [(g q).volume,mul_one]
  simp only [Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,atom_apply,
    normal,gamma_volume,volume_value,v,seed_apply,mul_one]
  push_cast
  ring

#print axioms halfGamma_half
#print axioms halfGamma_volume
#print axioms halfGamma_volume_half
#print axioms halfK_half
#print axioms halfK_volume
#print axioms halfK_volume_half
#print axioms iterated_volume
#print axioms wholeH_base
#print axioms wholeH_seed
#print axioms wholeK_volume
end ADM.Quantum.Half
