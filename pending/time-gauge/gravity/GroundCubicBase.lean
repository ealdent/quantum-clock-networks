import OrderFamilyLifted

/-! # The cubic source and its inverse at relative grade three

The source in the unit proper lapse is an integrated cubic. Its kinetic
contraction vanishes because it is one local insertion. -/
noncomputable section
namespace ADM.Quantum.Response.Order.Family
open TorusSpace Wheeler HJ Retarded
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2200
set_option maxHeartbeats 1200000
variable {B : Theory}

def cubicWave : Wave := atom (metric.v * scalar^3)

def cubicCoeff (B : Theory) : ℂ :=
  (-(B.b:ℂ)/6) / (3*(B.m:ℂ) + Complex.I*(rateH B.c:ℂ))

theorem cubic_at (z : Q) :
    cubicWave.val z = (avg ((g z).v * (phi z)^3) : ℂ) := by
  rw [cubicWave,atom_apply]
  change (avg (region.read z (metric.v * scalar^3)) : ℂ) = _
  rw [map_mul (region.read z),map_pow (region.read z),read_v,read_scalar]

theorem cubic_joint : Joint 3 3 cubicWave := by
  constructor
  · intro t
    apply Subtype.ext
    funext z
    have e (y : Q) : (g y).v * phi y ^ 3 = (sigma y * phi y)^2 * phi y := by
      rw [← sigma_sq]
      ring
    rw [pre_at,w_smul,cubic_at,cubic_at,e,e,path_channel,path_phi,mul_smul_comm,
      map_smul,smul_eq_mul,Complex.ofReal_mul,character,
      show (-1/3:ℝ)*(↑(3:ℤ) : ℝ)*t = -t by push_cast; ring]
    rfl
  · intro t
    apply Subtype.ext
    funext z
    rw [rho_eval,w_smul,cubic_at,cubic_at,rescalar_metric,rescalar_phi,smul_pow,
      mul_smul_comm,map_smul,smul_eq_mul,Complex.ofReal_mul,character,one_mul,
      show (↑(3:ℤ) : ℝ)*t = (↑(3:ℕ) : ℝ)*t by norm_num,ex,Real.exp_nat_mul]

theorem cubic_pure (B : Theory) : Pure (ground B) 3 3 (constantWave cubicWave) := by
  refine ⟨Submodule.mem_top, fun j => ?_⟩
  rw [ground_base,zero_add]
  exact cubic_joint

theorem cubic_kinetic : scalarK cubicWave = 0 := by
  apply Subtype.ext
  funext z
  rw [scalarK_at,cubicWave,kinetic_atom]

theorem cubic_weight (B : Theory) :
    mu (ground B) 3 3 = 3*(B.m:ℂ) + Complex.I*(rateH B.c:ℂ) := by
  rw [mu,show (ground B).offset = 0 from rfl,weight]
  push_cast
  ring

theorem cubicCoeff_ne (B : Theory) (hb : B.b ≠ 0) : cubicCoeff B ≠ 0 := by
  rw [cubicCoeff,← cubic_weight]
  exact div_ne_zero (div_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hb))
    (by norm_num)) (weight_nonzero _ (by norm_num) _)

theorem cubic_source (B : Theory) :
    readout (third B) 1 (constantWave seed) =
      view (((B.b:ℂ)/6) • constantWave cubicWave) := by
  funext j z
  change (third B (1*sigma z) seed).val z = (((B.b:ℂ)/6) • cubicWave).val z
  rw [third,correct,one_mul,cubic,tilt_coeff,coeffOp,LinearMap.smul_apply,mult_seed,
    w_smul,w_smul,cubicWave,atom_apply,atom_apply,monomial]
  have e : region.calculus.value z (Weight.smearedHalf (sigma z) * scalar^3) =
      region.calculus.value z (metric.v * scalar^3) := by
    change avg (region.read z _) = avg (region.read z _)
    rw [map_mul (region.read z),map_mul (region.read z),read_smeared,read_v]
  rw [e]
  push_cast
  rfl

theorem cubic_inverse (B : Theory) :
    Small (ground B) 4 (U[B] (cubicCoeff B • constantWave cubicWave) +
      ((B.b:ℂ)/6) • constantWave cubicWave) := by
  have h := ((cubic_pure B).equation.scale (cubicCoeff B)).weaken (by norm_num : (4:ℤ) ≤ 3+2)
  have k : act scalarK (constantWave cubicWave) = 0 := funext fun _ => cubic_kinetic
  have e : cubicCoeff B * mu (ground B) 3 3 = -((B.b:ℂ)/6) := by
    rw [cubicCoeff,← cubic_weight,div_mul_cancel₀ _ (weight_nonzero _ (by norm_num) _),neg_div]
  rw [k,zero_add,smul_sub,smul_smul,e] at h
  rw [map_smul]
  convert h using 1
  module

#print axioms cubic_joint
#print axioms cubicCoeff_ne
#print axioms cubic_source
#print axioms cubic_inverse

end ADM.Quantum.Response.Order.Family
