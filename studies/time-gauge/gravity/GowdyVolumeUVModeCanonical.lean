import GowdyVolumeUVModeBase

/-! # Real canonical pairs and the traveling basis

The convention is a_sin = i (b₊ − b₋) / √2. For this convention the
angular charge Q_cos P_sin − Q_sin P_cos is N₊ − N₋. -/
noncomputable section
namespace ADM.Gowdy.VolumeUV.Mode
open Complex (I)
open scoped ComplexConjugate
set_option maxHeartbeats 920000
set_option maxRecDepth 3200
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3200

def scale : ℂ := (Real.sqrt 2 : ℂ)⁻¹

theorem scale_sq : scale^2 = 1/2 := by
  rw [scale,inv_pow,← Complex.ofReal_pow,Real.sq_sqrt (by norm_num),Complex.ofReal_ofNat,
    one_div]

def Q (a ad : Op) : Op := scale • (a+ad)

def P (a ad : Op) : Op := (-I*scale) • (a-ad)

theorem P_def (a ad : Op) :
    P a ad = (I*(Real.sqrt 2:ℂ))⁻¹ • (a-ad) := by
  rw [P,scale,mul_inv,Complex.inv_I]

def harmonic (a ad : Op) : Op := P a ad * P a ad + Q a ad * Q a ad - 1

def dilation (a ad : Op) : Op := Q a ad * P a ad + P a ad * Q a ad

theorem harmonic_eq (a ad : Op) :
    harmonic a ad = a*ad + ad*a - 1 := by
  unfold harmonic
  congr 1
  apply LinearMap.ext
  intro x
  funext p
  simp only [P,Q,
    Module.End.mul_apply,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,
    map_add,map_sub,map_smul,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring_nf
  simp only [Complex.I_sq,scale_sq]
  ring

theorem dilation_eq (a ad : Op) :
    dilation a ad = I • (ad*ad - a*a) := by
  apply LinearMap.ext
  intro x
  funext p
  simp only [dilation,Q,P,
    Module.End.mul_apply,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,
    map_add,map_sub,map_smul,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring_nf
  simp only [scale_sq]
  ring

def aCos : Op := scale • (bp+bm)
def aCosStar : Op := scale • (bpStar+bmStar)
def aSin : Op := (I*scale) • (bp-bm)
def aSinStar : Op := (-I*scale) • (bpStar-bmStar)

theorem harmonic_sum :
    harmonic aCos aCosStar + harmonic aSin aSinStar = (2:ℂ) • (Np+Nm) := by
  rw [harmonic_eq,harmonic_eq]
  have h : aCos * aCosStar + aCosStar * aCos + (aSin * aSinStar + aSinStar * aSin) =
      bp * bpStar + bm * bmStar + (bpStar * bp + bmStar * bm) := by
    apply LinearMap.ext
    intro x
    funext p
    simp only [aCos,aCosStar,aSin,aSinStar,
      Module.End.mul_apply,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,
      map_add,map_sub,map_smul,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring_nf
    simp only [scale_sq,Complex.I_sq]
    ring
  rw [sub_add_sub_comm,h,bp_ccr,bm_ccr,← Np,← Nm]
  rw [two_smul]
  abel

theorem dilation_sum :
    dilation aCos aCosStar + dilation aSin aSinStar =
      (2*I) • (bpStar * bmStar - bp * bm) := by
  rw [dilation_eq,dilation_eq,← smul_add,sub_add_sub_comm]
  have h : aCosStar * aCosStar + aSinStar * aSinStar =
      bpStar * bmStar + bmStar * bpStar := by
    apply LinearMap.ext
    intro x
    funext p
    simp only [aCosStar,aSinStar,
      Module.End.mul_apply,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,
      map_add,map_sub,map_smul,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring_nf
    simp only [scale_sq,Complex.I_sq]
    ring
  have g : aCos * aCos + aSin * aSin = bp * bm + bm * bp := by
    apply LinearMap.ext
    intro x
    funext p
    simp only [aCos,aSin,
      Module.End.mul_apply,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,
      map_add,map_sub,map_smul,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring_nf
    simp only [scale_sq,Complex.I_sq]
    ring
  rw [h,g,raise_commute,lower_commute,mul_comm (2:ℂ),mul_smul,two_smul,add_sub_add_comm]

#print axioms scale
#print axioms scale_sq
#print axioms Q
#print axioms P
#print axioms P_def
#print axioms harmonic
#print axioms dilation
#print axioms harmonic_eq
#print axioms dilation_eq
#print axioms aCos
#print axioms aCosStar
#print axioms aSin
#print axioms aSinStar
#print axioms harmonic_sum
#print axioms dilation_sum

end ADM.Gowdy.VolumeUV.Mode
