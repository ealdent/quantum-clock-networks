import GowdyVolumeUVModeCanonical

/-! # Translation charge and the real-mode Hamiltonian -/
noncomputable section
namespace ADM.Gowdy.VolumeUV.Mode
open Complex (I)
open scoped ComplexConjugate
set_option maxHeartbeats 920000
set_option maxRecDepth 3200
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3200

/-- Infinitesimal rotation of the two real modes, without the wave number. -/
def charge : Op :=
  Q aCos aCosStar * P aSin aSinStar - Q aSin aSinStar * P aCos aCosStar

theorem charge_eq : charge = Np - Nm := by
  have hup (x : Series) : bp (bpStar x) = bpStar (bp x) + x :=
    DFunLike.congr_fun bp_ccr x
  have hum (x : Series) : bm (bmStar x) = bmStar (bm x) + x :=
    DFunLike.congr_fun bm_ccr x
  have hbb (x : Series) : bm (bp x) = bp (bm x) := DFunLike.congr_fun lower_commute x
  have hss (x : Series) : bmStar (bpStar x) = bpStar (bmStar x) :=
    DFunLike.congr_fun raise_commute x
  have h4 : scale^4 = 1/4 := by
    rw [show (4:ℕ) = 2*2 by rfl,pow_mul,scale_sq]
    norm_num
  apply LinearMap.ext
  intro x
  funext p
  simp only [charge,Q,P,aCos,aCosStar,aSin,aSinStar,Np,Nm,hup,hum,hbb,hss,
    Module.End.mul_apply,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,
    map_add,map_sub,map_smul,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring_nf
  simp only [h4,Complex.I_sq]
  ring

theorem charge_apply (x : Series) (i j : ℕ) :
    charge x (i,j) = ((i:ℂ)-j)*x (i,j) := by
  rw [charge_eq,LinearMap.sub_apply,Pi.sub_apply,Np_apply,Nm_apply,sub_mul]

/-- The vacuum subtraction occurs separately in each of the two harmonics.
The dilation term uses symmetric ordering. -/
def H (k : ℝ) (n : ℕ) (b : ℝ) : Op :=
  ((2*Real.pi*((n:ℝ)+1)*Real.exp b/k : ℝ):ℂ) •
    (harmonic aCos aCosStar + harmonic aSin aSinStar) +
  (1/4:ℂ) • (dilation aCos aCosStar + dilation aSin aSinStar)

theorem H_eq (k : ℝ) (n : ℕ) (b : ℝ) :
    H k n b =
      ((omega k n:ℂ)*(Real.exp b:ℂ)/2) • (Np+Nm) +
      (I/2) • (bpStar*bmStar - bp*bm) := by
  rw [H,harmonic_sum,dilation_sum,smul_smul,smul_smul]
  congr 2
  · rw [omega]
    push_cast
    ring
  · ring

theorem generator_apply (k : ℝ) (n : ℕ) (b : ℝ) (x : Series) (i j : ℕ) :
    ((-I) • H k n b) x (i,j) =
      root i * root j / 2 * x (i-1,j-1) - root (i+1) * root (j+1) / 2 * x (i+1,j+1) -
      I * ((i:ℂ)+j) * (omega k n:ℂ) * (Real.exp b:ℂ) / 2 * x (i,j) := by
  rw [H_eq]
  simp only [LinearMap.smul_apply,LinearMap.add_apply,LinearMap.sub_apply,Module.End.mul_apply,
    Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul,Np_apply,Nm_apply,bpStar_apply,
    bmStar_apply,bp_apply,bm_apply]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- The generator commutes with the translation constraint before restriction. -/
theorem H_charge (k : ℝ) (n : ℕ) (b : ℝ) :
    H k n b * charge = charge * H k n b := by
  have hp : bpStar*bmStar * charge = charge * (bpStar*bmStar) := by
    apply LinearMap.ext
    intro x
    funext ⟨i,j⟩
    simp only [Module.End.mul_apply,bpStar_apply,bmStar_apply,charge_apply]
    cases i <;> cases j <;> simp [root_zero]
    ring
  have hm : bp*bm * charge = charge * (bp*bm) := by
    apply LinearMap.ext
    intro x
    funext ⟨i,j⟩
    simp only [Module.End.mul_apply,bp_apply,bm_apply,charge_apply,Nat.cast_add,Nat.cast_one]
    ring
  have hn : (Np+Nm) * charge = charge * (Np+Nm) := by
    apply LinearMap.ext
    intro x
    funext ⟨i,j⟩
    simp only [Module.End.mul_apply,LinearMap.add_apply,Pi.add_apply,Np_apply,Nm_apply,charge_apply]
    ring
  rw [H_eq,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,smul_mul_assoc,mul_smul_comm,
    sub_mul,mul_sub,hp,hm,hn]

#print axioms charge
#print axioms charge_eq
#print axioms charge_apply
#print axioms H
#print axioms H_eq
#print axioms generator_apply
#print axioms H_charge

end ADM.Gowdy.VolumeUV.Mode
