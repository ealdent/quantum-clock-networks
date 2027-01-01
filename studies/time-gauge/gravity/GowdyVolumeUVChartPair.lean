import GowdyVolumeUVChartBase

/-! # The two real quadratures and the vacuum contribution

These are identities of formal coefficients in the existing traveling
mode basis. The old oscillator energy has its unit vacuum term removed
in each real mode. The extra squared-position term is kept intact so
that its vacuum coefficient can be read off explicitly. -/
noncomputable section
namespace ADM.Gowdy.VolumeUV.Scale
open Real Back Cross.VolumeMovingForm
open scoped Interval
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 920000
set_option maxRecDepth 3000

open Mode
open Complex (I)

def positionPair : Op :=
  Q aCos aCosStar * Q aCos aCosStar + Q aSin aSinStar * Q aSin aSinStar

theorem positionPair_eq :
    positionPair = Np + Nm + 1 + (bpStar * bmStar + bp * bm) := by
  have hup (x : Series) : bp (bpStar x) = bpStar (bp x) + x :=
    DFunLike.congr_fun bp_ccr x
  have hum (x : Series) : bm (bmStar x) = bmStar (bm x) + x :=
    DFunLike.congr_fun bm_ccr x
  have hbb (x : Series) : bm (bp x) = bp (bm x) := DFunLike.congr_fun lower_commute x
  have hss (x : Series) : bmStar (bpStar x) = bpStar (bmStar x) :=
    DFunLike.congr_fun raise_commute x
  have h4 : scale^4 = 1/4 := by
    rw [show (4:ℕ) = 2*2 by rfl, pow_mul, scale_sq]
    norm_num
  apply LinearMap.ext
  intro x
  funext p
  simp only [positionPair, Q, aCos, aCosStar, aSin, aSinStar, Np, Nm, hup, hum, hbb, hss,
    Module.End.mul_apply, Module.End.one_apply, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, map_add, map_sub, map_smul, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul]
  ring_nf
  simp only [h4, Complex.I_sq]
  ring

theorem positionPair_vacuum : positionPair (embed ground.val) (0,0) = 1 := by
  rw [positionPair_eq]
  simp only [LinearMap.add_apply, Module.End.one_apply, Module.End.mul_apply,
    Pi.add_apply, Np_apply, Nm_apply, bp_apply, bm_apply, bpStar_apply, bmStar_apply]
  simp [root_zero, embed, Mode.diagonal_apply, ground, ket_apply]

/-- The sheared Hamiltonian before normal ordering the extra term. -/
def pairHamiltonian (k : ℝ) (n : ℕ) (b : ℝ) : Op :=
  ((2*π*((n:ℝ)+1)*exp b/k : ℝ):ℂ) • (harmonic aCos aCosStar + harmonic aSin aSinStar) +
    ((g k b (n+1) / 4 : ℝ):ℂ) • positionPair

/-- Compare with the signed phase convention in the original pair flow. -/
theorem correction_eq (k : ℝ) (n : ℕ) (b : ℝ) :
    correction k n b = g k b (n+1)/4 := by
  rw [g_omega, correction, shearRate]
  ring

theorem pairHamiltonian_eq (k : ℝ) (n : ℕ) (b : ℝ) :
    pairHamiltonian k n b = ((omega k n:ℂ)*(exp b:ℂ)/2) • (Np+Nm) +
      (correction k n b:ℂ) • (Np + Nm + 1 + (bpStar * bmStar + bp * bm)) := by
  rw [pairHamiltonian, harmonic_sum, smul_smul, positionPair_eq, correction_eq]
  congr 2
  rw [omega]
  push_cast
  ring

theorem vacuum_pair (k : ℝ) (n : ℕ) (b : ℝ) :
    pairHamiltonian k n b (embed ground.val) (0,0) = (correction k n b:ℂ) := by
  rw [pairHamiltonian, harmonic_sum]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Np_apply, Nm_apply, positionPair_vacuum, Nat.cast_zero,
    zero_mul, add_zero, mul_zero, zero_add, mul_one, correction_eq]

theorem pairHamiltonian_charge (k : ℝ) (n : ℕ) (b : ℝ) :
    pairHamiltonian k n b * Mode.charge = Mode.charge * pairHamiltonian k n b := by
  have hp : bpStar*bmStar * Mode.charge = Mode.charge * (bpStar*bmStar) := by
    apply LinearMap.ext
    intro x
    funext ⟨i,j⟩
    simp only [Module.End.mul_apply, bpStar_apply, bmStar_apply, charge_apply]
    cases i <;> cases j <;> simp [root_zero]
    ring
  have hm : bp*bm * Mode.charge = Mode.charge * (bp*bm) := by
    apply LinearMap.ext
    intro x
    funext ⟨i,j⟩
    simp only [Module.End.mul_apply, bp_apply, bm_apply, charge_apply, Nat.cast_add, Nat.cast_one]
    ring
  have hn : (Np+Nm) * Mode.charge = Mode.charge * (Np+Nm) := by
    apply LinearMap.ext
    intro x
    funext ⟨i,j⟩
    simp only [Module.End.mul_apply, LinearMap.add_apply, Pi.add_apply, Np_apply, Nm_apply, charge_apply]
    ring
  have he : positionPair * Mode.charge = Mode.charge * positionPair := by
    rw [positionPair_eq, add_mul, mul_add, add_mul, mul_add, add_mul (bpStar * bmStar), mul_add Mode.charge (bpStar * bmStar),
      one_mul, mul_one, hn, hp, hm]
  rw [pairHamiltonian, harmonic_sum, smul_smul, add_mul, mul_add Mode.charge, smul_mul_assoc,
    smul_mul_assoc, mul_smul_comm, mul_smul_comm, hn, he]

#print axioms positionPair
#print axioms positionPair_eq
#print axioms positionPair_vacuum
#print axioms pairHamiltonian
#print axioms correction_eq
#print axioms pairHamiltonian_eq
#print axioms vacuum_pair
#print axioms pairHamiltonian_charge

end ADM.Gowdy.VolumeUV.Scale
