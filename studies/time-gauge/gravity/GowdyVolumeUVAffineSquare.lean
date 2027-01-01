import GowdyVolumeUVShearBase

/-! # The centered sum of the two canonical coordinate squares

All identities here are on formal coefficient arrays. The number
operators and the simultaneous creation and annihilation terms preserve
the charge, including the zero-charge diagonal.
-/

noncomputable section
namespace ADM.Gowdy.VolumeUV.Mode
open scoped ComplexConjugate
set_option maxHeartbeats 920000
set_option maxRecDepth 3200
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3200

def square : Op := Q aCos aCosStar ^ 2 + Q aSin aSinStar ^ 2 - 1

private theorem pair_squares (A B : Op) (s : ℂ) (hs : s^2 = -1) :
    (scale • (A+B)) ^ 2 + ((s*scale) • (A-B)) ^ 2 = A*B + B*A := by
  apply LinearMap.ext
  intro x
  funext p
  simp only [pow_two,Module.End.mul_apply,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,
    map_add,map_sub,map_smul,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring_nf
  simp only [scale_sq,hs]
  ring

private theorem decompose_square (a ad : Op) :
    Q a ad ^ 2 = (1/2:ℂ) • (harmonic a ad + 1 + (a^2 + ad^2)) := by
  rw [Q,harmonic_eq,sub_add_cancel,pow_two,smul_mul_assoc,mul_smul_comm,
    smul_smul,← pow_two,scale_sq,pow_two,pow_two,add_mul,mul_add,mul_add]
  congr 1
  abel

theorem square_eq : square = Np + Nm + bpStar*bmStar + bp*bm := by
  have ha : aCos^2 + aSin^2 = bp*bm + bm*bp :=
    pair_squares bp bm Complex.I Complex.I_sq
  have hb : aCosStar^2 + aSinStar^2 = bpStar*bmStar + bmStar*bpStar :=
    pair_squares bpStar bmStar (-Complex.I) (by rw [neg_sq,Complex.I_sq])
  have hc :
      (harmonic aCos aCosStar + 1 + (aCos^2 + aCosStar^2)) +
      (harmonic aSin aSinStar + 1 + (aSin^2 + aSinStar^2)) =
      harmonic aCos aCosStar + harmonic aSin aSinStar +
        (aCos^2 + aSin^2) + (aCosStar^2 + aSinStar^2) + 1 + 1 := by abel
  rw [square,decompose_square,decompose_square,← smul_add,hc,harmonic_sum,ha,hb,
    lower_commute,raise_commute]
  apply LinearMap.ext
  intro x
  funext p
  simp only [LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,
    Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem square_apply (x : Series) (i j : ℕ) :
    square x (i,j) = ((i:ℂ)+j) * x (i,j) + root i * root j * x (i-1,j-1) +
      root (i+1) * root (j+1) * x (i+1,j+1) := by
  rw [square_eq]
  simp only [Module.End.mul_apply,LinearMap.add_apply,Pi.add_apply,Np_apply,Nm_apply,
    bpStar_apply,bmStar_apply,bp_apply,bm_apply]
  ring

theorem square_charge : square * charge = charge * square := by
  apply LinearMap.ext
  intro x
  funext ⟨i,j⟩
  simp only [Module.End.mul_apply,square_apply,charge_apply]
  cases i <;> cases j <;> simp [root_zero] <;> ring

theorem square_balanced {x : Series} (hx : Balanced x) : Balanced (square x) := by
  rw [← charge_zero_iff,← Module.End.mul_apply,← square_charge,Module.End.mul_apply,
    (charge_zero_iff _).mpr hx,map_zero]

theorem square_row (x : ℕ → ℂ) (j : ℕ) :
    square (diagonal x) (j,j) =
      2*(j:ℂ)*x j + (j:ℂ)*x (j-1) + ((j:ℂ)+1)*x (j+1) := by
  rw [square_apply,root_sq,root_sq,diagonal_apply,diagonal_apply,diagonal_apply,
    Nat.cast_add,Nat.cast_one]
  ring

theorem square_diagonal (x : ℕ → ℂ) :
    square (diagonal x) =
      diagonal (fun j => 2*(j:ℂ)*x j + (j:ℂ)*x (j-1) + ((j:ℂ)+1)*x (j+1)) := by
  funext ⟨i,j⟩
  by_cases he : i = j
  · subst j
    rw [diagonal_apply,square_row]
  · rw [square_balanced (diagonal_balanced _) i j he,diagonal_balanced _ i j he]

#print axioms square
#print axioms square_eq
#print axioms square_apply
#print axioms square_charge
#print axioms square_balanced
#print axioms square_row
#print axioms square_diagonal

end ADM.Gowdy.VolumeUV.Mode
