import ClockFlow.GroundBasis

/-! Covariance of the optimization and invariance of the answer. -/
noncomputable section
namespace ClockFlow.GroundRelation
open Matrix Finset Meter Flux
variable {I L : Type*} [DecidableEq I] [Fintype I] [Fintype L] [DecidableEq L]
  {R : Obs L} {G : Obs (L × I)} {v : L → ℂ}

def rotated (R : Obs L) (G : Obs (L × I)) : Obs (L × I) :=
  changeReg I R * G * (changeReg I R)ᴴ

theorem move_max (r : Reversible R) :
    Maximum (rotated R G) (R *ᵥ v) ↔ Maximum G v := by
  unfold Maximum rotated
  rw [invariant r,move_mass r]
  constructor
  · rintro ⟨a,b⟩
    refine ⟨a,fun w t => ?_⟩
    simpa only [move_mass r] using b (R *ᵥ w) ((invariant r w w).trans t)
  rintro ⟨a,b⟩
  refine ⟨a,fun w t => ?_⟩
  have e : R *ᵥ (Rᴴ *ᵥ w) = w := by rw [mulVec_mulVec,r.2,one_mulVec]
  have m := move_mass (I := I) r G (Rᴴ *ᵥ w)
  rw [e] at m
  rw [m]
  exact b _ ((invariant (R:=Rᴴ) (by simp [Reversible,r.1,r.2]) w w).trans t)

theorem move_partner (r : Reversible R) (G : Obs (L × I)) (v : L → ℂ) :
    partner (rotated R G) (port I (R *ᵥ v)) = changeReg I R * partner G (port I v) := by
  have a := (unitary_reg (I:=I) r).1
  rw [move_port,partner,rotated,flipSide,Matrix.sub_mul,Matrix.one_mul,
    Matrix.smul_mul,Matrix.mul_assoc _ (changeReg I R)ᴴ,
    ← Matrix.mul_assoc (changeReg I R)ᴴ,a,Matrix.one_mul,partner,flipSide,
    Matrix.sub_mul,Matrix.one_mul,Matrix.smul_mul,Matrix.mul_sub,Matrix.mul_smul,
    Matrix.mul_assoc]

omit [DecidableEq L] in
theorem reg_mix (R : Obs L) (Y : Matrix (L × I) I ℂ) (l : L) :
    fibre (changeReg I R * Y) l = ∑ k, R l k • fibre Y k := by
  ext i j : 1
  simp [fibre,Matrix.mul_apply,changeReg,Fintype.sum_prod_type,Matrix.sum_apply,
    one_apply,ite_mul]

omit [DecidableEq I] in
theorem mix_sum (r : Reversible R) (B : L → Obs I) (M : Obs I) :
    ∑ l, (∑ k, R l k • B k) * M * (∑ k, R l k • B k)ᴴ =
      ∑ k, B k * M * (B k)ᴴ := by
  simp only [conjTranspose_sum,conjTranspose_smul,Matrix.sum_mul,Matrix.mul_sum,
    Matrix.smul_mul,Matrix.mul_smul,Finset.smul_sum,smul_smul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  have a (j : L) : ∑ l, (starRingEnd ℂ) (R l i) * R l j = (1 : Obs L) i j := by
    rw [← r.1,Matrix.mul_apply]
    simp
  simp [← Finset.sum_smul,a,one_apply,ite_smul]

theorem move_decode (r : Reversible R) (G : Obs (L × I)) (v : L → ℂ) (M : Obs I) :
    decode (rotated R G) (R *ᵥ v) M = decode G v M := by
  unfold decode
  rw [move_partner r]
  simp only [reg_mix]
  exact mix_sum r _ M

end ClockFlow.GroundRelation
