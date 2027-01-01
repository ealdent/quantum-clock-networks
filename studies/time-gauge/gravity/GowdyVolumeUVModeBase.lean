import GowdyVolumeUVShortBase

/-! # Two opposite traveling modes on formal oscillator coefficients

Each matrix row below uses finitely many entries of its input. No
summability or domain choice enters these identities. -/
noncomputable section
namespace ADM.Gowdy.VolumeUV.Mode
open Complex (I)
open scoped ComplexConjugate
set_option maxHeartbeats 920000
set_option maxRecDepth 3200
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3200

abbrev Series := ℕ × ℕ → ℂ
abbrev Op := Module.End ℂ Series

def root (j : ℕ) : ℂ := Real.sqrt j

theorem root_zero : root 0 = 0 := by simp [root]

theorem root_sq (j : ℕ) : root j * root j = j := by
  rw [root,← pow_two,← Complex.ofReal_pow,Real.sq_sqrt (by positivity),Complex.ofReal_natCast]

private def shiftRow (u : ℕ × ℕ → ℂ) (s : ℕ × ℕ → ℕ × ℕ) : Op where
  toFun x p := u p * x (s p)
  map_add' x y := by ext p; simp [mul_add]
  map_smul' c x := by ext p; simp [mul_left_comm]

/-- Lowering in the positive traveling mode. -/
def bp : Op := shiftRow (fun p => root (p.1+1)) (fun p => (p.1+1,p.2))

/-- Lowering in the negative traveling mode. -/
def bm : Op := shiftRow (fun p => root (p.2+1)) (fun p => (p.1,p.2+1))

/-- Raising in the positive traveling mode. The zeroth row vanishes. -/
def bpStar : Op := shiftRow (fun p => root p.1) (fun p => (p.1-1,p.2))

/-- Raising in the negative traveling mode. The zeroth row vanishes. -/
def bmStar : Op := shiftRow (fun p => root p.2) (fun p => (p.1,p.2-1))

theorem bp_apply (x : Series) (i j : ℕ) :
    bp x (i,j) = root (i+1) * x (i+1,j) := rfl

theorem bm_apply (x : Series) (i j : ℕ) :
    bm x (i,j) = root (j+1) * x (i,j+1) := rfl

theorem bpStar_apply (x : Series) (i j : ℕ) :
    bpStar x (i,j) = root i * x (i-1,j) := rfl

theorem bmStar_apply (x : Series) (i j : ℕ) :
    bmStar x (i,j) = root j * x (i,j-1) := rfl

def Np : Op := bpStar * bp
def Nm : Op := bmStar * bm

theorem Np_apply (x : Series) (i j : ℕ) : Np x (i,j) = (i:ℂ) * x (i,j) := by
  rw [Np,Module.End.mul_apply,bpStar_apply,bp_apply]
  cases i with
  | zero => simp [root_zero]
  | succ i => rw [Nat.succ_sub_one,← mul_assoc,root_sq]

theorem Nm_apply (x : Series) (i j : ℕ) : Nm x (i,j) = (j:ℂ) * x (i,j) := by
  rw [Nm,Module.End.mul_apply,bmStar_apply,bm_apply]
  cases j with
  | zero => simp [root_zero]
  | succ j => rw [Nat.succ_sub_one,← mul_assoc,root_sq]

theorem bp_ccr : bp * bpStar = Np + 1 := by
  apply LinearMap.ext
  intro x
  funext ⟨i,j⟩
  rw [Module.End.mul_apply,bp_apply,bpStar_apply,Nat.add_sub_cancel,← mul_assoc,root_sq,
    LinearMap.add_apply,Module.End.one_apply,Pi.add_apply,Np_apply,Nat.cast_add,Nat.cast_one]
  ring

theorem bm_ccr : bm * bmStar = Nm + 1 := by
  apply LinearMap.ext
  intro x
  funext ⟨i,j⟩
  rw [Module.End.mul_apply,bm_apply,bmStar_apply,Nat.add_sub_cancel,← mul_assoc,root_sq,
    LinearMap.add_apply,Module.End.one_apply,Pi.add_apply,Nm_apply,Nat.cast_add,Nat.cast_one]
  ring

theorem lower_commute : bm * bp = bp * bm := by
  apply LinearMap.ext
  intro x
  funext ⟨i,j⟩
  simp only [Module.End.mul_apply,bm_apply,bp_apply]
  ring

theorem raise_commute : bmStar * bpStar = bpStar * bmStar := by
  apply LinearMap.ext
  intro x
  funext ⟨i,j⟩
  simp only [Module.End.mul_apply,bmStar_apply,bpStar_apply]
  ring

theorem lower_raise_commute : bm * bpStar = bpStar * bm := by
  apply LinearMap.ext
  intro x
  funext ⟨i,j⟩
  simp only [Module.End.mul_apply,bm_apply,bpStar_apply]
  ring

theorem raise_lower_commute : bmStar * bp = bp * bmStar := by
  apply LinearMap.ext
  intro x
  funext ⟨i,j⟩
  simp only [Module.End.mul_apply,bmStar_apply,bp_apply]
  ring

#print axioms Series
#print axioms Op
#print axioms root
#print axioms root_zero
#print axioms root_sq
#print axioms bp
#print axioms bm
#print axioms bpStar
#print axioms bmStar
#print axioms bp_apply
#print axioms bm_apply
#print axioms bpStar_apply
#print axioms bmStar_apply
#print axioms Np
#print axioms Nm
#print axioms Np_apply
#print axioms Nm_apply
#print axioms bp_ccr
#print axioms bm_ccr
#print axioms lower_commute
#print axioms raise_commute
#print axioms lower_raise_commute
#print axioms raise_lower_commute

end ADM.Gowdy.VolumeUV.Mode
