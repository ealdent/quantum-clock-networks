import LieCompressCanonical

/-! # Finite oscillator matrices for a counterexample with bounded second moments -/
noncomputable section
namespace ADM.Quantum.LieCompress
open Matrix
open scoped BigOperators Matrix ComplexConjugate
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 2500

namespace Oscillator
abbrev Level (d : ℕ) := Fin (d+1)

/-- The upper cutoff is level d. -/
def lower (d : ℕ) : Mat (Level d) := Matrix.of fun i j =>
  if i.val + 1 = j.val then (Real.sqrt j.val : ℂ) else 0

/-- A phase choice with unit vacuum variance sum and no irrational factors. -/
def coef : Bool → ℂ
  | false => (1 + Complex.I)/2
  | true => (1 - Complex.I)/2

def quad (d : ℕ) (a : Bool) : Mat (Level d) :=
  coef a • lower d + coef (!a) • (lower d)ᴴ

theorem quad_hermitian (d : ℕ) (a : Bool) : (quad d a).IsHermitian := by
  have hc (i) : star (coef i) = coef (!i) := by
    cases i <;> simp [coef,sub_eq_add_neg]
  rw [IsHermitian,quad,conjTranspose_add,conjTranspose_smul,conjTranspose_smul,
    conjTranspose_conjTranspose,hc,hc,Bool.not_not,add_comm]

variable {d : ℕ}

theorem band (a : Bool) (i j : Level d) (h : quad d a i j ≠ 0) : i.val ≤ j.val + 1 := by
  by_contra! h'
  apply h
  simp [quad,lower,show i.val+1 ≠ j.val by omega,show j.val+1 ≠ i.val by omega]

private theorem lower_upper (i j : Level d) (hj : j.val < d) :
    (lower d * (lower d)ᴴ) i j = (j.val+1 : ℂ) * (1 : Mat (Level d)) i j := by
  let k : Level d := ⟨j.val+1,by omega⟩
  rw [Matrix.mul_apply,Finset.sum_eq_single k]
  · have hk : k.val = j.val+1 := rfl
    have he : i.val+1 = j.val+1 ↔ i = j := by simp [Fin.ext_iff]
    simp only [lower,Matrix.one_apply,conjTranspose_apply,of_apply,hk,he,if_true,Complex.star_def,
      Complex.conj_ofReal]
    split
    · rw [mul_one,← Complex.ofReal_mul,← sq,Real.sq_sqrt (by positivity)]
      push_cast
      rfl
    simp
  · intro l _ hl
    have hn : j.val+1 ≠ l.val := by intro he;exact hl (Fin.ext he.symm)
    simp [lower,hn]
  simp

private theorem upper_lower (i j : Level d) :
    ((lower d)ᴴ * lower d) i j = (j.val : ℂ) * (1 : Mat (Level d)) i j := by
  by_cases hj : j.val = 0
  · simp [Matrix.mul_apply,lower,hj]
  let k : Level d := ⟨j.val-1,by omega⟩
  rw [Matrix.mul_apply,Finset.sum_eq_single k]
  · have hk : k.val+1 = j.val := by unfold k; simp;omega
    have he : j.val = i.val ↔ i = j := by simp [Fin.ext_iff,eq_comm]
    simp only [lower,Matrix.one_apply,conjTranspose_apply,of_apply,hk,he,if_true]
    split
    · rename_i e
      rw [e,Complex.star_def,Complex.conj_ofReal,mul_one,← Complex.ofReal_mul,← sq,
        Real.sq_sqrt (by positivity),Complex.ofReal_natCast]
    simp
  · intro l _ hl
    have hn : l.val+1 ≠ j.val := by
      intro he
      apply hl
      exact Fin.ext (show l.val = j.val - 1 by omega)
    simp [lower,hn]
  simp

theorem local_commutator (i j : Level d) (hj : j.val < d) :
    (lower d * (lower d)ᴴ - (lower d)ᴴ * lower d) i j = (1 : Mat (Level d)) i j := by
  rw [Matrix.sub_apply,lower_upper i j hj,upper_lower]
  ring

theorem vacuum_zero (a : Bool) (d : ℕ) : quad d a 0 0 = 0 := by simp [quad,lower]

def covariance (a b : Bool) : ℂ := coef a * coef (!b)

theorem vacuum_pair (a b : Bool) (hd : 0 < d) :
    (quad d a * quad d b) 0 0 = covariance a b := by
  have hl (i : Level d) : lower d i 0 = 0 := by simp [lower]
  have h₁ (M : Mat (Level d)) : (M * lower d) 0 0 = 0 := by simp [Matrix.mul_apply,hl]
  have h₂ (M : Mat (Level d)) : ((lower d)ᴴ * M) 0 0 = 0 := by simp [Matrix.mul_apply,hl]
  simp only [quad,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.add_apply,smul_apply,smul_eq_mul,h₁,h₂,lower_upper 0 0 hd,Matrix.one_apply,
    Fin.val_zero,Nat.cast_zero,if_true,zero_add,mul_one,mul_zero,add_zero,covariance]
  rw [mul_comm]

def charge (a b : Bool) := covariance a b - covariance b a

theorem quad_comm (a b : Bool) (d : ℕ) :
    quad d a * quad d b - quad d b * quad d a =
      charge a b • (lower d * (lower d)ᴴ - (lower d)ᴴ * lower d) := by
  simp only [quad,charge,covariance,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul]
  module

theorem covariance_table (a b : Bool) :
    covariance a b = if a = b then 1/2 else if a = false then Complex.I/2 else -Complex.I/2 := by
  cases a <;> cases b <;> apply Complex.ext <;> norm_num [covariance,coef,div_eq_mul_inv]

#print axioms Level
#print axioms lower
#print axioms coef
#print axioms quad
#print axioms quad_hermitian
#print axioms band
#print axioms local_commutator
#print axioms vacuum_zero
#print axioms covariance
#print axioms vacuum_pair
#print axioms charge
#print axioms quad_comm
#print axioms covariance_table
end Oscillator
end ADM.Quantum.LieCompress
