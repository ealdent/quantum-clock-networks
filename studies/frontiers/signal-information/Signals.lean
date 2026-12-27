import Frontiers.signal_information.extensions.Polar

/-! Form the single block density matrix from an actual ensemble.
The eigenbases may depend on each label independently. -/
namespace SignalRead
open SignalInfo Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
noncomputable section

structure Ensemble (n : ℕ) (E : Type) [Fintype E] [DecidableEq E] where
  state : Fin n → CMat E
  ps : ∀ i, (state i).PosSemidef
  tr : ∀ i, (state i).trace = 1

namespace Ensemble
variable {n : ℕ} {E : Type} [Fintype E] [DecidableEq E]
variable (R : Ensemble n E)

def mix (p : Fin n → ℝ) := ∑ i, (p i:ℂ) • R.state i

def basis (i : Fin n) : Frame E := (R.ps i).isHermitian.eigenvectorUnitary
def weights (i : Fin n) := (R.ps i).isHermitian.eigenvalues
def amp (i : Fin n) : CMat E := CFC.sqrt (R.state i) * (R.basis i).val

theorem wt (i : Fin n) (a : E) : 0 ≤ R.weights i a := (R.ps i).eigenvalues_nonneg a
theorem normalized (i : Fin n) : ∑ a, R.weights i a = 1 := spectrum_sum _ (R.tr i)

theorem sq (i : Fin n) : CFC.sqrt (R.state i) * CFC.sqrt (R.state i) = R.state i :=
  CFC.sqrt_mul_sqrt_self _ (R.ps i).nonneg

theorem adj (i : Fin n) : (CFC.sqrt (R.state i))ᴴ = CFC.sqrt (R.state i) :=
  (CFC.sqrt_nonneg _).posSemidef.isHermitian.eq

theorem output (i : Fin n) : R.amp i * (R.amp i)ᴴ = R.state i := by
  unfold amp
  rw [conjTranspose_mul,adj,← Matrix.mul_assoc,Matrix.mul_assoc _ (R.basis i).val,right,Matrix.mul_one,sq]

theorem inside (i : Fin n) : (R.amp i)ᴴ * R.amp i = D (R.weights i) := by
  let V := R.basis i
  have e : R.state i = V.val * D (R.weights i) * V.valᴴ := spec (R.ps i).isHermitian
  unfold amp
  rw [conjTranspose_mul,adj,← Matrix.mul_assoc,Matrix.mul_assoc _ (CFC.sqrt _) (CFC.sqrt _),sq,e,
    ← Matrix.mul_assoc _ _ V.valᴴ,← Matrix.mul_assoc _ V.val, left,
    Matrix.one_mul,Matrix.mul_assoc,left,Matrix.mul_one]

def load (p : Fin n → ℝ) : Matrix E (Fin n × E) ℂ :=
  Matrix.of fun a z => (Real.sqrt (p z.1):ℂ) * R.amp z.1 a z.2

def density (p : Fin n → ℝ) := (R.load p)ᴴ * R.load p

variable {p : Fin n → ℝ} (hp : ∀ i, 0 < p i)

theorem density_pos (p : Fin n → ℝ) : (R.density p).PosSemidef :=
  posSemidef_conjTranspose_mul_self _

include hp

theorem inter (i j : Fin n) :
    blk (R.density p) i j = Real.sqrt (p i*p j) • ((R.amp i)ᴴ * R.amp j) := by
  ext a b
  simp only [blk,density,load,of_apply,Matrix.mul_apply,conjTranspose_apply,star_mul',
    Complex.star_def,Complex.conj_ofReal,Real.sqrt_mul (hp i).le,
    Matrix.smul_apply,Complex.real_smul,Complex.ofReal_mul, Finset.mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem diagonal (i : Fin n) (a : E) :
    R.density p (i,a) (i,a) = ((p i * R.weights i a:ℝ):ℂ) := by
  change blk (R.density p) i i a a = _
  rw [inter R hp,inside,D,Matrix.smul_apply,diagonal_apply_eq,
    Real.sqrt_mul_self (hp i).le,Complex.real_smul,Complex.ofReal_mul]

theorem mass (sp : ∑ i, p i = 1) : (R.density p).trace = 1 := by
  simp only [Matrix.trace,diag_apply,Fintype.sum_prod_type,diagonal R hp,← Complex.ofReal_sum,
    ← Finset.mul_sum,normalized,mul_one,sp,Complex.ofReal_one]

theorem state_sum : R.mix p = R.load p * (R.load p)ᴴ := by
  ext a b
  simp only [mix,load, Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.mul_apply,conjTranspose_apply,of_apply,Fintype.sum_prod_type,star_mul',
    Complex.star_def,Complex.conj_ofReal]
  apply sum_congr rfl
  intro i _
  have e : (Real.sqrt (p i):ℂ)^2 = p i := by exact_mod_cast Real.sq_sqrt (hp i).le
  rw [← output,Matrix.mul_apply,Finset.mul_sum]
  apply sum_congr rfl
  intro k _
  rw [conjTranspose_apply, Complex.star_def]
  linear_combination - R.amp i a k * (starRingEnd ℂ) (R.amp i b k) * e

theorem mix_pos : (R.mix p).PosSemidef := by
  rw [state_sum R hp]
  exact posSemidef_mul_conjTranspose_self' _

/-- Finite-dimensional Holevo information in nats. -/
def chi (hp : ∀ i, 0 < p i) := vNEntropy (R.mix_pos hp).isHermitian -
  ∑ i, p i * vNEntropy (R.ps i).isHermitian

theorem split :
    R.chi hp = vNEntropy (R.density_pos p).isHermitian +
      (∑ i, p i * ∑ a, R.weights i a * Real.log (R.weights i a)) := by
  have h : vNEntropy (R.mix_pos hp).isHermitian = vNEntropy (R.density_pos p).isHermitian :=
    (SignalLab.congr_entropy (R.state_sum hp) _ _).trans (vNEntropy_mul_conjTranspose_eq _)
  rw [chi,h]
  simp only [vNEntropy,weights,mul_neg,sum_neg_distrib,sub_neg_eq_add]

end Ensemble
end
end SignalRead
