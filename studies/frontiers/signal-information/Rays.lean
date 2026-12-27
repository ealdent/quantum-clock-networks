import Frontiers.signal_information.extensions.Edges
import Frontiers.signal_information.extensions.Gain

/-! Verification of the attaining pure ensembles against the very
same root fidelity and Holevo objective as the mixed competitors. -/
namespace SignalRead
open SignalInfo SignalLab Matrix Finset
open scoped MatrixOrder ComplexOrder
noncomputable section

variable {n d : ℕ} {x : Vectors n d}

def colV (x : Vectors n d) (i : Fin n) : Matrix (Fin d) Unit ℂ :=
  Matrix.of fun a _ => x i a

def ray (x : Vectors n d) (i : Fin n) := colV x i * (colV x i)ᴴ

theorem ray_entry (i : Fin n) (a b : Fin d) :
    ray x i a b = x i a * star (x i b) := by
  simp [ray,colV, Matrix.mul_apply]

theorem col_dot (x : Vectors n d) (i j : Fin n) :
    (colV x i)ᴴ * colV x j = overlap x i j • (1 : CMat Unit) := by
  ext a b
  simp [colV,overlap,Matrix.mul_apply]

variable (u : Units x)
include u

theorem col_one (i : Fin n) : (colV x i)ᴴ * colV x i = 1 := by
  rw [col_dot,overlap_self,u i,Complex.ofReal_one,one_smul]

theorem ray_id (i : Fin n) : ray x i * ray x i = ray x i := by
  unfold ray
  rw [← Matrix.mul_assoc,Matrix.mul_assoc _ (colV x i)ᴴ (colV x i),col_one u,Matrix.mul_one]

theorem ray_sqrt (i : Fin n) : CFC.sqrt (ray x i) = ray x i :=
  CFC.sqrt_unique (ray_id u i) (posSemidef_mul_conjTranspose_self' _).nonneg

theorem ray_trace (i : Fin n) : (ray x i).trace = 1 := by
  rw [ray,trace_mul_comm,col_one u]
  simp

def pureSignals {x : Vectors n d} (u : Units x) : Ensemble n (Fin d) where
  state := ray x
  ps _ := posSemidef_mul_conjTranspose_self' _
  tr := ray_trace u

theorem ray_zero (i : Fin n) :
    vNEntropy ((pureSignals u).ps i).isHermitian = 0 := by
  have e := vNEntropy_mul_conjTranspose_eq (colV x i)
  refine e.trans ?_
  rw [vNEntropy_eq_of_unitary_diag _ 1 (by simp) (by simp) (fun _ => 1)
    (by rw [col_one u];simp)]
  simp

theorem pure_chi {p : Fin n → ℝ} (hp : ∀ i, 0 < p i) :
    (pureSignals u).chi hp = info hp x := by
  have e : (pureSignals u).mix p = avgState p x := by
    unfold Ensemble.mix avgState
    apply sum_congr rfl
    intro i _
    change _ • ray x i = _
    congr 1
    ext a b
    exact ray_entry i a b
  rw [Ensemble.chi]
  conv_lhs => simp only [ray_zero u,mul_zero,sum_const_zero,sub_zero]
  exact congr_entropy e _ _

theorem sandwich (i j : Fin n) :
    (ray x i * ray x j)ᴴ * (ray x i * ray x j) =
      ‖overlap x i j‖^2 • ray x j := by
  let B := colV x i * (colV x j)ᴴ
  have h : ray x i * ray x j = overlap x i j • B := by
    unfold ray B
    rw [← Matrix.mul_assoc,Matrix.mul_assoc _ (colV x i)ᴴ (colV x j),
      col_dot,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul]
  have a : Bᴴ * B = ray x j := by
    unfold B ray
    rw [conjTranspose_mul,conjTranspose_conjTranspose,← Matrix.mul_assoc,
      Matrix.mul_assoc _ (colV x i)ᴴ (colV x i),col_one u,Matrix.mul_one]
  rw [h,conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,a,Complex.star_def,
    Complex.conj_mul',← Complex.ofReal_pow,Complex.coe_smul]

theorem pure_root (i j : Fin n) :
    root ((pureSignals u).state i) ((pureSignals u).state j) = closeness x i j := by
  have e : CFC.sqrt (‖overlap x i j‖^2 • ray x j) = ‖overlap x i j‖ • ray x j :=
    CFC.sqrt_unique (by rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,ray_id u,pow_two])
      ((((pureSignals u).ps j).smul (norm_nonneg (overlap x i j))).nonneg)
  change root (ray x i) (ray x j) = _
  rw [root,ray_sqrt u,ray_sqrt u,nuclear,sandwich u,e,trace_smul,ray_trace u,
    Complex.smul_re,smul_eq_mul,Complex.one_re,mul_one]
  rfl

end
end SignalRead
