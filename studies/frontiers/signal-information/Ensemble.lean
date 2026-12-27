import Frontiers.signal_information.JozsaSchlienzCounterexamples
import Frontiers.signal_information.JozsaSchlienzOpt

/-! Move between a pure ensemble and its weighted Gram matrix.
The number of labels stays fixed while the output dimension can change. -/
namespace SignalLab
open SignalInfo Matrix Finset
open scoped MatrixOrder ComplexOrder
noncomputable section

variable {n d : ℕ}
abbrev Vectors (n d : ℕ) := Fin n → Fin d → ℂ
def overlap (x : Vectors n d) (i j : Fin n) := ∑ k, star (x i k) * x j k
def Units (x : Vectors n d) := ∀ i, ∑ k, ‖x i k‖ ^ 2 = 1

def weighted (p : Fin n → ℝ) (x : Vectors n d) : Matrix (Fin d) (Fin n) ℂ :=
  Matrix.of fun a i => (Real.sqrt (p i) : ℂ) * x i a

def gram (p : Fin n → ℝ) (x : Vectors n d) := (weighted p x)ᴴ * weighted p x
def info {p : Fin n → ℝ} (hp : ∀ i, 0 < p i) (x : Vectors n d) :=
  vNEntropy (avgState_posSemidef (fun i => (hp i).le) x).isHermitian

theorem congr_entropy {I : Type*} [Fintype I] [DecidableEq I]
    {A B : CMat I} (h : A = B) (a : A.IsHermitian) (b : B.IsHermitian) :
    vNEntropy a = vNEntropy b := by subst B; rfl

theorem overlap_self (x : Vectors n d) (i : Fin n) :
    overlap x i i = ((∑ k, ‖x i k‖^2 : ℝ):ℂ) := by
  simp [overlap,Complex.conj_mul']

variable {p : Fin n → ℝ} (hp : ∀ i, 0 < p i) (x : Vectors n d)

theorem gram_pos (p : Fin n → ℝ) (x : Vectors n d) : (gram p x).PosSemidef :=
  posSemidef_conjTranspose_mul_self _

include hp

theorem entries (i j : Fin n) :
    gram p x i j = (Real.sqrt (p i*p j):ℂ) * overlap x i j := by
  simp only [gram,weighted,overlap,Matrix.mul_apply,conjTranspose_apply,of_apply,star_mul',
    Complex.star_def,Complex.conj_ofReal,Real.sqrt_mul (hp i).le,Complex.ofReal_mul,
    Finset.mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem diag (unit : Units x) (i : Fin n) : gram p x i i = p i := by
  rw [entries hp,overlap_self,unit i,Real.sqrt_mul_self (hp i).le]
  simp

theorem average : avgState p x = weighted p x * (weighted p x)ᴴ := by
  ext a b
  simp only [weighted,avgState,Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply,conjTranspose_apply,of_apply,star_mul',Complex.star_def,
    Complex.conj_ofReal]
  apply sum_congr rfl
  intro i _
  have e : (Real.sqrt (p i):ℂ)^2 = p i := by exact_mod_cast Real.sq_sqrt (hp i).le
  linear_combination -x i a * (starRingEnd ℂ) (x i b) * e

theorem gram_info :
    info hp x = vNEntropy (gram_pos p x).isHermitian := by
  exact (congr_entropy (average hp x) _ _).trans (vNEntropy_mul_conjTranspose_eq (weighted p x))

theorem realize {G : RMat (Fin n)} (ps : G.PosSemidef) (eq : ∀ i, G i i = p i) :
    ∃ y : Vectors n n, Units y ∧ gram p y = toComplex G ∧
        info hp y = vNEntropy (toComplex_posSemidef ps).isHermitian := by
  obtain ⟨A,hA⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (toComplex_posSemidef ps).nonneg
  let y : Vectors n n := fun i a => A a i / (Real.sqrt (p i):ℂ)
  have e : weighted p y = A := by
    ext a i
    have h : (Real.sqrt (p i):ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (hp i)).ne'
    exact mul_div_cancel₀ _ h
  have g : gram p y = toComplex G := by rw [gram,e]; exact hA.symm
  refine ⟨y,?_,g,(gram_info hp y).trans (congr_entropy g _ _)⟩
  intro i
  have d : gram p y i i = p i := by rw [g,toComplex,Matrix.map_apply,eq]
  rw [entries hp,overlap_self,Real.sqrt_mul_self (hp i).le,← Complex.ofReal_mul] at d
  exact (mul_left_cancel₀ (hp i).ne' ((Complex.ofReal_inj.mp d).trans (mul_one _).symm))

theorem gram_norm (i j : Fin n) :
    ‖gram p x i j‖ = Real.sqrt (p i*p j) * ‖overlap x i j‖ := by
  rw [entries hp,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]

end
end SignalLab
