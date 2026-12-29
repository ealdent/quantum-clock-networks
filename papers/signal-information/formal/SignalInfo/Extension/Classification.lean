import SignalInfo.Extension.Amplify
import SignalInfo.Extension.Copies

noncomputable section
namespace SignalRead.Extension
open SignalRead.GMT Filter Topology SignalInfo.BlockDomination
open SignalInfo SignalLab Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {n : ℕ} {E : Type} [Fintype E] [DecidableEq E]

variable {p : Fin n → ℝ} {c : Fin n → Fin n → ℝ} {G : RMat (Fin n)}

def pack (p : Fin n → ℝ) (A : Fin n → CMat E) : Matrix E (Fin n × E) ℂ :=
  Matrix.of fun a z => (Real.sqrt (p z.1):ℂ) * A z.1 a z.2

section
variable (hp : ∀ i, 0 < p i) (A : Fin n → CMat E)
include hp

omit [DecidableEq E] in
theorem inter (i j : Fin n) :
    blk (((pack p A)ᴴ * pack p A)) i j = Real.sqrt (p i*p j) • ((A i)ᴴ * A j) := by
  ext a b
  simp only [blk,pack,of_apply,Matrix.mul_apply,conjTranspose_apply,star_mul',
    Complex.star_def,Complex.conj_ofReal,Real.sqrt_mul (hp i).le,
    Matrix.smul_apply,Complex.real_smul,Complex.ofReal_mul, Finset.mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem packAverage (R : Ensemble n E) (f : ∀ i, A i * (A i)ᴴ = R.state i) : R.mix p = pack p A * (pack p A)ᴴ := by
  ext a b
  simp only [Ensemble.mix,pack, Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.mul_apply,conjTranspose_apply,of_apply,Fintype.sum_prod_type,star_mul',
    Complex.star_def,Complex.conj_ofReal]
  apply sum_congr rfl
  intro i _
  have e : (Real.sqrt (p i):ℂ)^2 = p i := by exact_mod_cast Real.sq_sqrt (hp i).le
  rw [← f i,Matrix.mul_apply,Finset.mul_sum]
  apply sum_congr rfl
  intro k _
  rw [conjTranspose_apply, Complex.star_def]
  linear_combination - A i a k * (starRingEnd ℂ) (A i b k) * e

end

theorem sufficient (hp : ∀ i, 0 < p i) (sp : ∑ i, p i = 1)
    (g : G ∈ Feasible p c) (pd : ∀ i, 0 < g.1.isHermitian.eigenvalues i)
    {R : Ensemble n E} (copies : Copies R p G) : R.chi hp = seriesEntropy G := by
  obtain ⟨A,q,f,pos,mass,same,block⟩ := copies
  have localGram (i : Fin n) : (A i)ᴴ * A i = D (q i) := by
    have t := block i i
    rw [g.2.1,Real.sqrt_mul_self (hp i).le] at t
    exact smul_right_injective (CMat E) (hp i).ne' t
  have single (i : Fin n) : vNEntropy (R.ps i).isHermitian =
      -∑ a, q i a * Real.log (q i a) := by
    refine (congr_entropy (f i).symm _ _).trans ((vNEntropy_mul_conjTranspose_eq _).trans ?_)
    exact vNEntropy_eq_of_unitary_diag _ 1 (by simp) (by simp) (q i)
      (by simpa only [conjTranspose_one,Matrix.one_mul,Matrix.mul_one] using localGram i)
  have joint := (congr_entropy (packAverage hp A R f) (R.mix_pos hp).isHermitian _).trans
    (vNEntropy_mul_conjTranspose_eq (pack p A))
  have e := copyEntropy (matLog_isHermitian _) (exp_matLog _ pd) g.2.1 mass pos same
    (posSemidef_conjTranspose_mul_self (pack p A)) (fun i j => (inter hp A i j).trans (block i j))
  rw [Ensemble.chi,joint,e,log_trace,seriesEntropy_eq_vNEntropy g.1 (tr_one sp g)]
  simp only [single,mul_neg,sum_neg_distrib,neg_neg]
  ring

/-- Theorem 7(c), expressed by the joint Gram matrix of the copy columns. -/
theorem equalityClassification [NeZero n] [Nonempty E]
    (hp : ∀ i, 0 < p i) (sp : ∑ i, p i = 1)
    (sym : ∀ i j, c i j = c j i) (lt : ∀ i j, i ≠ j → c i j < 1)
    (g : G ∈ Feasible p c) (best : ∀ H ∈ Feasible p c, seriesEntropy H ≤ seriesEntropy G)
    (R : Ensemble n E) (ob : obeys R c) :
    R.chi hp = seriesEntropy G ↔ Copies R p G :=
  ⟨necessary hp sp sym lt g best R ob,
    sufficient hp sp g (maximizer_kkt hp sp sym lt g best).1⟩

end SignalRead.Extension
