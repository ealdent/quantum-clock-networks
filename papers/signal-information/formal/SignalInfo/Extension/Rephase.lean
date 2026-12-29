import SignalInfo.Extension.Independent

noncomputable section
namespace SignalRead.Extension
open SignalRead.GMT Filter Topology SignalInfo.BlockDomination
open SignalInfo SignalLab Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {n d : ℕ} {p : Fin n → ℝ} {c : Fin n → Fin n → ℝ}
  {G : RMat (Fin n)} {M : CMat (Fin n)}

def signedForm (X : CMat (Fin n)) (δ : ℝ) : RMat (Fin n) :=
  Matrix.of fun i j => if i = j then (X i i).re else δ*‖X i j‖

def rotate (w : Fin n → ℂ) (x : Vectors n d) : Vectors n d :=
  fun i k => w i * x i k

theorem rotateFacts {x : Vectors n d} (hp : ∀ i, 0 < p i)
    (u : SignalLab.Units x) (a : (gram p x).PosDef)
    (w : Fin n → ℂ) (m : ∀ i, ‖w i‖ = 1) :
    let y := rotate w x
    SignalLab.Units y ∧ (gram p y).PosDef ∧ closeness y = closeness x ∧
    info hp y = info hp x ∧ ∀ i j, gram p y i j = star (w i) * gram p x i j * w j := by
  intro y
  have r (i) : star (w i) * w i = 1 := by
    rw [Complex.star_def,Complex.conj_mul',m]; norm_num
  have g (i j) : gram p y i j = star (w i) * gram p x i j * w j := by
    rw [entries hp,entries hp]
    simp only [y,rotate,overlap,star_mul',Finset.mul_sum,Finset.sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  refine ⟨?_,?_,?_,?_,g⟩
  · intro i; simpa only [y,rotate,norm_mul,m,one_mul] using u i
  · have e : gram p y = (diagonal w)ᴴ * gram p x * diagonal w := by
      ext i j
      have jv : (diagonal w)ᴴ = diagonal (star w) := by
        ext a b; by_cases k : a = b <;> simp [k,Ne.symm]
      rw [jv,mul_diagonal,diagonal_mul,g]
      rfl
    rw [e]
    apply a.conjTranspose_mul_mul_same
    intro v z eq
    funext i
    have k := congrFun eq i
    rw [mulVec_diagonal,mulVec_diagonal] at k
    exact mul_left_cancel₀ (norm_ne_zero_iff.mp ((m i).trans_ne one_ne_zero)) k
  · funext i j
    apply mul_left_cancel₀ (Real.sqrt_pos.mpr (mul_pos (hp i) (hp j))).ne'
    rw [closeness,closeness,← gram_norm hp,← gram_norm hp,g,norm_mul,norm_mul,norm_star,m,m,
      one_mul,mul_one]
  apply congr_entropy
  rw [average hp,average hp]
  ext i j
  simp only [y,rotate,weighted,Matrix.mul_apply,conjTranspose_apply,of_apply,star_mul']
  apply sum_congr rfl
  intro k _
  linear_combination (↑(Real.sqrt (p k)) * x k i * (star (Real.sqrt (p k) : ℂ)) * star (x k j)) * r k

end SignalRead.Extension
