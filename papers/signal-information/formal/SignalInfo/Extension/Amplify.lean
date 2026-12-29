import SignalInfo.Extension.EntropyProduct

noncomputable section
namespace SignalRead.Extension
open SignalRead.GMT Filter Topology SignalInfo.BlockDomination
open SignalInfo SignalLab Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {n : ℕ} {E : Type} [Fintype E] [DecidableEq E]

/-- Real scalar matrices acting in every copy. -/
def liftRing (n : ℕ) (E : Type) [Fintype E] [DecidableEq E] :
    RMat (Fin n) →+* CMat (Fin n × E) where
  toFun A := Matrix.kronecker (toComplex A) (1 : CMat E)
  map_zero' := by ext ⟨i,a⟩ ⟨j,b⟩; simp [toComplex,kronecker]
  map_one' := by
    have e : toComplex (1 : RMat (Fin n)) = 1 := by ext i j; by_cases h : i = j <;> simp [toComplex,h,one_apply]
    rw [e]
    exact one_kronecker_one
  map_add' A B := by ext ⟨i,a⟩ ⟨j,b⟩; simp [toComplex,kronecker,add_mul]
  map_mul' A B := by
    have e : toComplex (A * B) = toComplex A * toComplex B := by
      ext i j; simp [toComplex,Matrix.mul_apply]
    rw [e]
    simpa only [Matrix.one_mul] using
      mul_kronecker_mul (toComplex A) (toComplex B) (1 : CMat E) 1

theorem liftEntry (K : RMat (Fin n)) (i j : Fin n) (a b : E) :
    liftRing n E K (i,a) (j,b) = (K i j : ℂ) * (1 : CMat E) a b := rfl

theorem liftExp (K : RMat (Fin n)) :
    exp ℝ (liftRing n E K) = liftRing n E (exp ℝ K) := by
  refine (map_exp ℝ _ ?_ _).symm
  apply continuous_matrix
  rintro ⟨i,a⟩ ⟨j,b⟩
  simp only [liftEntry]
  exact (Complex.continuous_ofReal.comp (continuous_id.matrix_elem i j)).mul continuous_const

theorem liftHerm {K : RMat (Fin n)} (h : K.IsHermitian) :
    (liftRing n E K).IsHermitian := by
  change (Matrix.kronecker (toComplex K) (1 : CMat E))ᴴ = _
  rw [kronecker,conjTranspose_kronecker,(toComplex_isHermitian h).eq,conjTranspose_one]
  rfl

variable {G K : RMat (Fin n)} {p : Fin n → ℝ} {q : Fin n → E → ℝ}

theorem copyEntropy (k : K.IsHermitian) (e : exp ℝ K = G)
    (diag : ∀ i, G i i = p i) (mass : ∀ i, ∑ a, q i a = 1)
    (pos : ∀ i a, 0 ≤ q i a) (same : ∀ i j, G i j ≠ 0 → q i = q j)
    {X : CMat (Fin n × E)} (x : X.PosSemidef)
    (blocks : ∀ i j, blk X i j = G i j • D (q j)) :
    vNEntropy x.isHermitian = -(G*K).trace - ∑ i, p i * ∑ a, q i a * Real.log (q i a) := by
  let w (z : Fin n × E) := q z.1 z.2
  have eq : X = liftRing n E G * D w := by
    ext ⟨i,a⟩ ⟨j,b⟩
    change blk X i j a b = _
    rw [blocks,D,D,mul_diagonal,liftEntry]
    by_cases ab : a = b <;> simp [w,ab,Complex.real_smul,one_apply]
  have h := liftExp (E := E) K
  rw [e] at h
  have com : liftRing n E G * D (Real.log ∘ w) = D (Real.log ∘ w) * liftRing n E G := by
    ext ⟨i,a⟩ ⟨j,b⟩
    rw [D,mul_diagonal,diagonal_mul,liftEntry]
    by_cases z : G i j = 0
    · simp [z]
    by_cases ab : a = b <;> simp [ab,w,same i j z,mul_comm]
  have u : (X * liftRing n E K).trace.re = (G * K).trace := by
    rw [eq,trace_mul_cycle,← map_mul,trace_mul_comm G K]
    simp only [Matrix.trace,diag_apply,Complex.re_sum,D,mul_diagonal,
      Fintype.sum_prod_type,liftEntry,one_apply_eq,mul_one,← Complex.ofReal_mul,
      Complex.ofReal_re,w,← Finset.mul_sum,mass]
  have z : (X * D (Real.log ∘ w)).trace.re = ∑ i, p i * ∑ a, q i a * Real.log (q i a) := by
    simp only [Matrix.trace,Complex.re_sum,Fintype.sum_prod_type,diag_apply]
    apply sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro a _
    rw [eq,D,D,mul_diagonal,mul_diagonal,liftEntry,one_apply_eq,mul_one,
      ← Complex.ofReal_mul,← Complex.ofReal_mul,Complex.ofReal_re,diag,mul_assoc]
    rfl
  rw [productEntropy (liftHerm k) x w (fun _ => pos _ _) (by rw [h,eq]) (by rw [h,com]),u,z]

end SignalRead.Extension
