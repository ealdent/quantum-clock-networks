import SignalInfo.Extension.Classification

noncomputable section
namespace SignalRead.Extension
open SignalRead.GMT Filter Topology SignalInfo.BlockDomination
open SignalInfo SignalLab Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {n : ℕ} {E : Type} [Fintype E] [DecidableEq E]

variable {p : Fin n → ℝ} {G : RMat (Fin n)} {x : Vectors n n}
  {q : Fin n → E → ℝ}

def tensorColumns (x : Vectors n n) (q : Fin n → E → ℝ) (i : Fin n) :
    Matrix (Fin n × E) E ℂ :=
  Matrix.of fun z a => if z.2 = a then x i z.1 * ↑(Real.sqrt (q i a)) else 0

theorem tensorGram (hp : ∀ i, 0 < p i) (g : gram p x = toComplex G)
    (pos : ∀ i a, 0 ≤ q i a) (same : ∀ i j, G i j ≠ 0 → q i = q j)
    (i j : Fin n) :
    Real.sqrt (p i * p j) • ((tensorColumns x q i)ᴴ * tensorColumns x q j) =
      G i j • D (q j) := by
  ext a b
  have t : (Real.sqrt (p i * p j) : ℂ) * overlap x i j = ↑(G i j) := by
    rw [← entries hp,g]
    rfl
  by_cases ab : a = b
  · subst b
    have e : ((tensorColumns x q i)ᴴ * tensorColumns x q j) a a =
        overlap x i j * ((Real.sqrt (q i a) : ℂ) * ↑(Real.sqrt (q j a))) := by
      simp [tensorColumns,Matrix.mul_apply,Fintype.sum_prod_type,overlap,Finset.sum_mul]
      exact sum_congr rfl fun _ _ => by ring
    rw [Matrix.smul_apply,e,Complex.real_smul,← mul_assoc,t,D,Matrix.smul_apply,
      diagonal_apply_eq,Complex.real_smul]
    by_cases z : G i j = 0
    · simp [z]
    rw [same i j z,← Complex.ofReal_mul,Real.mul_self_sqrt (pos j a)]
  · simp [tensorColumns,D,Matrix.mul_apply,Fintype.sum_prod_type,ab,Ne.symm ab]

theorem tensorState (x : Vectors n n) (pos : ∀ i a, 0 ≤ q i a) (i : Fin n) :
    tensorColumns x q i * (tensorColumns x q i)ᴴ =
      Matrix.kronecker (ray x i) (D (q i)) := by
  ext ⟨a,b⟩ ⟨c,d⟩
  by_cases e : b = d
  · subst d
    simp [tensorColumns,kronecker,ray_entry,D,Matrix.mul_apply]
    have sq : (Real.sqrt (q i b) : ℂ)^2 = ↑(q i b) := by exact_mod_cast Real.sq_sqrt (pos i b)
    rw [← sq]
    ring
  simp [tensorColumns,kronecker,D,Matrix.mul_apply,e,Ne.symm e]

/-- One output isometry, shared by every label. Each ancillary state
is diagonal in its own component's chosen basis. -/
def TensorForm (R : Ensemble n E) (G : RMat (Fin n)) (x : Vectors n n) :=
  ∃ (V : Matrix (Fin n × E) E ℂ) (q : Fin n → E → ℝ),
    Vᴴ * V = 1 ∧ (∀ i a, 0 ≤ q i a) ∧ (∀ i, ∑ a, q i a = 1) ∧
    (∀ i j, G i j ≠ 0 → q i = q j) ∧
    ∀ i, V * R.state i * Vᴴ = Matrix.kronecker (ray x i) (D (q i))

end SignalRead.Extension
