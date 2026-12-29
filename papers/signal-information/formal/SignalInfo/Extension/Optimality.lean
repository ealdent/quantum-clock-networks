import SignalInfo.Extension.GibbsEquality
import SignalInfo.Extension.Gauge

noncomputable section
namespace SignalRead.Extension
open SignalRead.GMT Filter Topology SignalInfo.BlockDomination
open SignalInfo SignalLab Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {n : ℕ} {E : Type} [Fintype E] [DecidableEq E]

variable {p : Fin n → ℝ} {c : Fin n → Fin n → ℝ} {G K : RMat (Fin n)}
variable [Nonempty E] {R : Ensemble n E}

/-- Equality forces the measured Gibbs bound to be tight. In the local
eigenbases the block Gram matrix is the transported heat kernel times
the diagonal conditional weights. -/
theorem optimalBlocks (hp : ∀ i, 0 < p i) (sp : ∑ i, p i = 1)
    (k : K.IsHermitian) (off : Off K) (tr : (exp ℝ K).trace = 1)
    (ob : obeys R c) (eq : R.chi hp = cert p c K) :
    ∃ U : Blocks (Fin n) E, Connection U ∧ ∀ i j,
      blk (R.density p) i j = exp ℝ (coupled K U) i j * D (R.weights j) := by
  obtain ⟨U,u,b⟩ := transports R hp
  have d (i : Fin n) : (blk (R.density p) i i).trace.re = p i := by
    simp only [Matrix.trace,Matrix.diag_apply,blk,of_apply,Complex.re_sum,R.diagonal hp,
      Complex.ofReal_re,← Finset.mul_sum,R.normalized,mul_one]
  have t := payment (c := c) d k off u.one (fun i j ne =>
    (mul_le_mul_of_nonneg_left (ob i j ne) (Real.sqrt_nonneg _)).trans (b i j ne))
  let q := fun z : Fin n × E => R.weights z.1 z.2
  have z (j : Fin n × E) (a : q j = 0) : R.density p j j = 0 := by
    rcases j with ⟨i,v⟩
    simp [R.diagonal hp,show R.weights i v = 0 from a]
  have bound := SignalRead.partition R.weights R.wt R.normalized off u.one
    (fun i j _ => (frame_norm ⟨_,u.unit i j⟩).le)
  rw [tr] at bound
  have h := coupled_hermitian k u.adj
  have g := gibbs (R.density_pos p) (R.mass hp sp) h q (fun _ => R.wt _ _) z zero_lt_one bound
  have e : R.density p = D q * exp ℝ (flat (coupled K U)) := by
    apply gibbsEquality (R.density_pos p) (R.mass hp sp) h q (fun _ => R.wt _ _) z bound
    rw [cert,tr,Real.log_one,R.split hp] at eq
    rw [Real.log_one] at g
    apply le_antisymm g
    simp only [Fintype.sum_prod_type,R.diagonal hp,Complex.ofReal_re,mul_assoc,
      ← Finset.mul_sum,q]
    linarith only [eq,t]
  have a : R.density p = exp ℝ (flat (coupled K U)) * D q := by
    have f := congrArg Matrix.conjTranspose e
    rwa [(R.density_pos p).isHermitian.eq,conjTranspose_mul,ds,(expDef h).isHermitian.eq] at f
  rw [flat_exp] at a
  refine ⟨U,u,?_⟩
  intro i j
  rw [a]
  ext v w
  simp [D,blk,flat,comp_apply,mul_diagonal,q]

omit [Nonempty E] in
theorem shifted (K : RMat (Fin n)) :
    ∃ r : ℝ, ∀ i j, 0 ≤ K i j ∨ i = j → 0 ≤ (K + r • (1 : RMat (Fin n))) i j := by
  let r := ∑ i, |K i i|
  refine ⟨r,?_⟩
  intro i j a
  by_cases ij : i = j
  · subst j
    have t : |K i i| ≤ r := single_le_sum (f := fun j => |K j j|)
      (fun _ _ => abs_nonneg _) (mem_univ i)
    simp only [Matrix.add_apply,Matrix.smul_apply,one_apply_eq,smul_eq_mul,mul_one]
    linarith [neg_le_abs (K i i)]
  simpa [ij] using a.resolve_right ij

open scoped Matrix.Norms.Operator in
omit [Nonempty E] in
theorem shiftBlock (A : Blocks (Fin n) E) (s : ℝ) :
    exp ℝ (A + s • 1) = Real.exp s • exp ℝ A := translated A s

theorem alignBlocks (hp : ∀ i, 0 < p i) (k : K.IsHermitian)
    (off : Off K) (e : exp ℝ K = G) (diag : ∀ i, G i i = p i)
    {U : Blocks (Fin n) E} (u : Connection U)
    (h : ∀ i j, blk (R.density p) i j = exp ℝ (coupled K U) i j * D (R.weights j)) :
    ∃ (V : Fin n → Frame E) (r : Fin n → Fin n),
      (∀ i j, G i j ≠ 0 → r i = r j) ∧
      ∀ i j, (V i).valᴴ * blk (R.density p) i j * (V j).val =
        G i j • D (R.weights (r j)) := by
  obtain ⟨s,f⟩ := shifted K
  let M := K + s • (1 : RMat (Fin n))
  have m (i j) : 0 ≤ M i j := f i j (or_iff_not_imp_right.mpr (off i j))
  have sym : M.IsHermitian := k.add (by simp [IsHermitian])
  have em : exp ℝ M = Real.exp s • G := by rw [translated,e]
  have lift : exp ℝ (coupled M U) = Real.exp s • exp ℝ (coupled K U) := by
    have t : coupled M U = coupled K U + s • 1 := by
      ext i j : 1
      by_cases ij : i = j
      · subst j; simp [M,coupled,u.one,add_smul]
      simp [M,coupled,ij]
    rw [t,shiftBlock]
  let X := Real.exp s • R.density p
  have x : X.IsHermitian := by
    unfold X IsHermitian
    rw [conjTranspose_smul,star_trivial,(R.density_pos p).isHermitian.eq]
  have d (i j) : blk X i j = Real.exp s • blk (R.density p) i j := rfl
  have a (i j) : blk X i j = exp ℝ (coupled M U) i j * D (R.weights j) := by
    rw [d,h,lift,Matrix.smul_apply,Matrix.smul_mul]
  have b (i) : blk X i i = exp ℝ M i i • D (R.weights i) := by
    rw [d,R.inter hp,R.inside,Real.sqrt_mul_self (hp i).le,em,Matrix.smul_apply,
      diag,smul_eq_mul,smul_smul]
  obtain ⟨V,r,c,w⟩ := gauge m sym u x a b
  refine ⟨V,r,?_,?_⟩
  · intro i j ne
    apply c
    rw [em,Matrix.smul_apply,smul_eq_mul]
    exact mul_ne_zero (Real.exp_pos s).ne' ne
  intro i j
  have v := w i j
  rw [d,Matrix.mul_smul,Matrix.smul_mul,em,Matrix.smul_apply,smul_eq_mul,← smul_smul] at v
  exact smul_right_injective (CMat E) (Real.exp_pos s).ne' v

end SignalRead.Extension
