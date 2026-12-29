import SignalInfo.Extension.Flag

noncomputable section
namespace SignalRead.Extension
open SignalRead.GMT Filter Topology SignalInfo.BlockDomination
open SignalInfo SignalLab Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {n : ℕ} {E : Type} [Fintype E] [DecidableEq E]

variable {p : Fin n → ℝ} {c : Fin n → Fin n → ℝ} {G : RMat (Fin n)}
  {x : Vectors n n}

def pairGram (x : Vectors n n) (i j : Fin n) :=
  colV x i * (colV x j)ᴴ

theorem pureWitness (u : SignalLab.Units x) (i j : Fin n) :
    Joint (extend (pureSignals u) i) (extend (pureSignals u) j)
      (padded (pairGram x i j)) := by
  intro m C
  let Z : Matrix (Fin m ⊕ Fin m) Unit ℂ :=
    Matrix.of (Sum.elim (inc n m * colV x i) (inc n m * colV x j))
  have a (l k : Fin n) : (Matrix.of fun s t : Fin m => padded (pairGram x l k) s t) =
      (inc n m * colV x l) * (inc n m * colV x k)ᴴ := by
    rw [paddedEq,pairGram,conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have d (l : Fin n) : corner (extend (pureSignals u) l) m =
      (inc n m * colV x l) * (inc n m * colV x l)ᴴ := a l l
  have e : C = (inc n m * colV x i) * (inc n m * colV x j)ᴴ := a i j
  rw [d,d,e,conjTranspose_mul (inc n m * colV x i) (inc n m * colV x j)ᴴ,conjTranspose_conjTranspose]
  convert posSemidef_mul_conjTranspose_self' Z using 1
  ext (s|s) (t|t) <;> rfl

theorem overlapSum (x : Vectors n n) (i j : Fin n) :
    HasSum (fun a => (padded (pairGram x i j) a a).re) (overlap x j i).re := by
  have e : (∑ a ∈ range n, (padded (pairGram x i j) a a).re) = (overlap x j i).re := by
    rw [Finset.sum_range,← Complex.re_sum]
    apply congrArg Complex.re
    simp [padded,pairGram,colV,overlap,Matrix.mul_apply,mul_comm]
  rw [← e]
  exact hasSum_sum_of_ne_finset_zero (fun b hb => by simp [padded,mt mem_range.mpr hb])

theorem liftFeasible (hp : ∀ i, 0 < p i) (g : G ∈ Feasible p c)
    (sym : ∀ i j, c i j = c j i) (u : SignalLab.Units x) (e : gram p x = toComplex G) :
    overlapFeasible (extend (pureSignals u)) c := by
  intro i j ne
  refine ⟨_,_,pureWitness u i j,overlapSum x i j,?_⟩
  have h := congrArg Complex.re (entries hp x j i)
  rw [e,toComplex,Matrix.map_apply,Complex.ofReal_re,Complex.mul_re,
    Complex.ofReal_im,Complex.ofReal_re,zero_mul,sub_zero] at h
  apply le_of_mul_le_mul_left _ (Real.sqrt_pos.mpr (mul_pos (hp j) (hp i)))
  rw [← h,sym i j]
  exact g.2.2 j i ne.symm

end SignalRead.Extension
