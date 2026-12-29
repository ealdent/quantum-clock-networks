import SignalInfo.Extension.Relative

noncomputable section
namespace SignalRead.Extension
open SignalRead.GMT Filter Topology SignalInfo.BlockDomination
open SignalInfo SignalLab Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {n : ℕ} {E : Type} [Fintype E] [DecidableEq E]

theorem flagEntropy {X : CMat E} (x : X.IsHermitian) (t : ℝ)
    {Y : CMat (E ⊕ Unit)} (y : Y.IsHermitian)
    (e : Y = fromBlocks X 0 0 (D fun _ => t)) :
    vNEntropy y = vNEntropy x - t * Real.log t := by
  let V := x.eigenvectorUnitary
  let W : CMat (E ⊕ Unit) := fromBlocks V.val 0 0 1
  let r : E ⊕ Unit → ℝ := Sum.elim x.eigenvalues (fun _ => t)
  have l : Wᴴ * W = 1 := by
    simp [W,fromBlocks_conjTranspose,fromBlocks_multiply,left,fromBlocks_one]
  have a : W * Wᴴ = 1 := by
    simp [W,fromBlocks_conjTranspose,fromBlocks_multiply,right,fromBlocks_one]
  have b : D r = fromBlocks (D x.eigenvalues) 0 0 (D fun _ : Unit => t) := by
    ext (i|i) (j|j) <;> simp [D,diagonal_apply,r]
  have h : Y = W * D r * Wᴴ := by
    rw [b,e]
    have c : X = V.val * D x.eigenvalues * V.valᴴ := spec x
    simp only [W,fromBlocks_multiply,fromBlocks_conjTranspose,conjTranspose_zero,
      conjTranspose_one,Matrix.zero_mul,Matrix.mul_zero,Matrix.one_mul,Matrix.mul_one,
      add_zero,zero_add,← c]
  rw [vNEntropy_eq_of_unitary_diag y W l a r h,vNEntropy,Fintype.sum_sum_type]
  simp [r,sub_eq_add_neg,add_comm]

variable {p : Fin n → ℝ}

theorem tailJensen (hp : ∀ i, 0 < p i) (sp : ∑ i, p i = 1) (r : Fin n → ℝ) (h : ∀ i, 0 ≤ r i) :
    let b := ∑ i, p i * r i
    b * Real.log b ≤ ∑ i, p i * (r i * Real.log (r i)) := by
  intro b
  have a i := mul_nonneg (hp i).le (h i)
  have pos : 0 ≤ b := sum_nonneg fun i _ => a i
  have t (i : Fin n) : r i * Real.log b + r i - b ≤ r i * Real.log (r i) := by
    have x := scalar_tangent (r i) (Real.log b) (h i)
    rcases pos.eq_or_lt with z|z
    · have e := (sum_eq_zero_iff_of_nonneg (s := univ) (fun i _ => a i)).mp z.symm i (mem_univ i)
      simp [(mul_eq_zero.mp e).resolve_left (hp i).ne',← z]
    rw [Real.exp_log z] at x
    linarith
  have q := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (t i) (hp i).le
  simp only [mul_sub,mul_add,← mul_assoc,sum_sub_distrib,sum_add_distrib,← Finset.sum_mul,
    sp,one_mul] at q
  dsimp only [b] at *
  simp only [← mul_assoc]
  linarith

theorem flagGap (hp : ∀ i, 0 < p i) (sp : ∑ i, p i = 1)
    (R : Fin n → Density) (m : ℕ) :
    let r i := (R i).tail m
    let b := ∑ i, p i * r i
    (flagged R m).chi hp - ∑ i, p i * cutD R hp m i =
      (∑ i, p i * (r i * Real.log (r i))) - b * Real.log b := by
  intro r b
  have e : (flagged R m).mix p = fromBlocks (mean p R m) 0 0 (D fun _ => b) := by
    ext (i|i) (j|j) <;>
      simp [Ensemble.mix,Matrix.sum_apply,flagged,Density.cut,mean,corner,Matrix.smul_apply,
        Complex.real_smul,D,b,r,Complex.ofReal_sum]
  have t (i : Fin n) := flagEntropy ((R i).pos m).isHermitian (r i)
    ((flagged R m).ps i).isHermitian rfl
  rw [sumD hp sp,Ensemble.chi,flagEntropy (meanPos hp R m).isHermitian b _ e]
  simp only [t,mul_sub,sum_sub_distrib]
  ring

theorem cutBound (hp : ∀ i, 0 < p i) (sp : ∑ i, p i = 1)
    (R : Fin n → Density) (m : ℕ) :
    ∑ i, p i * cutD R hp m i ≤ (flagged R m).chi hp := by
  rw [← sub_nonneg,flagGap hp sp]
  exact sub_nonneg.mpr (tailJensen hp sp _ fun i => (R i).tail_nonneg m)

end SignalRead.Extension
