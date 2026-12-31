import SignalInfo.Extension.SupportGap

noncomputable section
namespace SignalRead.Extension
open SignalRead.GMT Filter Topology SignalInfo.BlockDomination
open SignalInfo SignalLab Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {n : ℕ} {E : Type} [Fintype E] [DecidableEq E]

variable {p : Fin n → ℝ} {c : Fin n → Fin n → ℝ} {K : RMat (Fin n)}

/-- The edge contraction is stored on the whole fibre. Only its restriction
to the two supports enters either the Gram pairing or the Hamiltonian. -/
structure PolarEdges (R : Ensemble n E) (p : Fin n → ℝ) (U : Blocks (Fin n) E) : Prop where
  one : ∀ i, U i i = 1
  adj : ∀ i j, U j i = (U i j)ᴴ
  small : ∀ i j, i ≠ j → ‖U i j‖ ≤ 1
  tight : ∀ i j, i ≠ j → (blk (R.density p) i j * U j i).trace.re =
    Real.sqrt (p i*p j) * fidelities R i j

variable [Nonempty E]
theorem polarEdges (R : Ensemble n E) (hp : ∀ i, 0 < p i) :
    ∃ U : Blocks (Fin n) E, PolarEdges R p U := by
  choose B h e using R.align hp
  let U : Blocks (Fin n) E :=
    Matrix.of fun i j => if i = j then 1 else if j < i then B j i else (B i j)ᴴ
  have z (i j : Fin n) (l : i < j) : U j i = B i j ∧ U i j = (B i j)ᴴ := by
    simp [U,l.ne,l.ne',l,l.not_gt]
  refine ⟨U,by intro i; simp [U],?_,?_,?_⟩
  · intro i j
    rcases lt_trichotomy i j with a | a | a
    · rw [(z i j a).1,(z i j a).2,conjTranspose_conjTranspose]
    · simp [a,U]
    · rw [(z j i a).2,(z j i a).1]
  · intro i j ne
    rcases ne.lt_or_gt with a|a
    · rw [(z i j a).2,l2_opNorm_conjTranspose]
      exact h i j
    · rw [(z j i a).1]
      exact h j i
  · intro i j ne
    rcases ne.lt_or_gt with a|a
    · rw [(z i j a).1,e]; rfl
    · rw [(z j i a).2,reverse_trace (R.density_pos _),e,mul_comm (p i),root_symm]
      rfl

def edgeGap (p : Fin n → ℝ) (c : Fin n → Fin n → ℝ) (K : RMat (Fin n))
    (R : Ensemble n E) (i j : Fin n) :=
  2 * K i j * Real.sqrt (p i*p j) * (fidelities R i j - c i j)

theorem priceGap (k : K.IsHermitian) (sym : ∀ i j, c i j = c j i)
    (R : Ensemble n E) (p : Fin n → ℝ) :
    price p (fidelities R) K - price p c K =
      ∑ i, ∑ j, if i < j then edgeGap p c K R i j else 0 := by
  let f i j := if i < j then edgeGap p c K R i j else 0
  have s (i j) : edgeGap p c K R j i = edgeGap p c K R i j := by
    have h : K j i = K i j := by simpa using k.apply i j
    rw [edgeGap,edgeGap,h,mul_comm (p j),sym j i,fidelities,root_symm]; rfl
  have a : 2 * (price p (fidelities R) K - price p c K) =
      ∑ i, ∑ j, (f i j + f j i) := by
    rw [price,price,add_sub_add_left_eq_sub]
    simp only [← sum_sub_distrib,Finset.mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy i j with h|h|h
    · simp only [f,if_pos h,if_neg h.not_gt,if_pos h.ne,edgeGap]; ring
    · simp [h,f]
    · simp only [f,if_pos h,if_neg h.not_gt,if_pos h.ne',s i j]; rw [edgeGap]; ring
  simp only [sum_add_distrib] at a
  rw [sum_comm (f := fun i j => f j i)] at a
  change _ = ∑ i, ∑ j, f i j
  linarith

end SignalRead.Extension
