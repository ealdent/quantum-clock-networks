import SignalInfo.Extension.GoldenNecessary
import SignalInfo.Extension.Rigidity

noncomputable section
namespace SignalRead.Extension
open SignalRead.GMT Filter Topology
open SignalInfo Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {n : ℕ} {E : Type} [Fintype E] [DecidableEq E]

open SignalInfo.BlockDomination SignalLab
variable [NeZero n] [Nonempty E] {p : Fin n → ℝ} {c : Fin n → Fin n → ℝ}
  {G : RMat (Fin n)}

/-- Theorem 7(c), with the same statement as rigidity. The direct
implication uses Golden--Thompson and the closed contraction walks.
The converse and the common Gram isometry are shared. -/
theorem goldenRigidity (hp : ∀ i, 0 < p i) (sp : ∑ i, p i = 1)
    (sym : ∀ i j, c i j = c j i) (lt : ∀ i j, i ≠ j → c i j < 1)
    (g : G ∈ Feasible p c) (best : ∀ H ∈ Feasible p c, seriesEntropy H ≤ seriesEntropy G) :
    ∃ (x : Vectors n n) (u : SignalLab.Units x),
      (∀ i a, (x i a).im = 0) ∧ gram p x = toComplex G ∧
      obeys (pureSignals u) c ∧ (pureSignals u).chi hp = seriesEntropy G ∧
      (∀ i j, ¬ Active (matLog g.1.isHermitian) i j → ray x i * ray x j = 0) ∧
      ∀ R : Ensemble n E, obeys R c →
        (R.chi hp = seriesEntropy G ↔ ComponentTensor R (matLog g.1.isHermitian) x) ∧
        (R.chi hp = seriesEntropy G → n ≤ Fintype.card E) := by
  obtain ⟨pos,off,tight,_⟩ := maximizer_kkt hp sp sym lt g best
  obtain ⟨x,u,real,f,ob,eq⟩ := real_signals hp sp g
  have reach (i j) : G i j ≠ 0 ↔ Active (matLog g.1.isHermitian) i j :=
    activeComponent off (exp_matLog _ pos) i j
  refine ⟨x,u,real,f,ob,eq,?_,?_⟩
  · intro i j ne
    have z : G i j = 0 := not_ne_iff.mp (mt (reach i j).mp ne)
    have h : overlap x i j = 0 := by
      have t := entries hp x i j
      rw [f,toComplex,Matrix.map_apply,z,Complex.ofReal_zero] at t
      exact (mul_eq_zero.mp t.symm).resolve_left
        (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (mul_pos (hp i) (hp j))).ne')
    rw [ray,ray,Matrix.mul_assoc,← Matrix.mul_assoc (colV x i)ᴴ,col_dot,h,
      zero_smul,Matrix.zero_mul,Matrix.mul_zero]
  intro R r
  have t : R.chi hp = seriesEntropy G ↔ Copies R p G :=
    ⟨goldenNecessary hp sp sym lt g best R r,sufficient hp sp g pos⟩
  constructor
  · rw [t,copiesIffTensor hp f]
    unfold TensorForm ComponentTensor
    simp_rw [reach]
  · intro h
    obtain ⟨U,a⟩ := polarEdges R hp
    have b := goldenRank hp sp (matLog_isHermitian g.1.isHermitian) off
      (by rw [exp_matLog _ pos,tr_one sp g]) r (h.trans (exact_price g sp pos tight).symm) a
    exact b.2.2.2.1.trans b.2.2.2.2

end SignalRead.Extension
