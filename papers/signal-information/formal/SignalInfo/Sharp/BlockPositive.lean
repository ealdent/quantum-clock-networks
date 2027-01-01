import SignalInfo.Sharp.BlockBasic
import SignalInfo.GMT.Representation

/-! From a block density with positive block traces to a scalar Gram matrix.
The diagonalization is local to each block, with zero eigenvalues allowed. -/
noncomputable section
namespace SignalRead.Sharp
open SignalRead.GMT SignalRead.Extension
open SignalInfo SignalLab Matrix Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {n : ℕ} {E : Type} [Fintype E] [DecidableEq E]
  {Y : CMat (Fin n × E)}

omit [DecidableEq E] in
theorem siteProduct (A B : Fin n → CMat E) :
    site A * site B = site (fun i => A i * B i) := by
  change (Matrix.compRingEquiv (Fin n) E ℂ) (Matrix.diagonal A) *
      (Matrix.compRingEquiv (Fin n) E ℂ) (Matrix.diagonal B) =
    (Matrix.compRingEquiv (Fin n) E ℂ) (Matrix.diagonal _)
  rw [← map_mul,diagonal_mul_diagonal]

omit [Fintype E] [DecidableEq E] in
theorem siteStar (A : Fin n → CMat E) :
    (site A)ᴴ = site (fun i => (A i)ᴴ) := by
  ext ⟨i,u⟩ ⟨j,v⟩
  by_cases e : i = j
  · subst j
    simp [site,flat,comp_apply]
  simp [site,flat,comp_apply,e,Ne.symm e]

omit [Fintype E] in
theorem siteId : site (fun _ : Fin n => (1 : CMat E)) = 1 := by
  ext ⟨i,u⟩ ⟨j,v⟩
  by_cases h : i = j <;> simp [site,flat,comp_apply,one_apply,h]

/-- Entropy of the pinched state. The conditional matrices need not have
full rank and need not commute with each other. -/
theorem pinchedEntropy (a : Y.PosSemidef) {p : Fin n → ℝ} (hp : ∀ i, 0 < p i)
    (Q : Ensemble n E) (b : ∀ i, blk Y i i = p i • Q.state i) :
    vNEntropy (dephasePos Prod.fst a).isHermitian =
      -(∑ i, p i * Real.log (p i)) + ∑ i, p i * vNEntropy (Q.ps i).isHermitian := by
  let U (i) := (Q.basis i).val
  let μ (z : Fin n × E) := p z.1 * Q.weights z.1 z.2
  have l : (site U)ᴴ * site U = 1 := by
    rw [siteStar,siteProduct]
    simp only [U,left,siteId]
  have r : site U * (site U)ᴴ = 1 := by
    rw [siteStar,siteProduct]
    simp only [U,right,siteId]
  have diag : D μ = site (fun i => p i • D (Q.weights i)) := by
    ext ⟨i,u⟩ ⟨j,v⟩
    by_cases h : i = j
    · subst j
      simp [site,flat,comp_apply,D,diagonal_apply,μ,Complex.real_smul,Matrix.smul_apply]
    simp [site,flat,comp_apply,D,h]
  have e : dephase Prod.fst Y = site U * D μ * (site U)ᴴ := by
    rw [diag,siteStar,siteProduct,siteProduct]
    have s (i : Fin n) : U i * D (Q.weights i) * (U i)ᴴ = Q.state i :=
      (spec (Q.ps i).isHermitian).symm
    simp only [Matrix.mul_smul,Matrix.smul_mul,s,← b]
    ext ⟨i,u⟩ ⟨j,v⟩
    by_cases h : i = j
    · subst j
      simp [dephase,site,flat,comp_apply,blk]
    simp [dephase,site,flat,comp_apply,h]
  rw [vNEntropy_eq_of_unitary_diag _ _ l r μ e,Fintype.sum_prod_type,← sum_neg_distrib,
    ← sum_neg_distrib,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  change -(∑ j, p i * Q.weights i j * Real.log (p i * Q.weights i j)) =
    -(p i * Real.log (p i)) + p i * -(∑ j, Q.weights i j * Real.log (Q.weights i j))
  have t (j : E) : p i * Q.weights i j * Real.log (p i * Q.weights i j) =
      p i * Real.log (p i) * Q.weights i j + p i * (Q.weights i j * Real.log (Q.weights i j)) := by
    by_cases zero : Q.weights i j = 0
    · simp [zero]
    rw [Real.log_mul (hp i).ne' zero]
    ring
  simp only [t,sum_add_distrib,← Finset.mul_sum,Q.normalized,mul_one]
  ring

def offMass (Y : CMat (Fin n × E)) :=
  ∑ i, ∑ j, if i = j then 0 else nuclear (blk Y i j)

/-- Apply the finite optimum at all actual fidelities. -/
theorem positiveBlocks [NeZero n] [Nonempty E] (a : Y.PosSemidef) (tr : Y.trace = 1)
    (pos : ∀ i, 0 < (blk Y i i).trace.re) :
    ∃ G : RMat (Fin n), G.PosSemidef ∧ G.trace = 1 ∧
      (∀ i j, 0 ≤ G i j) ∧ 1 + offMass Y ≤ ∑ i, ∑ j, G i j ∧
      -(∑ i, G i i * Real.log (G i i)) - seriesEntropy G ≤
        vNEntropy (dephasePos Prod.fst a).isHermitian - vNEntropy a.isHermitian := by
  obtain ⟨p,hp,R,Q,sp,_,b,chi,cross⟩ := represent a tr pos
  obtain ⟨G,g,_,nn,cap⟩ := closed_bound hp sp (c := fidelities R)
    (fun i j => root_symm _ _) (fun i j _ => root_le (R.ps i) (R.ps j) (R.tr i) (R.tr j))
  refine ⟨G,g.1,tr_one sp g,nn,?_,?_⟩
  · rw [← totalEntries (tr_one sp g)]
    refine add_le_add le_rfl (sum_le_sum fun i _ => sum_le_sum fun j _ => ?_)
    by_cases h : i = j
    · simp [h]
    rw [if_neg h,if_neg h,cross]
    exact g.2.2 i j h
  · have t := cap _ R (fun _ _ _ => le_rfl)
    rw [chi] at t
    rw [pinchedEntropy a hp Q b]
    simp only [g.2.1]
    linarith

end SignalRead.Sharp
