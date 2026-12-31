import SignalInfo.Extension.Purification

noncomputable section
namespace SignalRead.Extension
open SignalRead.GMT Filter Topology SignalInfo.BlockDomination
open SignalInfo SignalLab Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {n : ℕ} {E : Type} [Fintype E] [DecidableEq E]

def flagColumn {m : ℕ} (A : Matrix (Fin m ⊕ Fin m) (Fin m) ℂ) (r : ℝ) :
    Matrix ((Fin m ⊕ Fin m) ⊕ Unit) (Fin m ⊕ Unit) ℂ :=
  fromBlocks A 0 0 (D fun _ => Real.sqrt r)

theorem columnProduct {m : ℕ} (A B : Matrix (Fin m ⊕ Fin m) (Fin m) ℂ) (r s : ℝ) :
    (flagColumn A r)ᴴ * flagColumn B s =
      fromBlocks (Aᴴ * B) 0 0 (D (fun _ : Unit => Real.sqrt r * Real.sqrt s)) := by
  rw [flagColumn,flagColumn,fromBlocks_conjTranspose,fromBlocks_multiply,ds]
  simp [D,diagonal_mul_diagonal]

theorem columnState {m : ℕ} {A : Matrix (Fin m ⊕ Fin m) (Fin m) ℂ}
    {X : Density} (e : Aᴴ * A = corner X m) :
    (flagColumn A (X.tail m))ᴴ * flagColumn A (X.tail m) = X.cut m := by
  rw [columnProduct,e,Real.mul_self_sqrt (X.tail_nonneg m)]
  rfl

theorem jointCut {X Y : Density} {w : ℕ → ℕ → ℂ} (h : Joint X Y w) (m : ℕ) :
    (∑ i ∈ range m, (w i i).re) ≤ root (X.cut m) (Y.cut m) := by
  obtain ⟨A,B,a,b,c⟩ := realizeJoint h m
  let f : Fin m ⊕ Unit → (Fin m ⊕ Fin m) ⊕ Unit := Sum.map Sum.inl id
  have inj : Function.Injective f := by
    rintro (i|i) (j|j) eq <;> simp [f] at eq ⊢
    assumption
  obtain ⟨J,j⟩ := inclusionOf f inj
  have t := overlapBound j (flagColumn A (X.tail m)) (flagColumn B (Y.tail m))
  rw [columnState a,columnState b,columnProduct,c] at t
  refine le_trans ?_ t
  simp only [Matrix.trace,diag_apply,Fintype.sum_sum_type,fromBlocks_apply₁₁,of_apply,
    fromBlocks_apply₂₂,D,diagonal_apply_eq,Fintype.sum_unique (ι := Unit),Complex.add_re,
    Complex.re_sum,Complex.ofReal_re,Finset.sum_range]
  exact le_add_of_nonneg_right (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

/-- Feasibility can be supplied directly by infinite purification overlaps,
without assuming fidelity convergence or monotonicity. -/
def overlapFeasible (R : Fin n → Density) (c : Fin n → Fin n → ℝ) :=
  ∀ i j, i ≠ j → ∃ (w : ℕ → ℕ → ℂ) (s : ℝ), Joint (R i) (R j) w ∧
    HasSum (fun k => (w k k).re) s ∧ c i j ≤ s

theorem overlapLe {R : Fin n → Density} {i j : Fin n} {w : ℕ → ℕ → ℂ} {s : ℝ}
    (h : Joint (R i) (R j) w) (tr : HasSum (fun k => (w k k).re) s) :
    s ≤ fidelity R i j := by
  apply le_of_forall_pos_le_add
  intro r hr
  rw [← sub_le_iff_le_add]
  have t := tr.tendsto_sum_nat.eventually (lt_mem_nhds (sub_lt_self s hr))
  have b (m : ℕ) : fidelities (flagged R m) i j ≤ 1 :=
    root_le ((flagged R m).ps i) ((flagged R m).ps j) ((flagged R m).tr i) ((flagged R m).tr j)
  exact le_liminf_of_le (isCoboundedUnder_ge_of_le atTop b)
    (t.mono fun m a => a.le.trans (jointCut h m))

theorem overlapTransfer {R : Fin n → Density} {c : Fin n → Fin n → ℝ}
    (ob : overlapFeasible R c) : feasible R c := by
  intro i j ne
  obtain ⟨w,s,h,tr,le⟩ := ob i j ne
  exact le.trans (overlapLe h tr)

end SignalRead.Extension
