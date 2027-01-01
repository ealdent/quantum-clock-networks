import ModularTime.AreaTickFee

/-! A single interval decision with simultaneous per-column guarantees, given only
the Gram matrix. The last outcome may be relabelled arbitrarily. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Ticks
open Real Finset
open scoped InnerProductSpace
set_option maxHeartbeats 1550000

open Matrix
open scoped ComplexOrder MatrixOrder
variable {m q : ℕ} {A : Matrix (Fin m) (Fin m) ℂ}

theorem root_inner (ha : A.PosSemidef) (i j : Fin m) :
    (∑ k, ⟪CFC.sqrt A k i,CFC.sqrt A k j⟫_ℂ) = A i j := by
  have hh := congrFun (congrFun (Marks.equal_gram ha) i) j
  rw [Matrix.mul_apply] at hh
  refine Eq.trans (sum_congr rfl ?_) hh
  intro k _
  rw [RCLike.inner_apply,conjTranspose_apply,mul_comm]
  rfl

theorem plain_gram (ha : A.PosSemidef) (i j : Fin m) :
    ⟪plain A i,plain A j⟫_ℂ = A i j := by
  rw [PiLp.inner_apply,Fintype.sum_sum_type]
  change (∑ k, ⟪CFC.sqrt A k i,CFC.sqrt A k j⟫_ℂ) +
    (∑ _ : Fin m × Fin m, ⟪(0:ℂ),(0:ℂ)⟫_ℂ) = _
  rw [root_inner ha]
  simp

theorem padded_band (hq : 0 < q) (ha : A.PosSemidef) : separated q (padded q A) := by
  intro i j hij
  rw [PiLp.inner_apply,Fintype.sum_sum_type]
  change (∑ k, ⟪CFC.sqrt A k i,CFC.sqrt A k j⟫_ℂ) +
    (∑ p, ⟪patch q A i p,patch q A j p⟫_ℂ) = 0
  rw [root_inner ha,patch_cancel hq hij,add_neg_cancel]

def window (q : ℕ) (A : Matrix (Fin m) (Fin m) ℂ) (k : Fin (m+1)) (i : Fin m) :=
  select (padded q A) k.val (plain A i)

theorem window_gram (ha : A.PosSemidef) (q : ℕ) (i j : Fin m) :
    (∑ k, ⟪window q A k i,window q A k j⟫_ℂ) = A i j := by
  unfold window
  rw [select_gram,plain_gram ha]

theorem window_loss (hq : 0 < q) (ha : A.PosSemidef) (i : Fin m) :
    loss q (window q A) i ≤ bill q A i := by
  exact (close_error (padded_band hq ha) (plain A) i).trans_eq (bill_eq hq i)

theorem window_exact (hq : 0 < q) (ha : A.PosSemidef)
    (hz : ∀ i j : Fin m, i.val+q ≤ j.val → A i j = 0) (i : Fin m) :
    loss q (window q A) i = 0 := by
  have he (a b : Fin m) : far q A a b = 0 := by
    unfold far
    split_ifs with h
    · rw [hz a b h,norm_zero]
    rfl
  refine le_antisymm ((window_loss hq ha i).trans_eq ?_) ?_
  · simp [bill,he]
  apply sum_nonneg
  intro k _
  split_ifs <;> positivity

end ModularTime.Gowdy.HistoryReader.Ticks
