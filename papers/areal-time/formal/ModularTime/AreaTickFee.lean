import ModularTime.AreaTickCancel

/-! The compensation cost uses just the absolute overlaps with marks at distance
at least q. Each direction is counted once in a column. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Ticks
open Real Finset
open scoped InnerProductSpace
set_option maxHeartbeats 1550000

open Matrix
open scoped ComplexOrder MatrixOrder
variable {m q : ℕ} {A : Matrix (Fin m) (Fin m) ℂ}

def far (q : ℕ) (A : Matrix (Fin m) (Fin m) ℂ) (i j : Fin m) : ℝ :=
  if i.val+q ≤ j.val then ‖A i j‖ else 0

def bill (q : ℕ) (A : Matrix (Fin m) (Fin m) ℂ) (k : Fin m) : ℝ :=
  ∑ i, far q A k i + ∑ i, far q A i k

theorem patch_fee (hq : 0 < q) (k i j : Fin m) :
    ‖patch q A k (i,j)‖^2 =
    (if k=i then far q A i j else 0) + (if k=j then far q A i j else 0) := by
  simp only [patch,far]
  by_cases h : i.val+q ≤ j.val
  · by_cases hk : k = i
    · simp [h,hk,show i ≠ j by omega,amp_norm]
    simp only [if_pos h,if_neg hk,zero_add]
    split_ifs
    · exact partner_norm _
    simp
  simp [h]

theorem total_patch (hq : 0 < q) (k : Fin m) :
    (∑ p, ‖patch q A k p‖^2) = bill q A k := by
  rw [Fintype.sum_prod_type]
  simp_rw [patch_fee hq,sum_add_distrib]
  rw [bill]
  congr 1
  · rw [sum_comm]
    simp
  simp

abbrev Hull (m : ℕ) := EuclideanSpace ℂ (Fin m ⊕ Fin m × Fin m)

def plain (A : Matrix (Fin m) (Fin m) ℂ) (k : Fin m) : Hull m :=
  WithLp.toLp 2 (Sum.elim (fun i => CFC.sqrt A i k) (fun _ => 0))

def padded (q : ℕ) (A : Matrix (Fin m) (Fin m) ℂ) (k : Fin m) : Hull m :=
  WithLp.toLp 2 (Sum.elim (fun i => CFC.sqrt A i k) (patch q A k))

theorem bill_eq (hq : 0 < q) (i : Fin m) :
    ‖plain A i-padded q A i‖^2 = bill q A i := by
  rw [EuclideanSpace.norm_sq_eq,Fintype.sum_sum_type]
  simp [plain,padded,total_patch hq]

end ModularTime.Gowdy.HistoryReader.Ticks
