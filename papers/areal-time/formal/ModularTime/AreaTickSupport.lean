import ModularTime.AreaTickFlag

/-! A list supported on a band can be read without error up to this bandwidth.
The same projections read nearby vectors with a squared distance bound. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Ticks
open Real Finset
open scoped InnerProductSpace
set_option maxHeartbeats 1550000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {m q : ℕ} {v : Fin m → E}

def separated (q : ℕ) (v : Fin m → E) : Prop :=
  ∀ i j : Fin m, i.val+q ≤ j.val → ⟪v i,v j⟫_ℂ = 0

def loss (q : ℕ) (w : Fin (m+1) → Fin m → E) (i : Fin m) :=
  ∑ k, if k.val ≤ i.val ∧ i.val < k.val+q then 0 else ‖w k i‖^2

theorem late {i : Fin m} {k : ℕ} (h : i.val < k) :
    (past v k).starProjection (v i) = v i := by
  apply Submodule.starProjection_eq_self_iff.mpr
  unfold past
  split
  · exact Submodule.subset_span ⟨i,h,rfl⟩
  · exact Submodule.mem_top

theorem early (hv : separated q v) {i : Fin m} {k : ℕ} (h : k+q ≤ i.val+1)
    (hk : k ≤ m) : (past v k).starProjection (v i) = 0 := by
  apply (Submodule.starProjection_apply_eq_zero_iff _).mpr
  rw [past,if_pos hk,Submodule.mem_orthogonal]
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j,hj,rfl⟩ := hx
    exact hv j i (by omega)
  | zero => exact inner_zero_left _
  | add x y _ _ hx hy => rw [inner_add_left,hx,hy,zero_add]
  | smul a x _ hx => rw [inner_smul_left,hx,mul_zero]

theorem outside (hv : separated q v) {i : Fin m} {k : ℕ}
    (h : ¬(k ≤ i.val ∧ i.val < k+q)) : select v k (v i) = 0 := by
  rw [select,ContinuousLinearMap.sub_apply]
  rcases lt_or_ge i.val k with h'|h'
  · rw [late (by omega : i.val < k+1),late h',sub_self]
  rw [early hv (by omega) (by omega),early hv (by omega) (by omega),sub_self]

theorem close_error (hv : separated q v) (z : Fin m → E) (i : Fin m) :
    loss q (fun k j => select v k.val (z j)) i ≤ ‖z i-v i‖^2 := by
  rw [← select_norm v (z i-v i)]
  apply sum_le_sum
  intro k _
  split_ifs with h
  · exact sq_nonneg _
  rw [map_sub,outside hv h,sub_zero]

end ModularTime.Gowdy.HistoryReader.Ticks
