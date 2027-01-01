import TorusGravitonEdgeWeights

/-! # The tapered shift is a contraction and commutes with other sites -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair.Edge
open scoped InnerProductSpace ComplexConjugate
open LatticeCharge (Site)
open AntiWick.Infinite (End neutral Space)
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 850000
variable {i j : Site} {L M n m : ℕ} {x : ↥neutral} {z : ℂ}

theorem shift_adjoint (i : Site) (L : ℕ) :
    (shift i L).adjoint =
      ∑ n ∈ Finset.range L, (taper L n:ℂ) • restricted i (n+1) n := by
  simp only [shift,map_sum,map_smulₛₗ,Complex.conj_ofReal,restricted_adjoint]

theorem diag_adjoint (i : Site) (L : ℕ) : (diag i L).adjoint = diag i L := by
  simp only [diag,map_sum,map_smulₛₗ,Complex.conj_ofReal,restricted_adjoint]

theorem shift_input (i : Site) (L : ℕ) :
    (shift i L).adjoint * shift i L =
      ∑ n ∈ Finset.range L, ((taper L n ^ 2:ℝ):ℂ) • restricted i (n+1) (n+1) := by
  rw [shift_adjoint,shift,Finset.sum_mul]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [Finset.mul_sum,Finset.sum_eq_single_of_mem n hn,wave_smul_mul,wave_mul_smul,
    restricted_mul,if_pos rfl,smul_smul,Complex.ofReal_pow,sq]
  intro m _ hm
  rw [wave_smul_mul,wave_mul_smul,restricted_mul,if_neg (Ne.symm hm),
    wave_smul_zero,wave_smul_zero]

theorem shift_norm_sq (i : Site) (L : ℕ) (x : ↥neutral) :
    ‖shift i L x‖^2 = ∑ n ∈ Finset.range L, taper L n ^ 2 * (unitEntry i x.val (n+1) (n+1)).re := by
  rw [← show (⟪shift i L x,shift i L x⟫_ℂ).re = ‖shift i L x‖^2 from inner_self_eq_norm_sq (𝕜:=ℂ) _,
    ← ContinuousLinearMap.adjoint_inner_right,← ContinuousLinearMap.mul_apply,shift_input]
  simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,inner_sum,
    inner_smul_right,restricted_entry,Complex.re_sum,Complex.re_ofReal_mul]

theorem shift_norm (i : Site) (L : ℕ) : ‖shift i L‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => ?_
  rw [one_mul]
  have he := (down i L).le_of_opNorm_le (down_norm i L) y
  rw [one_mul] at he
  refine le_trans (le_of_sq_le_sq ?_ (norm_nonneg _)) he
  rw [shift_norm_sq,down_square]
  exact Finset.sum_le_sum fun n _ => mul_le_of_le_one_left (entry_nonneg _ _ _)
    (pow_le_one₀ (taper_nn _ _) (taper_le _ _))

private theorem commute_bands (h : i ≠ j) (L M : ℕ) (a b c d : ℕ → ℕ) :
    Commute (∑ n ∈ Finset.range L, (taper L n:ℂ) • restricted i (a n) (b n))
      (∑ m ∈ Finset.range M, (taper M m:ℂ) • restricted j (c m) (d m)) := by
  unfold Commute SemiconjBy
  rw [Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [wave_smul_mul,wave_mul_smul,wave_smul_mul,wave_mul_smul,
    (restricted_commute h _ _ _ _).eq,smul_comm]

theorem shift_commute (h : i ≠ j) (L M : ℕ) :
    Commute (shift i L) (shift j M) := commute_bands h L M id Nat.succ id Nat.succ

theorem shift_commute_adjoint (h : i ≠ j) (L M : ℕ) :
    Commute (shift i L) (shift j M).adjoint := by
  rw [shift_adjoint]
  exact commute_bands h L M id Nat.succ Nat.succ id

theorem diag_commute (h : i ≠ j) (L M : ℕ) :
    Commute (diag i L) (diag j M) := commute_bands h L M id id id id

theorem diag_shift_commute (h : i ≠ j) (L M : ℕ) :
    Commute (diag i L) (shift j M) := commute_bands h L M id id id Nat.succ

#print axioms shift_adjoint
#print axioms diag_adjoint
#print axioms shift_input
#print axioms shift_norm_sq
#print axioms shift_norm
#print axioms shift_commute
#print axioms shift_commute_adjoint
#print axioms diag_commute
#print axioms diag_shift_commute

end ADM.Quantum.Osgood.Pair.Edge
