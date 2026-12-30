import TorusGravitonEdgeBase
import TorusGravitonSampleEffects
import TorusGravitonFidelityColumn

/-! # Neutral pair entries form a positive table of total mass at most one -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair.Edge
open scoped InnerProductSpace ComplexConjugate
open LatticeCharge (Site)
open AntiWick.Infinite (End neutral Space)
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 850000
variable {i j : Site} {L M n m : ℕ} {x : ↥neutral} {z : ℂ}

open Sample (ev ev_eq)

theorem entry_inner (i : Site) (x : ↥neutral) (n m : ℕ) :
    unitEntry i x.val n m = ⟪restricted i 0 n x,restricted i 0 m x⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_right,← ContinuousLinearMap.mul_apply,
    restricted_adjoint,restricted_mul,if_pos rfl,restricted_entry]

theorem entry_diag (i : Site) (x : ↥neutral) (n : ℕ) :
    (unitEntry i x.val n n).re = ‖restricted i 0 n x‖^2 := by
  rw [entry_inner]
  exact inner_self_eq_norm_sq (𝕜:=ℂ) _

theorem entry_nonneg (i : Site) (x : ↥neutral) (n : ℕ) :
    0 ≤ (unitEntry i x.val n n).re := by
  rw [entry_diag]
  exact sq_nonneg _

theorem entry_am (i : Site) (x : ↥neutral) (n m : ℕ) :
    ‖unitEntry i x.val n m‖ ≤ ((unitEntry i x.val n n).re + (unitEntry i x.val m m).re) / 2 := by
  rw [entry_diag,entry_diag,entry_inner]
  refine (norm_inner_le_norm _ _).trans ?_
  linarith only [sq_nonneg (‖restricted i 0 n x‖-‖restricted i 0 m x‖)]

theorem entry_mass (i : Site) (L : ℕ) (x : ↥neutral) :
    ∑ n ∈ Finset.range L, (unitEntry i x.val n n).re ≤ ‖x‖^2 := by
  have h : ‖down i L * (down i L).adjoint‖ ≤ 1 := by
    have ha : ‖(down i L).adjoint‖ ≤ 1 := by
      rw [ContinuousLinearMap.adjoint.norm_map]
      exact down_norm i L
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => ?_
    rw [ContinuousLinearMap.mul_apply]
    exact ((down i L).le_of_opNorm_le (down_norm i L) _).trans (by
      rw [one_mul]
      exact (down i L).adjoint.le_of_opNorm_le ha y)
  have he := (abs_le.mp (Sample.ev_le h x)).2
  rw [down_output,ev_eq] at he
  simpa only [ContinuousLinearMap.sum_apply,inner_sum,restricted_entry,Complex.re_sum] using he

theorem entry_sum (i : Site) (L : ℕ) (hx : ‖x‖ = 1) :
    ∑ n ∈ Finset.range L, (unitEntry i x.val n n).re ≤ 1 :=
  (entry_mass i L x).trans_eq (by rw [hx,one_pow])

theorem shift_entry (i : Site) (L : ℕ) (x : ↥neutral) :
    ⟪x,shift i L x⟫_ℂ = moment L 1 (unitEntry i x.val) := by
  simp only [shift,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,inner_sum,
    inner_smul_right,restricted_entry,moment]

theorem diag_entry (i : Site) (L : ℕ) (x : ↥neutral) :
    ⟪x,diag i L x⟫_ℂ = moment L 0 (unitEntry i x.val) := by
  simp only [diag,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,inner_sum,
    inner_smul_right,restricted_entry,moment,Nat.add_zero]

theorem diag_sum (i : Site) (L : ℕ) (x : ↥neutral) :
    ev x (diag i L) = ∑ n ∈ Finset.range L, taper L n * (unitEntry i x.val n n).re := by
  simp only [ev_eq,diag_entry,moment,Nat.add_zero,Complex.re_sum,Complex.re_ofReal_mul]

#print axioms entry_inner
#print axioms entry_nonneg
#print axioms entry_am
#print axioms entry_mass
#print axioms entry_sum
#print axioms shift_entry
#print axioms diag_entry
#print axioms diag_sum

end ADM.Quantum.Osgood.Pair.Edge
