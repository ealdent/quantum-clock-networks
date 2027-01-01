import TorusGravitonShiftNorm

/-! # The exact residual reads only two diagonals of the pair table -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair
open Filter
open scoped Topology InnerProductSpace ComplexConjugate
open LatticeCharge (Site)
open AntiWick.Infinite (End neutral vacuum Space)
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 650000
variable {i j : Site} {N M n m : ℕ} {x : ↥neutral} {z : ℂ} {ε : ℝ}

theorem restricted_entry (i : Site) (x : ↥neutral) (n m : ℕ) :
    ⟪x,restricted i n m x⟫_ℂ = unitEntry i x.val n m := rfl

theorem down_entry (i : Site) (N : ℕ) (x : ↥neutral) :
    ⟪x,down i N x⟫_ℂ = ∑ n ∈ Finset.range N, unitEntry i x.val n (n+1) := by
  simp only [down,ContinuousLinearMap.sum_apply,inner_sum,restricted_entry]

theorem down_square (i : Site) (N : ℕ) (x : ↥neutral) :
    ‖down i N x‖^2 = ∑ n ∈ Finset.range N, (unitEntry i x.val (n+1) (n+1)).re := by
  rw [← show (⟪down i N x,down i N x⟫_ℂ).re = ‖down i N x‖^2 from inner_self_eq_norm_sq (𝕜:=ℂ) _,
    ← ContinuousLinearMap.adjoint_inner_right,← ContinuousLinearMap.mul_apply,down_input]
  simp only [inputBand,ContinuousLinearMap.sum_apply,inner_sum,restricted_entry,Complex.re_sum]

def rowCost (z u v : ℂ) : ℝ := u.re - 2 * (conj z * v).re

def shiftCost (z : ℂ) (N : ℕ) (r : ℕ → ℕ → ℂ) : ℝ :=
  ‖z‖^2 + ∑ n ∈ Finset.range N, rowCost z (r (n+1) (n+1)) (r n (n+1))

theorem down_cost (i : Site) (N : ℕ) (z : ℂ) (hx : ‖x‖ = 1) :
    ‖down i N x - z • x‖^2 = shiftCost z N (unitEntry i x.val) := by
  rw [norm_sub_rev,norm_sub_sq (𝕜:=ℂ),norm_smul,hx,mul_one,down_square,
    inner_smul_left,down_entry,Finset.mul_sum,RCLike.re_to_complex,Complex.re_sum]
  simp only [shiftCost,rowCost,Finset.sum_sub_distrib,← Finset.mul_sum]
  ring

theorem rowCost_error {u v u₀ v₀ : ℂ} (hu : ‖u-u₀‖ ≤ ε) (hv : ‖v-v₀‖ ≤ ε) :
    |rowCost z u v - rowCost z u₀ v₀| ≤ (1+2*‖z‖)*ε := by
  have h₁ := (Complex.abs_re_le_norm _).trans hu
  have h₂ := Complex.abs_re_le_norm (conj z * (v-v₀))
  rw [norm_mul,RCLike.norm_conj] at h₂
  have h₃ := h₂.trans (mul_le_mul_of_nonneg_left hv (norm_nonneg z))
  rw [Complex.sub_re] at h₁
  rw [mul_sub,Complex.sub_re] at h₃
  unfold rowCost
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp h₁).1,(abs_le.mp h₁).2,(abs_le.mp h₃).1,(abs_le.mp h₃).2]

#print axioms down_entry
#print axioms down_square
#print axioms down_cost
#print axioms rowCost_error

end ADM.Quantum.Osgood.Pair
