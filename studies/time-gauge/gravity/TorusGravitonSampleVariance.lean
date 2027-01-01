import TorusGravitonSampleMoments

/-! # Exact mean and quadratic loss before clock calibration -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 950000
open AntiWick.Infinite (neutral End)
namespace Sample
variable {K : AntiWick.Infinite.End} {x : Hilbert} {n : ℕ} {T t ε y : ℝ}

open Finset

/-- The reported signal on outcome k. Only positive resolutions n are used. -/
def raw (n : ℕ) (k : Fin (n+1)) : ℝ := 2*k.val/n - 1

theorem raw_range (hn : 0 < n) (k : Fin (n+1)) : |raw n k| ≤ 1 := by
  have h : 0 < (n : ℝ) := by exact_mod_cast hn
  have hi : (k.val:ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ k.isLt
  unfold raw
  rw [abs_le]
  constructor
  · linarith [show 0 ≤ 2 * (k.val:ℝ) / n by positivity]
  linarith [show 2 * (k.val:ℝ)/n ≤ 2 from (div_le_iff₀ h).mpr (by linarith)]

private theorem yes_ev (K : End) (x : Hilbert) :
    ev x (yes K) = 1/2 * (‖x‖^2 + ev x K) := by
  rw [yes,ev_real,map_add,ev_one]

private theorem yes_ev_sq (ha : IsSelfAdjoint K) (x : Hilbert) :
    ev x (yes K ^ 2) = 1/4 * (‖x‖^2 + 2 * ev x K + ‖K x‖^2) := by
  have h : (1+K)*(1+K) = 1+K+K+K^2 := by
    rw [add_mul,one_mul,mul_add,mul_one,sq]
    abel
  rw [yes,sq,mix,h,ev_real,ev_real,map_add,map_add,map_add,ev_one,ev_square ha]
  ring

private theorem residual_sq (K : End) (x : Hilbert) (y : ℝ) :
    ‖K x - (y:ℂ) • x‖^2 = ‖K x‖^2 - 2 * (y * ev x K) + y^2 * ‖x‖^2 := by
  have h : (⟪K x,x⟫_ℂ).re = ev x K := inner_re_symm (𝕜:=ℂ) _ _
  have e := norm_sub_sq (𝕜:=ℂ) (K x) ((y:ℂ) • x)
  change _ = ‖K x‖^2 - 2 * (⟪K x,(y:ℂ) • x⟫_ℂ).re + ‖(y:ℂ) • x‖^2 at e
  rw [e,inner_smul_right,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,h,
    norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]

theorem raw_mean (K : End) (hn : 0 < n) (x : Hilbert) :
    ∑ k, raw n k * prob K n x k = ev x K := by
  have h : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have he (k : Fin (n+1)) : raw n k * prob K n x k =
      2/n * (k.val * prob K n x k) - prob K n x k := by unfold raw; ring
  simp_rw [he]
  rw [sum_sub_distrib,← Finset.mul_sum,prob_first,prob_sum,yes_ev]
  field_simp
  ring

def loss (K : End) (n : ℕ) (x : Hilbert) (y : ℝ) :=
  ∑ k, (raw n k - y)^2 * prob K n x k

theorem loss_eq (ha : IsSelfAdjoint K) (hn : 0 < n) (x : Hilbert) (y : ℝ) :
    loss K n x y = ‖K x - (y:ℂ) • x‖^2 + (‖x‖^2 - ‖K x‖^2)/n := by
  have h : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have he (k : Fin (n+1)) : (raw n k - y)^2 * prob K n x k =
      4/(n:ℝ)^2 * ((k.val:ℝ)^2 * prob K n x k) -
        4*(1+y)/n * (k.val * prob K n x k) + (1+y)^2 * prob K n x k := by
    unfold raw
    ring
  unfold loss
  simp_rw [he]
  rw [sum_add_distrib,sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum,
    prob_second K hn,prob_first,prob_sum,yes_ev,yes_ev_sq ha,residual_sq]
  field_simp
  ring

theorem loss_bound (ha : IsSelfAdjoint K) (hn : 0 < n) (hx : ‖x‖ = 1) (y : ℝ) :
    loss K n x y ≤ ‖K x - (y:ℂ) • x‖^2 + 1/(n:ℝ) := by
  rw [loss_eq ha hn,hx,one_pow]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right (sub_le_self _ (sq_nonneg _))
    (Nat.cast_nonneg _))

#print axioms raw_mean
#print axioms loss_eq
#print axioms loss_bound

end Sample
end ADM.Quantum.Osgood.Pair
