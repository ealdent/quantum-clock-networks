import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Calculus.SmoothSeries

/-! # The infinite oscillator and its analytic geometric series

Termwise differentiation is in the Hilbert norm on the open complex
unit disk. On every smaller ball the derivative is dominated by the
absolutely summable scalar series of differentiated monomials. -/
noncomputable section
namespace ADM.Gowdy.VolumeUV
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate ENNReal
set_option maxHeartbeats 920000
set_option maxRecDepth 3200
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3200

abbrev Oscillator := ↥(lp (fun _ : ℕ => ℂ) 2)

def ket (j : ℕ) : Oscillator := lp.single 2 j 1

theorem ket_norm (j : ℕ) : ‖ket j‖ = 1 := by
  rw [ket,lp.norm_single (by norm_num),norm_one]

theorem ket_apply (j k : ℕ) : ket j k = if k = j then 1 else 0 := by
  by_cases h : k = j
  · subst k
    rw [if_pos rfl,ket,lp.single_apply_self]
  · rw [if_neg h,ket,lp.single_apply_ne _ _ _ h]

/-- Continuous coordinate extraction on the oscillator. -/
def coordinate (j : ℕ) : Oscillator →L[ℂ] ℂ := innerSL ℂ (ket j)

theorem coordinate_apply (j : ℕ) (x : Oscillator) : coordinate j x = x j := by
  change ⟪ket j,x⟫_ℂ = _
  rw [ket,lp.inner_single_left,RCLike.inner_apply,map_one,mul_one]

theorem oscillator_norm_sq (x : Oscillator) : ‖x‖^2 = ∑' j, ‖x j‖^2 := by
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using
    lp.norm_rpow_eq_tsum (by norm_num : 0 < (2:ℝ≥0∞).toReal) x

def geometric (z : ℂ) : Oscillator := ∑' j : ℕ, z^j • ket j

def geometricPrime (z : ℂ) : Oscillator :=
  ∑' j : ℕ, ((j:ℂ)*z^(j-1)) • ket j

theorem geometric_sum {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun j : ℕ => z^j • ket j) := by
  apply Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg _) hz)
  intro j
  rw [norm_smul,norm_pow,ket_norm,mul_one]

theorem geometric_apply {z : ℂ} (hz : ‖z‖ < 1) (j : ℕ) :
    geometric z j = z ^ j := by
  rw [← coordinate_apply,geometric,(coordinate j).map_tsum (geometric_sum hz)]
  rw [tsum_eq_single j]
  · rw [map_smul,coordinate_apply,ket_apply,if_pos rfl,smul_eq_mul,mul_one]
  · intro k hk
    rw [map_smul,coordinate_apply,ket_apply,if_neg (Ne.symm hk),smul_zero]

private theorem derivative_sum {R : ℝ} (hR : 0 < R) (hr : R < 1) :
    Summable (fun j : ℕ => (j:ℝ)*R^(j-1)) := by
  have h : ‖R‖ < 1 := by rwa [Real.norm_eq_abs,abs_of_pos hR]
  refine ((summable_pow_mul_geometric_of_norm_lt_one 1 h).div_const R).congr ?_
  intro j
  cases j with
  | zero => simp
  | succ k =>
    rw [pow_one,Nat.add_sub_cancel,pow_succ,← mul_assoc,mul_div_cancel_right₀ _ hR.ne']

theorem geometric_deriv {z : ℂ} (hz : ‖z‖ < 1) :
    HasDerivAt geometric (geometricPrime z) z := by
  obtain ⟨R,hzR,hR⟩ := exists_between hz
  have hr := (norm_nonneg z).trans_lt hzR
  have hmem : z ∈ Metric.ball (0:ℂ) R := by rwa [Metric.mem_ball,dist_zero_right]
  refine hasDerivAt_tsum_of_isPreconnected
    (g := fun (j : ℕ) (w : ℂ) => w^j • ket j)
    (g' := fun (j : ℕ) (w : ℂ) => ((j:ℂ)*w^(j-1)) • ket j)
    (derivative_sum hr hR) Metric.isOpen_ball (convex_ball 0 R).isPreconnected
    (fun j w _ => (hasDerivAt_pow j w).smul_const (ket j)) ?_
    hmem (geometric_sum hz) hmem
  intro j w hw
  rw [Metric.mem_ball,dist_zero_right] at hw
  rw [norm_smul,norm_mul,norm_pow,ket_norm,mul_one,Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw.le _) (by positivity)

theorem geometricPrime_apply {z : ℂ} (hz : ‖z‖ < 1) (j : ℕ) :
    geometricPrime z j = (j:ℂ) * z^(j-1) := by
  have h := (coordinate j).hasFDerivAt.comp_hasDerivAt z (geometric_deriv hz)
  rw [← coordinate_apply]
  refine h.unique ((hasDerivAt_pow j z).congr_of_eventuallyEq ?_)
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hz)] with w hw
  exact (coordinate_apply j (geometric w)).trans (geometric_apply hw j)

#print axioms Oscillator
#print axioms ket
#print axioms ket_norm
#print axioms ket_apply
#print axioms coordinate
#print axioms coordinate_apply
#print axioms oscillator_norm_sq
#print axioms geometric
#print axioms geometricPrime
#print axioms geometric_sum
#print axioms geometric_apply
#print axioms geometric_deriv
#print axioms geometricPrime_apply

end ADM.Gowdy.VolumeUV
