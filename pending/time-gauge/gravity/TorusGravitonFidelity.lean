import TorusGravitonFidelityDefect

/-! # Pair fidelity alone controls the lowering residual -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Classical
open LatticeCharge (Site)
open AntiWick.Infinite (End neutral)
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 650000
variable {i : Site} {L n : ℕ} {x : ↥neutral} {z : ℂ}

private theorem fidelity_cauchy (a b r : ℝ) (hr : r ≤ 1) (hr₀ : 0 ≤ r) :
    ((1+r)*a + Real.sqrt (1-r^2)*b)^2 ≤ 4*(a^2+b^2) := by
  let d := Real.sqrt (1-r^2)
  have hd : d^2 = 1-r^2 := Real.sq_sqrt (sub_nonneg.mpr (pow_le_one₀ hr₀ hr))
  have h : (1+r)^2 + d^2 ≤ 4 := by rw [hd]; linarith only [hr]
  calc
    _ ≤ ((1+r)^2+d^2)*(a^2+b^2) := by
      change ((1+r)*a + d*b)^2 ≤ _
      linarith only [sq_nonneg ((1+r)*b-d*a)]
    _ ≤ _ := mul_le_mul_of_nonneg_right h (by positivity)

/-- The unnormalised overlap already charges for the geometric boundary tail.
This estimate requires only one real number from the pair table. -/
theorem fidelity_loss_bound (i : Site) (n : ℕ) (hx : ‖x‖ = 1) (hz : ‖z‖ ≤ 1) :
    ‖down i n x - z • x‖^2 ≤ 4 * (1-(overlap (n+1) z (unitEntry i x.val)).re) := by
  let y := waveEffect i (n+1) z x
  have h₁ : ‖down i n (x-y)‖ ≤ 1 * ‖x-y‖ := (down i n).le_of_opNorm_le (down_norm i n) _
  have h₂ : ‖down i n (x-y) - z • (x-y)‖ ≤ (1+‖z‖) * ‖x-y‖ := by
    rw [add_mul]
    exact (norm_sub_le _ _).trans (add_le_add h₁ (norm_smul _ _).le)
  rw [← fidelity_loss i (n+1) hx hz]
  refine le_trans ?_ (fidelity_cauchy _ _ _ hz (norm_nonneg z))
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  rw [show down i n x - z • x = (down i n (x-y) - z • (x-y)) + (down i n y - z • y)
    from by rw [map_sub,smul_sub]; abel]
  exact (norm_add_le _ _).trans (add_le_add h₂ (fidelity_boundary i n x z))

theorem fidelity_residual_sq (i : Site) (n : ℕ) (hx : ‖x‖ = 1) (hz : ‖z‖ ≤ 1) :
    ‖down i n x - z • x‖^2 ≤ 4 * ‖overlap (n+1) z (unitEntry i x.val) - 1‖ := by
  have h := Complex.abs_re_le_norm (overlap (n+1) z (unitEntry i x.val) - 1)
  rw [Complex.sub_re,Complex.one_re] at h
  exact (fidelity_loss_bound i n hx hz).trans (mul_le_mul_of_nonneg_left
    (by linarith only [(abs_le.mp h).1]) (by norm_num))

theorem fidelity_residual (i : Site) (n : ℕ) (hx : ‖x‖ = 1) (hz : ‖z‖ ≤ 1) :
    ‖down i n x - z • x‖ ≤ 2 * Real.sqrt ‖overlap (n+1) z (unitEntry i x.val) - 1‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (norm_nonneg _),show (2:ℝ)^2 = 4 by norm_num]
  exact fidelity_residual_sq i n hx hz

#print axioms fidelity_loss_bound
#print axioms fidelity_residual_sq
#print axioms fidelity_residual

end ADM.Quantum.Osgood.Pair
