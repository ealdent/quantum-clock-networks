import TorusGravitonStrong
import TorusGravitonCentralCross

/-! # Uniform pair-meter residuals on compact sets of fixed neutral inputs -/
noncomputable section
namespace ADM.Slice.Tidal.Fock.Nonlinear
open Filter Set
open ADM.Quantum
open ADM.Quantum.TorusAtlas (Atlas)
open ADM.Quantum.TorusAtlas.Clip (Window)
open ADM.Quantum.AntiWick.Infinite (End)
open ADM.Quantum.Osgood.Pair (run run_norm run_zero run_diff Matched strong timeMeter reader_sa
  reader_norm signal_size)
open ADM.Quantum.Osgood.Pair.Sample (Hilbert signal signal_gap)
open ADM.Quantum.Osgood.Pair.Central (matrix_bound)
open scoped Real Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
variable {s c a ε δ h r t : ℝ} {u : Atlas s c} {β : ScaleTT.Frame}
  {K L : Set Hilbert} {x y : Hilbert}

theorem strong_vector (w : Window u a) (ρ : TorusQuantum.Width)
    (x : Hilbert) (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Matched s β → ∀ t : ℝ, |t| ≤ a →
      ‖timeMeter h (run β ρ w x h t) - (signal t:ℂ) • run β ρ w x h t‖ < ε := by
  by_cases hx : x = 0
  · refine Eventually.of_forall fun _ _ _ _ _ => ?_
    simpa [hx,run] using he
  let y := (‖x‖:ℂ)⁻¹ • x
  have hp := norm_pos_iff.mpr hx
  have hy : ‖y‖ = 1 := by
    unfold y
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hp.le,
      inv_mul_cancel₀ hp.ne']
  have hc : (‖x‖:ℂ) • y = x := smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr hp.ne') x
  filter_upwards [strong w ρ hy (div_pos he hp)] with h he' β hm t ht
  have hu : run β ρ w x h t = (‖x‖:ℂ) • run β ρ w y h t := by
    unfold run
    rw [← map_smul,hc]
  rw [hu,map_smul,smul_comm (signal t:ℂ),← smul_sub,norm_smul,Complex.norm_real,
    Real.norm_of_nonneg hp.le]
  exact (lt_div_iff₀' hp).mp (he' β hm t ht)

theorem strong_compact (w : Window u a) (ρ : TorusQuantum.Width) (hK : IsCompact K) (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Matched s β → ∀ t : ℝ, |t| ≤ a →
      ∀ x ∈ K, ‖timeMeter h (run β ρ w x h t) - (signal t:ℂ) • run β ρ w x h t‖ < ε := by
  obtain ⟨Y,_,hY,hcover⟩ := hK.finite_cover_balls (show 0 < ε/4 by positivity)
  have hfinite := (eventually_all_finite hY).mpr fun y _ => strong_vector w ρ y (half_pos he)
  filter_upwards [hfinite] with h hh β hm t ht x hx
  obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (hcover hx)
  rw [Metric.mem_ball,dist_eq_norm] at hxy
  let X := run β ρ w x h t
  let Y := run β ρ w y h t
  have hs : |signal t| ≤ 1 := by
    refine (signal_size ht).trans ?_
    rw [Real.tanh_eq_sinh_div_cosh,div_le_one (Real.cosh_pos a)]
    exact (Real.sinh_lt_cosh a).le
  have h₁ : ‖timeMeter h X - timeMeter h Y‖ < ε/4 := by
    rw [← map_sub]
    exact ((timeMeter h).le_of_opNorm_le (reader_norm _) _).trans_lt
      (by rw [one_mul]; exact (run_diff β ρ w x y h t).trans_lt hxy)
  have h₂ : ‖(signal t:ℂ) • Y - (signal t:ℂ) • X‖ < ε/4 := by
    rw [norm_sub_rev,← smul_sub,norm_smul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs).trans_lt
      ((run_diff β ρ w x y h t).trans_lt hxy)
  have h₃ : ‖timeMeter h Y - (signal t:ℂ) • Y‖ < ε/2 := hh y hy β hm t ht
  refine (norm_sub_le_norm_sub_add_norm_sub _ (timeMeter h Y) _).trans_lt ?_
  refine lt_of_le_of_lt (add_le_add le_rfl
    (norm_sub_le_norm_sub_add_norm_sub _ ((signal t:ℂ) • Y) _)) ?_
  exact (add_lt_add h₁ (add_lt_add h₃ h₂)).trans_eq (by ring)

#print axioms strong_vector
#print axioms strong_compact
end ADM.Slice.Tidal.Fock.Nonlinear
