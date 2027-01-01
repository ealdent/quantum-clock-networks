import TorusPacketSymmetry
import VolumeLawIntegrate

/-! # Exact circle averaging of the Husimi integral for any physical vector -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Packet
open Filter MeasureTheory Set
open scoped Topology Real BigOperators ComplexConjugate InnerProductSpace ENNReal
open LatticeCharge (Site)
open TorusQuantum (Mode Occ)
open TorusSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1150000

variable {S : Finset Site}


def circle (j : I) (f : Labels → ℝ) (y : Labels) : ℝ :=
  (2*π)⁻¹ * ∫ t in 0..2*π, f (turn (component j) t y)

variable {f : Labels → ℝ} {C : ℝ}

theorem circle_continuous (j : I) (hc : Continuous f) : Continuous (circle j f) := by
  refine continuous_const.mul ?_
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  exact hc.comp (turn_continuous j)

theorem circle_bound (j : I) (hb : ∀ y, |f y| ≤ C) (y : Labels) : |circle j f y| ≤ C := by
  have ht : 0 < 2*π := Real.two_pi_pos
  rw [circle,abs_mul,abs_of_pos (inv_pos.mpr ht),inv_mul_le_iff₀ ht,mul_comm (2 * π) C,← Real.norm_eq_abs]
  have he := intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=2*π)
    (f:=fun t => f (turn (component j) t y)) (C:=C)
    (fun _ _ => by rw [Real.norm_eq_abs]; apply hb)
  rwa [sub_zero,abs_of_pos ht] at he

theorem circle_invariant (j : I) (hc : Continuous f) : Invariant (component j) (circle j f) := by
  intro s y
  have ht : Continuous (fun t => f (turn (component j) t y)) := by
    refine hc.comp (f:=fun t : ℝ => turn (component j) t y) ?_
    apply continuous_pi
    intro i
    simp only [turn,Bargmann.phase]
    fun_prop
  have hp : Function.Periodic (fun t => f (turn (component j) t y)) (2*π) :=
    fun t => congrArg f (turn_period j y t)
  simp only [circle,turn_compose]
  have he := intervalIntegral.integral_comp_add_right (a:=0) (b:=2*π)
    (fun t => f (turn (component j) t y)) s
  rw [zero_add,add_comm (2*π) s,VolumeLaw.periodic_integral ht hp] at he
  rw [he]

theorem circle_preserves (j : I) {k : I} (hi : Invariant (component k) f) :
    Invariant (component k) (circle j f) := by
  intro s y
  unfold circle
  simp_rw [turn_commute j k _ s,hi s]

theorem husimi_circle (j : I) (x : ↥neutral) (h : ℝ)
    (hc : Continuous f) (hb : ∀ y, |f y| ≤ C) :
    husimi x h (circle j f) = husimi x h f := by
  let ρ : Labels → ℝ := fun y => ‖analyze AllMode x.val y‖^2
  let F : Labels → ℝ → ℝ := fun y t => f (turn (component j) t (Real.sqrt h • y)) * ρ y
  have hi : Integrable ρ (law AllMode) := by
    simpa only [one_mul] using diagonal_integrable (fun _ => (1:ℝ)) measurable_const
      (C:=1) (fun _ => by simp) x.val
  have hm : Measurable ρ :=
    (Lp.stronglyMeasurable (analyze AllMode x.val)).measurable.norm.pow_const 2
  have ht : Continuous (fun p : Labels × ℝ =>
      f (turn (component j) p.2 (Real.sqrt h • p.1))) :=
    (hc.comp (turn_continuous j)).comp
      ((continuous_const.smul continuous_fst).prodMk continuous_snd)
  let m := (volume : Measure ℝ).restrict (Ioc 0 (2*π))
  have hk : Integrable (Function.uncurry F) ((law AllMode).prod m) := by
    refine ((hi.comp_fst m).const_mul C).mono'
      (ht.measurable.mul (hm.comp measurable_fst)).aestronglyMeasurable ?_
    filter_upwards with p
    change ‖f _ * ρ p.1‖ ≤ C * ρ p.1
    rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ ρ p.1 from sq_nonneg _)]
    exact mul_le_mul_of_nonneg_right (hb _) (sq_nonneg _)
  have he : husimi x h (circle j f) =
      (2*π)⁻¹ * ∫ y, ∫ t, F y t ∂m ∂law AllMode := by
    rw [husimi,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    rw [circle,intervalIntegral.integral_of_le Real.two_pi_pos.le,mul_assoc,← integral_mul_const]
  rw [he,integral_integral_swap hk]
  have hinner : (fun t => ∫ y, F y t ∂law AllMode) = fun _ => husimi x h f :=
    funext fun t => husimi_turn j t x h f
  change (2*π)⁻¹ * ∫ t, (fun t => ∫ y, F y t ∂law AllMode) t ∂m = _
  rw [hinner]
  unfold m
  rw [← intervalIntegral.integral_of_le Real.two_pi_pos.le,intervalIntegral.integral_const,
    sub_zero,smul_eq_mul,inv_mul_cancel_left₀ Real.two_pi_pos.ne']

#print axioms circle_invariant
#print axioms husimi_circle

end ADM.Quantum.AntiWick.Infinite.Packet
