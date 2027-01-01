import SliceFamilyShear

/-! # A spatial metric clock with an actual finite-width state and one fixed effect -/
noncomputable section
namespace ADM.Slice.Family
open Filter Set
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3300
set_option maxHeartbeats 1300000
open Quantum.TorusAtlas (Atlas Gauge)
open Quantum.Motion (Launch)
open Signal (segment ruler mix rate)
open Pair Shift
open scoped BoundedContinuousFunction

variable {s c a T ε p t r : ℝ} {u : Atlas s c} {j : Fin 5} {γ : ℝ → Quantum.TorusAtlas.State}
variable (q : Launch u a j p T ε γ) (b : Gauge u)

open scoped InnerProductSpace
open Quantum.Motion.Readout (speed_pos)

/-- One time-independent binary effect on the history Hilbert space. -/
def effect : Op H := (1/2 : ℝ) • (1 : Op H) + shear q 0

theorem effect_self : IsSelfAdjoint (effect q) := by
  rw [IsSelfAdjoint,effect,star_add,star_smul,star_trivial,star_one,shear_self q 0]

theorem effect_mean (ψ : H) :
    (⟪ψ, effect q ψ⟫_ℂ).re = 1/2 * ‖ψ‖^2 + (⟪ψ,shear q 0 ψ⟫_ℂ).re := by
  rw [effect,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.one_apply,inner_add_right,← Complex.coe_smul,inner_smul_right,
    Complex.add_re,Complex.re_ofReal_mul]
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]
  rfl

/-- Both effects are positive, with a strict uniform margin. -/
theorem effect_bounds (ψ : H) :
    1/4 * ‖ψ‖^2 ≤ (⟪ψ,effect q ψ⟫_ℂ).re ∧ (⟪ψ,effect q ψ⟫_ℂ).re ≤ 3/4 * ‖ψ‖^2 := by
  have he : |(⟪ψ,shear q 0 ψ⟫_ℂ).re| ≤ 1/4 * ‖ψ‖^2 := calc
    _ ≤ ‖ψ‖ * ‖shear q 0 ψ‖ := (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
    _ ≤ ‖ψ‖ * ((1/4) * ‖ψ‖) := mul_le_mul_of_nonneg_left
      (((shear q 0).le_opNorm ψ).trans (mul_le_mul_of_nonneg_right (shear_norm q 0)
        (norm_nonneg ψ))) (norm_nonneg ψ)
    _ = _ := by ring
  rw [effect_mean]
  constructor <;> linarith only [(abs_le.mp he).1,(abs_le.mp he).2]

def probability (ψ : H) (t : ℝ) : ℝ := (⟪U t ψ,effect q (U t ψ)⟫_ℂ).re

theorem probability_eq (ψ : H) (t : ℝ) :
    probability q ψ t = 1/2 * ‖ψ‖^2 + (⟪ψ,shear q t ψ⟫_ℂ).re := by
  rw [probability,effect_mean,(U t).norm_map]
  have he : U t (shear q t ψ) = shear q 0 (U t ψ) := by
    simp only [shear,Shift.view,ContinuousLinearMap.mul_apply,unitary_apply,← U_add,
      add_neg_cancel,neg_zero,U_zero,zero_add]
  rw [← he,(U t).inner_map_map]

theorem probability_rate {ψ : H} (hn : ‖ψ‖ = 1) (hψ : Supported (center T) ψ)
    (hr : |r| ≤ T/4) (ht : |t| ≤ T/4) (hrt : r ≤ t) :
    Quantum.Motion.Readout.speed u a j p * (t-r) ≤ probability q ψ t - probability q ψ r := by
  rw [probability_eq,probability_eq,add_sub_add_left_eq_sub]
  exact shear_rate q hn hψ hr ht hrt

/-- Arbitrarily small nonzero launches in either branch, all five shear slots.
One fixed initial state and one effect suffice for strict separation of the
Born probabilities throughout the indicated quarter-window. -/
theorem examples (s : ℝ) (hc : c ≠ 0) :
    ∃ (u : Atlas s c) (a : ℝ), Nonempty (Gauge u) ∧
      ∀ j : Fin 5, ∀ δ : ℝ, 0 < δ → ∃ (p T ε : ℝ) (γ : ℝ → Quantum.TorusAtlas.State)
        (q : Launch u a j p T ε γ) (ψ : H),
        0 < T ∧ p ≠ 0 ∧ |p| < δ ∧ ‖ψ‖ = 1 ∧ Supported (center T) ψ ∧
        (∀ (b : Gauge u) (t : ℝ), |t| ≤ T/2 →
          Fits (spacetime b (segment q) q.duration) (tensor b (segment q) q.duration)
            t (shear q t)) ∧
        ∀ r t : ℝ, |r| ≤ T/4 → |t| ≤ T/4 → r < t → probability q ψ r < probability q ψ t := by
  obtain ⟨u⟩ := Quantum.TorusAtlas.atlas_exists s hc
  obtain ⟨a,w,_⟩ := Quantum.Motion.valid_window u
  refine ⟨u,a,Quantum.TorusAtlas.gauge_exists u,fun j δ hδ => ?_⟩
  obtain ⟨p,T,ε,γ,hp,q⟩ := Quantum.Motion.launch w j hδ
  obtain ⟨n,hn⟩ := (center_packet q.duration).exists
  refine ⟨p,T,ε,γ,q,packet n,q.duration,q.nonzero,hp,packet_norm n,hn,
    fun b _ ht => shear_fits q b ht,fun r t hr ht hrt => ?_⟩
  exact sub_pos.mp ((mul_pos (speed_pos (Signal.radius_pos q) q.clock) (sub_pos.mpr hrt)).trans_le
    (probability_rate q (packet_norm n) hn hr ht hrt.le))

#print axioms effect_self
#print axioms effect_bounds
#print axioms probability_eq
#print axioms probability_rate
#print axioms examples

end ADM.Slice.Family
