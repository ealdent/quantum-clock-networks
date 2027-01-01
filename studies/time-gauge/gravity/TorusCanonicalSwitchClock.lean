import TorusCanonicalSwitchPivot
/-! # A continuous family of genuine unitary choices of the second reading -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Switch
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick.Infinite (neutral End vacuum vacuum_unit)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open TorusRead (effect effect_apply effect_selfAdjoint effect_idempotent)
open Pair.Sample (ev IsPOVM)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3600
set_option maxHeartbeats 850000
set_option maxRecDepth 3200
variable {s c a t r h δ ε : ℝ} {u : Atlas s c} {β : ScaleTT.Frame}
  {ρ : TorusQuantum.Width} {w : Window u a}
  {b p x y : ↥neutral}

open Pair (Matched)
variable (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a) (h : ℝ)

/-- Complete the late row in two steps through one fixed neutral pivot.
This avoids an undefined direction when the two readings coincide. -/
def clock (t : ℝ) : ↥neutral ≃ₗᵢ[ℂ] ↥neutral :=
  (turn vacuum_unit (pivot_unit β ρ w h)).trans
    (turn (pivot_unit β ρ w h) (Pair.unit β ρ w h t))

theorem clock_apply (t : ℝ) (x : ↥neutral) :
    clock β ρ w h t x = rotate (pivot β ρ w h) (Pair.state β ρ w h t)
      (rotate vacuum (pivot β ρ w h) x) := rfl

theorem clock_vacuum (t : ℝ) : clock β ρ w h t vacuum = Pair.state β ρ w h t := by
  rw [clock_apply,rotate_target vacuum_unit (pivot_unit β ρ w h),
    rotate_target (pivot_unit β ρ w h) (Pair.unit β ρ w h t)]

theorem clock_initial (x : ↥neutral) : clock β ρ w h 0 x = x := by
  rw [clock_apply,show Pair.state β ρ w h 0 = vacuum from run_zero β ρ w vacuum h,
    rotate_reverse vacuum_unit (pivot_unit β ρ w h)]

theorem clock_late (t : ℝ) (x : ↥neutral) :
    effect (Pair.state β ρ w h t) (clock β ρ w h t x) =
    effect (Pair.state β ρ w h t) (Pair.run β ρ w x h t) := by
  have he := (clock β ρ w h t).inner_map_map vacuum x
  rw [clock_vacuum] at he
  rw [effect_apply,effect_apply,he]
  exact congrArg (fun z : ℂ => z • Pair.state β ρ w h t)
    ((clockU (atPlanck β h) ρ w t).inner_map_map vacuum x).symm

/-- Strong continuity holds even at the launch slice. -/
theorem clock_continuous (x : ↥neutral) :
    ContinuousOn (fun t => clock β ρ w h t x) (Icc (-a) a) := by
  simp_rw [clock_apply,rotate_apply]
  have hp := orbit_continuous β ρ w h
  have hn : ∀ t ∈ Icc (-a) a, 1 - ⟪Pair.state β ρ w h t,pivot β ρ w h⟫_ℂ ≠ 0 := by
    intro t ht he
    have h0 := pivot_overlap β ρ w h (abs_le.mpr ht)
    rw [← sub_eq_zero.mp he,norm_one] at h0
    norm_num at h0
  exact continuousOn_const.sub ((((continuousOn_const.sub
    (hp.continuousOn.inner continuousOn_const)).inv₀ hn).mul
      ((continuousOn_const.sub hp.continuousOn).inner continuousOn_const)).smul
    (continuousOn_const.sub hp.continuousOn))

private theorem second_bound (ht : |t| ≤ a) (x : ↥neutral) :
    ‖rotate (pivot β ρ w h) (Pair.state β ρ w h t) x - x‖ ≤
      4 * (‖⟪pivot β ρ w h,x⟫_ℂ‖ + ‖⟪Pair.state β ρ w h t,x⟫_ℂ‖) := by
  let p := Pair.state β ρ w h t
  let q := pivot β ρ w h
  have hn : 1/2 ≤ ‖1 - ⟪p,q⟫_ℂ‖ := by
    have ha := norm_sub_norm_le (1:ℂ) ⟪p,q⟫_ℂ
    rw [norm_one] at ha
    have hh : ‖⟪p,q⟫_ℂ‖ ≤ 1/2 := pivot_overlap β ρ w h ht
    linarith
  have hi : ‖1 - ⟪p,q⟫_ℂ‖⁻¹ ≤ 2 :=
    (inv_le_comm₀ (lt_of_lt_of_le (by norm_num) hn) (by norm_num)).mpr (by simpa using hn)
  have hd : ‖q-p‖ ≤ 2 := (norm_sub_le q p).trans (by
    rw [show ‖q‖ = 1 from pivot_unit β ρ w h,show ‖p‖ = 1 from Pair.unit β ρ w h t]
    norm_num)
  change ‖rotate q p x - x‖ ≤ 4 * (‖⟪q,x⟫_ℂ‖ + ‖⟪p,x⟫_ℂ‖)
  rw [rotate_apply,sub_right_comm,sub_self,zero_sub,norm_neg,norm_smul,norm_mul,
    norm_inv,inner_sub_left]
  calc
    _ ≤ 2 * (‖⟪q,x⟫_ℂ‖ + ‖⟪p,x⟫_ℂ‖) * 2 := by gcongr; exact norm_sub_le _ _
    _ = _ := by ring

theorem clock_change (ho : ⟪vacuum,x⟫_ℂ = 0) (ht : |t| ≤ a) :
    ‖clock β ρ w h t x - x‖ ≤
      8 * ‖⟪pivot β ρ w h,x⟫_ℂ‖ + 4 * ‖⟪Pair.state β ρ w h t,x⟫_ℂ‖ := by
  let V := turn (pivot_unit β ρ w h) (Pair.unit β ρ w h t)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (V x) _).trans ?_
  have hh : ‖⟪pivot β ρ w h,vacuum⟫_ℂ‖ ≤ 1/2 := by
    rw [pivot_orthogonal,norm_zero]
    norm_num
  change ‖V (turn vacuum_unit (pivot_unit β ρ w h) x) - V x‖ + ‖V x - x‖ ≤ _
  rw [← map_sub,V.norm_map]
  refine (add_le_add (turn_bound vacuum_unit (pivot_unit β ρ w h) ho hh)
    (second_bound β ρ w h ht x)).trans_eq ?_
  ring

theorem clock_orthogonal (hx : ‖x‖ = 1) (ho : ⟪vacuum,x⟫_ℂ = 0)
    (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Matched s β →
      ∀ t : ℝ, δ ≤ |t| → |t| ≤ a → ‖clock β ρ w h t x - x‖ < ε := by
  filter_upwards [pivot_small w ρ x (show 0 < ε/16 by positivity),
    weak w ρ hx hd (show 0 < ε/8 by positivity)] with h h0 h1 β hm t ht hu
  refine (clock_change β ρ w h ho hu).trans_lt ?_
  linarith only [h0 β,h1 β hm t ht hu]

#print axioms clock_apply
#print axioms clock_vacuum
#print axioms clock_initial
#print axioms clock_late
#print axioms clock_continuous
#print axioms clock_change
#print axioms clock_orthogonal

end ADM.Quantum.Osgood.Quadratic.Canonical.Switch
