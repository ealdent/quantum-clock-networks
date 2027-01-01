import TorusCanonicalSwitchShear
import TorusCanonicalSwitchTransfer
/-! # The physical clock reads an operator-valued delay on the same states -/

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

open Pair (Matched timeMeter)
open Pair.Sample (signal)

/-- The changed state is uniformly a late vacuum amplitude plus the original
orthogonal component, on each fixed unit input away from launch. -/
theorem profile (w : Window u a) (ρ : TorusQuantum.Width) (hx : ‖x‖ = 1)
    (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Matched s β →
      ∀ t : ℝ, δ ≤ |t| → |t| ≤ a →
      ‖clock β ρ w h t x - ⟪vacuum,x⟫_ℂ • Pair.state β ρ w h t -
        (x - ⟪vacuum,x⟫_ℂ • vacuum)‖ < ε := by
  let y := x - ⟪vacuum,x⟫_ℂ • vacuum
  have hy : ⟪vacuum,y⟫_ℂ = 0 := by
    unfold y
    rw [inner_sub_right,inner_smul_right,inner_self_eq_norm_sq_to_K,vacuum_unit]
    simp
  have h1 : ‖⟪vacuum,x⟫_ℂ‖ ≤ 1 := by
    simpa only [vacuum_unit,hx,one_mul] using norm_inner_le_norm (𝕜:=ℂ) vacuum x
  filter_upwards [pivot_small w ρ y (show 0<ε/16 by positivity),
    weak w ρ hx hd (show 0<ε/16 by positivity),
    weak w ρ vacuum_unit hd (show 0<ε/16 by positivity)] with h hq hx' ho β hm t ht hu
  have hh : ‖⟪Pair.state β ρ w h t,y⟫_ℂ‖ < ε/8 := by
    unfold y
    rw [inner_sub_right,inner_smul_right]
    refine (norm_sub_le _ _).trans_lt ?_
    rw [norm_mul]
    linarith only [hx' β hm t ht hu,ho β hm t ht hu,mul_le_mul_of_nonneg_right h1
      (norm_nonneg ⟪Pair.state β ρ w h t,vacuum⟫_ℂ)]
  have hc := clock_change β ρ w h hy hu
  have hj : ‖clock β ρ w h t y - y‖ < ε :=
    hc.trans_lt (by linarith only [hq β,hh])
  unfold y at hj
  rw [map_sub,map_smul,clock_vacuum] at hj
  exact hj

theorem launch_meter (w : Window u a) (ρ : TorusQuantum.Width) (hx : ‖x‖ = 1)
    (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Matched s β → ‖timeMeter h x‖ < ε := by
  filter_upwards [Pair.strong w ρ hx he] with h hh β hm
  have h₁ := hh β hm 0 (by rw [abs_zero];exact w.pos.le)
  rw [run_zero] at h₁
  simpa only [signal,Real.tanh_zero,neg_zero,Complex.ofReal_zero,zero_smul,sub_zero] using h₁

private theorem time_sa (h : ℝ) : IsSelfAdjoint (timeMeter h) := Pair.reader_sa _

attribute [local irreducible] Pair.level Pair.timeMeter

private theorem abstract_control (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (h : ℝ) (ht : |t| ≤ a) (hx : ‖x‖ = 1) (K : ↥neutral →L[ℂ] ↥neutral)
    (hK : IsSelfAdjoint K) (hk : ‖K (pivot β ρ w h)‖ ≤ ‖K vacuum‖) :
    ‖(clock β ρ w h t).symm (K (clock β ρ w h t x)) -
        (signal t:ℂ) • effect vacuum x‖ ≤
      3 * ‖K x‖ + 17 * ‖K vacuum‖ +
      5 * ‖K (Pair.state β ρ w h t) - (signal t:ℂ) • Pair.state β ρ w h t‖ := by
  exact transfer_of_eq (b:=vacuum) (p:=Pair.state β ρ w h t) (q:=pivot β ρ w h)
    (x:=x) (K:=K) vacuum_unit (Pair.unit β ρ w h t) (pivot_unit β ρ w h) hx
    (pivot_orthogonal β ρ w h) (pivot_overlap β ρ w h ht) hK hk (signal t) (clock β ρ w h t) rfl

theorem meter_control (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (h : ℝ) (ht : |t| ≤ a) (hx : ‖x‖ = 1) :
    ‖(clock β ρ w h t).symm (timeMeter h (clock β ρ w h t x)) -
        (signal t:ℂ) • effect vacuum x‖ ≤
      3 * ‖timeMeter h x‖ + 17 * ‖timeMeter h vacuum‖ +
      5 * ‖timeMeter h (Pair.state β ρ w h t) - (signal t:ℂ) • Pair.state β ρ w h t‖ :=
  abstract_control β ρ w h ht hx (timeMeter h) (time_sa h) (pivot_meter β ρ w h)

/-- Uniform over the whole closed window, including delays shrinking to
zero. No gap in the clock readings is required for this limit. -/
theorem meter_limit (w : Window u a) (ρ : TorusQuantum.Width) (hx : ‖x‖ = 1)
    (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Matched s β →
      ∀ t : ℝ, |t| ≤ a →
      ‖(clock β ρ w h t).symm (timeMeter h (clock β ρ w h t x)) -
        (signal t:ℂ) • effect vacuum x‖ < ε := by
  have he' : 0 < ε/25 := by positivity
  filter_upwards [launch_meter w ρ hx he',launch_meter w ρ vacuum_unit he',
    Pair.strong w ρ vacuum_unit he'] with h h₁ h₂ h₃ β hm t ht
  have hx' := h₁ β hm
  have hv := h₂ β hm
  have hp : ‖timeMeter h (Pair.state β ρ w h t) -
      (signal t:ℂ) • (Pair.state β ρ w h t)‖ < ε/25 := h₃ β hm t ht
  refine (meter_control β ρ w h ht hx).trans_lt ?_
  linarith only [hx',hv,hp]

#print axioms profile
#print axioms launch_meter
#print axioms meter_control
#print axioms meter_limit

end ADM.Quantum.Osgood.Quadratic.Canonical.Switch
