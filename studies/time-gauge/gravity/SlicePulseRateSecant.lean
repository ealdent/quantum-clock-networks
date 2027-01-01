import SlicePulseRateBase

/-! # Uniform strong error proportional to the actual time separation -/
noncomputable section
namespace ADM.Slice.Kick
open Filter MeasureTheory Set
open scoped Topology InnerProductSpace ComplexConjugate Real
open Quantum Quantum.Sharp
open ADM.Gowdy.Weyl (phase phase_norm phase_add phase_cont)
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1200000

open AntiWick.Infinite (End neutral vacuum)
open Motion.Readout (meter detector hermitian contraction)
variable {a h r p : ℝ} {j : Fin 5} {ρ : TorusQuantum.Width}

open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open Motion (Launch WaveBounds)
open Motion.Readout (pointer speed speed_pos)
open AntiWick.Infinite (vacuum_unit)
open AntiWick.Infinite.Packet (vacuum_localized)
open Sharp.Free (path U_eq_packet)
open Osgood (expect UniformZero)
variable {s c T ε δ t : ℝ} {u : Atlas s c} {γ : ℝ → TorusAtlas.State}

open Osgood (Barrier Track fullBracket unitFrame shearX fullBracket_joint
  shearProbe_smooth shearDetector_lifts expect_centered)
variable {β : ScaleTT.Frame} {w : Window u a} {L : ℝ}


private theorem applied_view {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (A : TorusUnitary.Path E) (h : ℝ) (Y V : E →L[ℂ] E) (x : E)
    (t : ℝ) : HasDerivAt (fun z => (view A h Y z * V - V * view A h Y z) x)
      ((velocity A h Y t * V - V * velocity A h Y t) x) t := by
  let J := (ContinuousLinearMap.apply ℂ E x).restrictScalars ℝ
  have hd := view_deriv A h Y t
  exact J.hasFDerivAt.comp_hasDerivAt t ((hd.mul_const V).sub (hd.const_mul V))

/-- Vector control for every pair, without a lower bound on the time gap. -/
theorem strong_secant (q : Launch u a j p T ε γ) (w : Window u a) (hb : WaveBounds u a)
    (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ r t : ℝ, |r| ≤ T → |t| ≤ T →
      let V := pulse a ρ j h p
      let B := future β ρ w j h t - future β ρ w j h r
      let d := pointer u a γ j t - pointer u a γ j r
      ‖(B*V-V*B) vacuum - (d:ℂ) • V vacuum‖ ≤ δ * |t-r| := by
  filter_upwards [commutator_rate q w hb β ρ δ hδ] with h he r t hr ht
  let V := pulse a ρ j h p
  let F := future β ρ w j h
  let R := rate β ρ w j h
  let d := pointer u a γ j
  let f (v : ℝ) := (F v*V-V*F v) vacuum - (d v:ℂ) • V vacuum
  let g (v : ℝ) := (R v*V-V*R v) vacuum - Complex.ofReal (deriv d v) • V vacuum
  have hd (v : ℝ) (hv : v ∈ Icc (-T) T) : HasDerivAt f (g v) v :=
    (applied_view (path β ρ w h) h (meter a ρ j h) V vacuum v).sub
      ((pointer_derivative q (abs_le.mpr hv)).differentiableAt.hasDerivAt.ofReal_comp.smul_const _)
  have hn := (convex_Icc (-T) T).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f:=f) (f':=g) (C:=δ) (fun v hv => (hd v hv).hasDerivWithinAt)
    (fun v hv => (lt_of_abs_lt (he v (abs_le.mpr hv))).le)
    (abs_le.mp hr) (abs_le.mp ht)
  rw [Real.norm_eq_abs] at hn
  refine le_trans (le_of_eq ?_) hn
  apply congrArg Norm.norm
  change ((F t-F r)*V-V*(F t-F r)) vacuum - (↑(d t-d r) : ℂ) • V vacuum = f t - f r
  simp only [f,sub_mul,mul_sub,ContinuousLinearMap.sub_apply,Complex.ofReal_sub,sub_smul]
  abel

theorem centered_contrast (a : ℝ) (ρ : TorusQuantum.Width) (j : Fin 5) (h p : ℝ)
    (B : End) (d : ℝ) :
    let V := pulse a ρ j h p
    |contrast a ρ j h p B - d| ≤ ‖(B*V-V*B) vacuum - (d:ℂ) • V vacuum‖ := by
  let V := pulse a ρ j h p
  have hv : ‖V vacuum‖ = 1 := (pulse_norm _ _ _ _ _ _).trans vacuum_unit
  have hi : contrast a ρ j h p B - d =
      (⟪V vacuum,(B*V-V*B) vacuum - (d:ℂ) • V vacuum⟫_ℂ).re := by
    rw [inner_sub_right,inner_smul_right,inner_self_eq_norm_sq_to_K,hv,contrast_identity,
      RCLike.ofReal_one,one_pow,mul_one,Complex.sub_re,Complex.ofReal_re]
  rw [hi]
  exact (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans_eq (by rw [hv,one_mul]))

theorem contrast_sub (a : ℝ) (ρ : TorusQuantum.Width) (j : Fin 5) (h p : ℝ)
    (B C : End) :
    contrast a ρ j h p (B-C) = contrast a ρ j h p B - contrast a ρ j h p C := by
  simp only [contrast,expect,ContinuousLinearMap.sub_apply,inner_sub_right,Complex.sub_re]
  ring

theorem rate_limit (q : Launch u a j p T ε γ) (w : Window u a) (hb : WaveBounds u a)
    (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) :
    UniformZero (𝓝[>] 0) T (fun h t =>
      contrast a ρ j h p (rate β ρ w j h t) - deriv (pointer u a γ j) t) := by
  intro δ hδ
  filter_upwards [commutator_rate q w hb β ρ δ hδ] with h he t ht
  exact (centered_contrast _ _ _ _ _ _ _).trans_lt (lt_of_abs_lt (he t ht))

theorem contrast_derivative (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (j : Fin 5) (h p t : ℝ) :
    HasDerivAt (fun r => contrast a ρ j h p (future β ρ w j h r))
      (contrast a ρ j h p (rate β ρ w j h t)) t :=
  (view_expect_deriv (path β ρ w h) h (meter a ρ j h) (pulse a ρ j h p vacuum) t).sub
    (view_expect_deriv (path β ρ w h) h (meter a ρ j h) vacuum t)

theorem secant_limit (q : Launch u a j p T ε γ) (w : Window u a) (hb : WaveBounds u a)
    (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ r t : ℝ, |r| ≤ T → |t| ≤ T →
      let C := fun z => contrast a ρ j h p (future β ρ w j h z)
      |(C t - C r) - (pointer u a γ j t - pointer u a γ j r)| ≤ δ * |t-r| := by
  filter_upwards [strong_secant q w hb β ρ hδ] with h he r t hr ht
  dsimp only
  rw [← contrast_sub]
  exact (centered_contrast _ _ _ _ _ _ _).trans (he r t hr ht)

#print axioms rate_limit
#print axioms contrast_derivative
#print axioms secant_limit
#print axioms strong_secant
end ADM.Slice.Kick
