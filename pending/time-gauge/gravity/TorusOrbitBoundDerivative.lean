import TorusOrbitBoundLimit

/-! # Strong time differentiation of an arbitrary auxiliary probe -/
noncomputable section
namespace ADM.Quantum.Osgood
open Filter Set MeasureTheory
open scoped Topology Uniformity InnerProductSpace ComplexConjugate
open AntiWick (Fock Invariant turn)
open AntiWick.Infinite (AllMode neutral component End)
open AntiWick.Infinite.Packet (Labels Localized Initialized)
open TorusAtlas (Atlas Ball Coord)
open TorusAtlas.Clip (Window)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1100000
variable {F G U : ℝ → Detector} {T D C a s c : ℝ}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {u : Atlas s c}
  {w : Window u a} {α : ℝ → Labels} {ψ : ℝ → ↥neutral}

open Real (exp log)
open AntiWick.Infinite (embed)
open LatticeCharge (Site)
open TorusQuantum (Mode)
variable {A ε η δ b t : ℝ} {R S : Finset Site}

open TorusAtlas (cutoff weaken)
open TorusAtlas.Clip (data time time_mem)
open TorusQuantum (modeIn)
open AntiWick.Infinite (law operator operator_strong operator_distance)
variable {frame : ScaleTT.Frame} {H : Probe (Mode R)} {M : ℝ}

open AntiWick.Infinite (weak_integrable operator_inner difference_bound)

theorem probe_difference (A B : Probe AllMode) (r : ℝ) :
    operator (fun z => r * (A.value z - B.value z))
      (measurable_const.mul (A.measurable.sub B.measurable))
      (difference_bound A.value B.value A.bounded B.bounded r) =
        r • (A.op - B.op) := by
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_left ℂ
  intro x
  unfold Probe.op
  rw [ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,
    ← Complex.coe_smul,inner_smul_right,inner_sub_right,operator_inner,operator_inner,operator_inner,
    ← integral_sub (weak_integrable _ A.measurable A.bounded x y) (weak_integrable _ B.measurable B.bounded x y),
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  rw [Complex.ofReal_mul,Complex.ofReal_sub]
  ring

theorem probe_deriv (A : ℝ → Probe AllMode) (V : Probe AllMode)
    (hb : ∀ᶠ r in 𝓝[≠] t, ∀ z, |(r-t)⁻¹ * ((A r).value z - (A t).value z)| ≤ M)
    (h : ∀ z, HasDerivAt (fun r => (A r).value z) (V.value z) t) (x : Fock AllMode) :
    HasDerivAt (fun r => (A r).op x) (V.op x) t := by
  refine hasDerivAt_iff_tendsto_slope.mpr ?_
  have h₁ : ∀ᶠ r in 𝓝[≠] t, ∀ᵐ z ∂law AllMode,
      |(r-t)⁻¹ * ((A r).value z - (A t).value z) - V.value z| ≤ M + V.cap :=
    hb.mono fun r hr => ae_of_all _ fun z => (abs_sub _ _).trans (add_le_add (hr z) (V.bounded z))
  have h₂ : ∀ᵐ z ∂law AllMode, Tendsto (fun r => (r-t)⁻¹ * ((A r).value z - (A t).value z))
      (𝓝[≠] t) (𝓝 (V.value z)) := ae_of_all _ fun z => hasDerivAt_iff_tendsto_slope.mp (h z)
  have e := operator_strong (l:=𝓝[≠] t) (fun r z => (r-t)⁻¹ * ((A r).value z - (A t).value z))
    (fun r => measurable_const.mul ((A r).measurable.sub (A t).measurable))
    (fun r => difference_bound _ _ (A r).bounded (A t).bounded (r-t)⁻¹)
    V.value V.measurable V.bounded h₁ h₂ x
  exact e.congr' (Eventually.of_forall fun r => congrArg
    (fun B : Fock AllMode →L[ℂ] Fock AllMode => B x) (probe_difference (A r) (A t) (r-t)⁻¹))

theorem probe_add_mean (V P : Probe AllMode) {v : Fock AllMode} (hv : ‖v‖ ≤ 1) :
    (husimi v hv).mean (fun z => V.value z + P.value z) = expect (V.op + P.op) v := by
  rw [expect,ContinuousLinearMap.add_apply,inner_add_right,Complex.add_re]
  change _ = V.expect v + P.expect v
  rw [← V.mean hv,← P.mean hv]
  unfold Law.mean
  simp_rw [add_mul]
  exact integral_add (V.admissible hv) (P.admissible hv)

#print axioms probe_deriv
#print axioms probe_add_mean
end ADM.Quantum.Osgood
