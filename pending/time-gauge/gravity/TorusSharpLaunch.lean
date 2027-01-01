import TorusSharpLaunchLocal
import TorusSharpLaunchScale

/-! # Sharp launch on every projected preparation of a moving Einstein segment -/
noncomputable section
namespace ADM.Quantum.Sharp.Free
open Filter MeasureTheory
open scoped Topology Real InnerProductSpace ComplexConjugate
open AntiWick.Infinite (AllMode AllOcc Space neutral ket law matrix coeff momentum analyze)
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1100000

open Osgood (shearX shearP shearX_canonical shearP_canonical)
open AntiWick.Infinite.Packet
variable {i : Fin 5} {ψ : ℝ → ↥neutral} {α : Labels}

private theorem sharp_transfer {u : ℝ → ↥neutral} {c e : ℝ → ℝ} {b : ℝ}
    (hn : ∀ h > 0, ‖ψ h‖ = 1)
    (hc : Tendsto c (𝓝[>] 0) (𝓝 b)) (he : Tendsto e (𝓝[>] 0) (𝓝 0))
    (hr : ∀ h > 0, ‖u h - (c h : ℂ) • ψ h‖ = e h) :
    Tendsto (fun h => ‖u h - (b:ℂ) • ψ h‖) (𝓝[>] 0) (𝓝 0) := by
  have ht : Tendsto (fun h => e h + |c h - b|) (𝓝[>] 0) (𝓝 0) := by
    simpa using he.add (hc.sub_const b).abs
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun h => norm_nonneg _) ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have ht' := dist_triangle (u h) ((c h : ℂ) • ψ h) ((b:ℂ) • ψ h)
  rw [dist_eq_norm,dist_eq_norm,dist_eq_norm,hr h hh,← sub_smul,← Complex.ofReal_sub,
      norm_smul,hn h hh,mul_one,Complex.norm_real,Real.norm_eq_abs] at ht'
  exact ht'

/-- Closure-graph representatives converge strongly to the rescaled classical
coordinate times the same state. The label may have infinite support. -/
theorem sharp_launch (hp : Localized α ψ) (ρ : TorusQuantum.Width)
    (he : ∀ h > 0, ∃ z, EigenSlot i z (ψ h)) :
    ∃ q p : ℝ → ↥neutral,
      (∀ h > 0, (ψ h,q h) ∈ graph (Q i) ∧ (ψ h,p h) ∈ graph (P h i)) ∧
      Tendsto (fun h => ‖(positionScale ρ h : ℂ) • q h -
        (shearX ρ (α (mode i)) : ℂ) • ψ h‖) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun h => ‖(positionScale ρ h : ℂ)⁻¹ • p h -
        (shearP ρ (α (mode i)) : ℂ) • ψ h‖) (𝓝[>] 0) (𝓝 0) := by
  choose! ζ hz using he
  have hc := eigen_label_tendsto hp hz
  have hq := (shearX ρ).continuous.continuousAt.tendsto.comp hc
  have hr := (shearP ρ).continuous.continuousAt.tendsto.comp hc
  have hs : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.tendsto (0:ℝ)).mono_left
      (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)))
  have hx : Tendsto (fun h => positionScale ρ h / 2) (𝓝[>] 0) (𝓝 0) := by
    simpa [positionScale] using (((hs.const_mul (Real.sqrt 2)).div_const ρ.val).div_const 2)
  have hm : Tendsto (fun h => h / positionScale ρ h) (𝓝[>] 0) (𝓝 0) := by
    have ht : Tendsto (fun h => Real.sqrt h * ρ.val / Real.sqrt 2) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((hs.mul_const ρ.val).div_const (Real.sqrt 2))
    apply ht.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht'
    exact (momentum_rms_scale ρ ht').symm
  choose! q p h using fun h (hh : 0 < h) => (hz h hh).scaled_rms (hp.unit h hh) ρ hh
  exact ⟨q,p,fun t ht => ⟨(h t ht).1,(h t ht).2.1⟩,
    sharp_transfer hp.unit hq hx (fun t ht => (h t ht).2.2.1),
    sharp_transfer hp.unit hr hm (fun t ht => (h t ht).2.2.2)⟩

/-- Every admissible finite label is permitted to vary with h. Its possible
rounding error vanishes without a postulated rate. -/
theorem initialized_launch (hp : Initialized α ψ) (ρ : TorusQuantum.Width) (i : Fin 5) :
    ∃ q p : ℝ → ↥neutral,
      (∀ h > 0, (ψ h,q h) ∈ graph (Q i) ∧ (ψ h,p h) ∈ graph (P h i)) ∧
      Tendsto (fun h => ‖(positionScale ρ h : ℂ) • q h -
        (shearX ρ (α (mode i)) : ℂ) • ψ h‖) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun h => ‖(positionScale ρ h : ℂ)⁻¹ • p h -
        (shearP ρ (α (mode i)) : ℂ) • ψ h‖) (𝓝[>] 0) (𝓝 0) :=
  sharp_launch hp.localized ρ fun h hh => prepared_eigen (hp.prepared h hh) i

/-- Specialization to the classical chart. Its hypothesis is the launch
property of the very same family supplied by Moving.Segment.prepared. -/
theorem chart_initialized {β : ScaleTT.Frame} {ρ : TorusQuantum.Width}
    {q₀ p₀ : TorusAtlas.Coord}
    (hp : Initialized (Chart.canonical β ρ q₀ p₀) ψ) (i : Fin 5) :
    ∃ q p : ℝ → ↥neutral,
      (∀ h > 0, (ψ h,q h) ∈ graph (Q i) ∧ (ψ h,p h) ∈ graph (P h i)) ∧
      Tendsto (fun h => ‖(positionScale ρ h : ℂ) • q h -
        (q₀.1 i : ℂ) • ψ h‖) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun h => ‖(positionScale ρ h : ℂ)⁻¹ • p h -
        (p₀.1 i : ℂ) • ψ h‖) (𝓝[>] 0) (𝓝 0) := by
  simpa only [mode,shearX_canonical,shearP_canonical] using initialized_launch hp ρ i

#print axioms sharp_launch
#print axioms initialized_launch
#print axioms chart_initialized
end ADM.Quantum.Sharp.Free
