import TorusOrbitFlowShearProbe

/-! # Removing bounded replacements in the limiting shear equations -/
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

open AntiWick.Infinite
open LatticeCharge (Site)
open TorusQuantum (Mode)
open TorusAtlas.Clip (time time_mem rawQ_cont rawP_cont check_cont)
variable {R : Finset Site} {B : Detector} {H : Probe (Mode R)} {frame : ScaleTT.Frame}

open TorusAtlas (State shearUnit)
open TorusAtlas.Clip (single single_le identity_on ProfileReduction)
open scoped ContDiff
variable {x p : ℝ → Coord} {g : Fin 5} {t r : ℝ}


theorem shearProbe_quad (hr : 0 < r) (g : Fin 5) (L : ℂ →L[ℝ] ℝ)
    {z : TestMode → ℂ} (hz : |L (z (.inl g))| < r/2) (i : TestMode) (v : ℂ) :
    quadrature 1 (shearProbe hr g L) i v z =
      L (axis i v (.inl g)) / Real.sqrt 2 := by
  have he : HasDerivAt (fun l : ℝ => L ((z + l • axis i v) (.inl g)))
      (L (axis i v (.inl g))) 0 := by
    simp only [Pi.add_apply,Pi.smul_apply,map_add,map_smul,smul_eq_mul]
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const (L (axis i v (.inl g)))).const_add (L (z (.inl g)))
  apply real_quadrature
  refine he.congr_of_eventuallyEq ?_
  have hb := he.continuousAt.abs.eventually (gt_mem_nhds
    (show |L ((z + (0:ℝ) • axis i v) (.inl g))| < r/2 from by simpa using hz))
  exact hb.mono fun _ hy => shear_clip_eq hr hy

theorem shearProbe_bracket (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (w : Window u a) (t : ℝ) (hr : 0 < r) (g : Fin 5) (L : ℂ →L[ℝ] ℝ)
    {z : Labels} (hz : |L (z (.inl g))| < r/2) :
    fullBracket (unitFrame β) ρ w t (shearProbe_smooth hr g L) z =
      L 1 / Real.sqrt 2 *
        quadrature 1 (clockK (unitFrame β) ρ w t).toProbe (.inl g) Complex.I z -
      L Complex.I / Real.sqrt 2 *
        quadrature 1 (clockK (unitFrame β) ρ w t).toProbe (.inl g) 1 z := by
  rw [fullBracket_formula]
  have h₀ : (unitFrame β).hbar = 1 := by simp [ScaleTT.Frame.hbar,unitFrame]
  have h₁ : |L ((z ∘ embed ∅) (.inl g))| < r/2 := hz
  simp only [h₀,shearProbe_quad hr g L h₁]
  rw [Finset.sum_eq_single (.inl g)]
  · simp only [axis,Pi.single_eq_same]
    rfl
  · intro i _ hi
    simp only [axis,Pi.single_eq_of_ne (Ne.symm hi),map_zero,zero_div,zero_mul,sub_zero]
  · simp

/-- Arbitrary real linear functionals of each homogeneous complex amplitude.
Continuity of the reference yields a neighborhood on which the bounded
detector agrees with the original linear functional. -/
theorem Comparison.shear_rate (e : Comparison T D C β ρ w F G)
    (q : Track T F α) (hp : Localized (α 0) ψ)
    (g : Fin 5) (L : ℂ →L[ℝ] ℝ) (ht : |t| < T) :
    HasDerivAt (fun r => L (α r (.inl g)))
      (L 1 / Real.sqrt 2 *
         quadrature 1 (clockK (unitFrame β) ρ w t).toProbe (.inl g) Complex.I (α t) -
       L Complex.I / Real.sqrt 2 *
         quadrature 1 (clockK (unitFrame β) ρ w t).toProbe (.inl g) 1 (α t)) t := by
  let r := 2 * (|L (α t (.inl g))| + 1)
  have hr : 0 < r := by unfold r; positivity
  have h₀ : |L (α t (.inl g))| < r/2 := by unfold r; linarith
  have h := e.hamilton q hp (shearProbe_smooth hr g L) (shearDetector_lifts hr g L) ht
  rw [shearProbe_bracket β ρ w t hr g L h₀] at h
  have hc := q.continuous.continuousAt (Icc_mem_nhds (abs_lt.mp ht).1 (abs_lt.mp ht).2)
  have hd : ContinuousAt (fun r => L (α r (.inl g))) t :=
    (L.continuous.comp (show Continuous (fun z : Labels => z (.inl g)) from
      continuous_apply _)).continuousAt.comp hc
  refine h.congr_of_eventuallyEq ?_
  exact (hd.abs.eventually (gt_mem_nhds h₀)).mono fun _ h' => (shear_clip_eq hr h').symm

#print axioms Comparison.shear_rate
end ADM.Quantum.Osgood
