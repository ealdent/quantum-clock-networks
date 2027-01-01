import TorusOrbitFlowReplace

/-! # Local Hamilton equations on all smooth translation-invariant cylinders -/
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

open TorusAtlas.Clip (factor factor_pos factor_smooth radial_le)
variable {κ : Type} [Fintype κ] {f : (κ → ℂ) → ℝ}

theorem germ_quadrature [DecidableEq κ] (hf : ContDiff ℝ 2 f)
    {A : Probe κ} {z : κ → ℂ} (he : A.value =ᶠ[𝓝 z] f) (i : κ) (v : ℂ) :
    quadrature 1 A i v z = fderiv ℝ f z (axis i v) / Real.sqrt 2 := by
  have h : HasDerivAt (fun l : ℝ => z + l • axis i v) (axis i v) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const (axis i v)).const_add z
  have hh : HasFDerivAt f (fderiv ℝ f z) (z + (0:ℝ) • axis i v) := by
    rw [zero_smul,add_zero]
    exact (hf.differentiable (by norm_num) z).hasFDerivAt
  apply real_quadrature
  refine (hh.comp_hasDerivAt (0:ℝ) h).congr_of_eventuallyEq ?_
  have ht : Tendsto (fun l : ℝ => z + l • axis i v) (𝓝 0) (𝓝 z) := by
    simpa only [zero_smul,add_zero] using h.continuousAt.tendsto
  exact he.comp_tendsto ht

/-- On a physical chart this is the finite sum of the measured derivatives
against the actual continuum Hamiltonian gradients. No high-mode cutoff is
applied to the Hamiltonian. -/
def cylinderRate (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (t : ℝ) (z : Labels) (f : (Mode R → ℂ) → ℝ) : ℝ :=
    ∑ i : Mode R,
      (fderiv ℝ f (z ∘ embed R) (axis i 1) / Real.sqrt 2 *
        quadrature 1 (clockK (unitFrame β) ρ w t).toProbe (embed R i) Complex.I z -
       fderiv ℝ f (z ∘ embed R) (axis i Complex.I) / Real.sqrt 2 *
        quadrature 1 (clockK (unitFrame β) ρ w t).toProbe (embed R i) 1 z)

theorem Comparison.cylinder (e : Comparison T D C β ρ w F G)
    (q : Track T F α) (hp : Localized (α 0) ψ)
    {f : (Mode R → ℂ) → ℝ} (hf : ContDiff ℝ 2 f)
    (hi : ∀ i, Invariant (AntiWick.Infinite.component i ∘ embed R) f)
    (ht : |t| < T) :
    HasDerivAt (fun r => f (α r ∘ embed R)) (cylinderRate β ρ w t (α t) f) t := by
  let r := 2 * (‖α t ∘ embed R‖ + 1)
  have hr : 0 < r := by unfold r; positivity
  have h₀ : ‖α t ∘ embed R‖ < r/2 := by unfold r; linarith
  obtain ⟨A,B,hA,hl,hf'⟩ := local_cylinder hf hi hr
  have he : A.value =ᶠ[𝓝 (α t ∘ embed R)] f := by
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds h₀)] with z hz
    exact hf' z hz
  have hd := e.hamilton q hp hA hl ht
  have hbr : fullBracket (unitFrame β) ρ w t hA (α t) = cylinderRate β ρ w t (α t) f := by
    rw [fullBracket_formula]
    apply Finset.sum_congr rfl
    intro i _
    have hu : (unitFrame β).hbar = 1 := by simp [ScaleTT.Frame.hbar,unitFrame]
    rw [hu,germ_quadrature hf he,germ_quadrature hf he]
  rw [hbr] at hd
  apply hd.congr_of_eventuallyEq
  have hc := q.continuous.continuousAt (Icc_mem_nhds (abs_lt.mp ht).1 (abs_lt.mp ht).2)
  have hc' : ContinuousAt (fun r => α r ∘ embed R) t :=
    (show Continuous (fun z : Labels => z ∘ embed R) from
      continuous_pi fun i => continuous_apply _).continuousAt.comp hc
  filter_upwards [he.comp_tendsto hc'.tendsto] with l h
  exact h.symm.trans (hl _).symm

theorem ChartTrack.cylinder (q : ChartTrack T β ρ w F x p)
    (e : Comparison T D C β ρ w F G)
    (hv : LatticeExact.Vacuum c (u.z (s,x 0,p 0)) (u.W (s,x 0,p 0)))
    {f : (Mode R → ℂ) → ℝ} (hf : ContDiff ℝ 2 f)
    (hi : ∀ i, Invariant (AntiWick.Infinite.component i ∘ embed R) f)
    (ht : |t| < T) :
    HasDerivAt (fun r => f (labels β ρ x p r ∘ embed R))
      (cylinderRate β ρ w t (labels β ρ x p t) f) t := by
  obtain ⟨_,hψ⟩ := Packet.Chart.prepare β ρ u q.center hv
  exact e.cylinder (q.track e) hψ.localized hf hi ht

#print axioms Comparison.cylinder
#print axioms ChartTrack.cylinder
end ADM.Quantum.Osgood
