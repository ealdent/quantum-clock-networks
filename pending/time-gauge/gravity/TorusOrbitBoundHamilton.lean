import TorusOrbitBoundRates2

/-! # Canonical equations for the unshifted comparison criterion -/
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

open Bargmann (phase phase_norm)
open AntiWick.Infinite.Packet (turn_continuous turn_compose turn_commute turn_period)


variable {E : ℝ → Labels → ℝ}
open scoped Real

open TorusSpace (Point axis)
open TorusAtlas (State project includeFinite)
open TorusAtlas.Clip (domain compact compactSet distance_zero turned data_mem mem_compactSet)
open TorusQuantum (action)
open TorusModuli (Input)

variable {e : ChartState → ℝ} {K : Set ChartState} {d : ChartState}
open TorusAtlas.Clip (time_eq cutoff_mem)

open TorusAtlas (wave shearUnit tone_apply keep keep_apply cutoff_apply)
open TorusAtlas.Clip (Slots slots slots_injective bound_hom bound_wave rawQ rawP single
  Plane sqLength ProfileReduction factor_smooth sumLabel diffLabel)
open LatticeAtlas (envelope envelope_pos site)
open LatticeCharge (idx)
open AntiWick.Infinite.Packet.Chart (canonical rawQ_canonical rawP_canonical)
open scoped ContDiff

variable {L N : Differential} {i : Site} {J : ℝ}


open TorusAtlas.Smooth (dominated sum_zero)
open TorusAtlas.Clip (uniform_sections)

open TorusAtlas.Clip (small_identity)
open AntiWick.Infinite
variable {x p : ℝ → Coord} {B : Detector}


theorem Barrier.cylinder (e : Barrier T D C β ρ w F)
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

theorem StrongPath.canonical_equation (q : StrongPath T w e x p) (h : RegularError s a e)
    (hd : 0 < D) (hc : 0 ≤ C) (h9 : BoundNine T D C w e)
    (hv : LatticeExact.Vacuum c (u.z (s,x 0,p 0)) (u.W (s,x 0,p 0)))
    (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    {f : (Mode R → ℂ) → ℝ} (hf : ContDiff ℝ 2 f)
    (hi : ∀ i, Invariant (AntiWick.Infinite.component i ∘ embed R) f)
    (ht : |t| < T) :
    HasDerivAt (fun r => f (labels β ρ x p r ∘ embed R))
      (fderiv ℝ f (labels β ρ x p t ∘ embed R)
        (motion β ρ u (s+t,x t,p t) ∘ embed R)) t := by
  obtain ⟨F,_,hB,v,ψ,hψ,_⟩ := q.prepare h hd hc h9 hv β ρ
  rw [← v.canonical_rate ht.le]
  exact hB.cylinder (v.barrier_track hB) hψ.localized hf hi ht

#print axioms Barrier.cylinder
#print axioms StrongPath.canonical_equation
end ADM.Quantum.Osgood
