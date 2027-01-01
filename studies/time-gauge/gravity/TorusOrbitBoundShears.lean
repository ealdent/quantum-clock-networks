import TorusOrbitBoundHamilton

/-! # All ten homogeneous canonical rates -/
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


theorem StrongPath.shear_linear (q : StrongPath T w e x p) (h : RegularError s a e)
    (hd : 0 < D) (hc : 0 ≤ C) (h9 : BoundNine T D C w e)
    (hv : LatticeExact.Vacuum c (u.z (s,x 0,p 0)) (u.W (s,x 0,p 0)))
    (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (ht : |t| < T) (g : Fin 5) (L : ℂ →L[ℝ] ℝ) :
    HasDerivAt (fun r => L (labels β ρ x p r (.inl g)))
      (L (motion β ρ u (s+t,x t,p t) (.inl g))) t := by
  let f : (Mode ∅ → ℂ) →L[ℝ] ℝ := L.comp (ContinuousLinearMap.proj (.inl g))
  have hi (i : I) : Invariant (AntiWick.Infinite.component i ∘ embed ∅) f := by
    intro t z
    change L (phase (AntiWick.Infinite.component i ∘ embed ∅) t (.inl g) * z (.inl g)) = L (z (.inl g))
    simp [phase,AntiWick.Infinite.component,embed]
  have hh := q.canonical_equation h hd hc h9 hv β ρ f.contDiff hi ht
  rw [f.fderiv] at hh
  exact hh

theorem StrongPath.shears (q : StrongPath T w e x p) (h : RegularError s a e)
    (hd : 0 < D) (hc : 0 ≤ C) (h9 : BoundNine T D C w e)
    (hv : LatticeExact.Vacuum c (u.z (s,x 0,p 0)) (u.W (s,x 0,p 0)))
    (ht : |t| < T) (g : Fin 5) :
    HasDerivAt (fun r => (x r).1 g) (u.velocity (s+t,x t,p t) (shearUnit g)) t ∧
    HasDerivAt (fun r => (p r).1 g) (u.force (s+t,x t,p t) (shearUnit g)) t := by
  let β : ScaleTT.Frame := ⟨fun _ => 1,fun _ => one_pos,1,one_pos⟩
  let ρ : TorusQuantum.Width := ⟨1,one_pos⟩
  have hq := q.shear_linear h hd hc h9 hv β ρ ht g (shearX ρ)
  have hp := q.shear_linear h hd hc h9 hv β ρ ht g (shearP ρ)
  simp only [labels,shearX_canonical,shearP_canonical] at hq hp
  have h₂ : 0 < Real.sqrt 2 := by positivity
  have hρ := ρ.property
  constructor
  · convert hq using 1
    simp [shearX,motion]
    field_simp
  · convert hp using 1
    simp [shearP,motion]
    field_simp

#print axioms StrongPath.shears
end ADM.Quantum.Osgood
