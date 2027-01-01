import TorusOrbitBoundJacobian

/-! # Wave and shear perturbations at arbitrary unclipped labels -/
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

def rawState (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (t : ℝ) (z : Labels) : ChartState := data β ρ w.pos 1 (s+t) z

theorem raw_inside (w : Window u a) (ht : |t| ≤ a) (z : Labels) :
    rawState β ρ w t z ∈ domain s a :=
  data_mem _ _ _ (by simpa only [add_sub_cancel_left] using ht) _ _

theorem raw_add (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (z : Labels)
    (x p : Coord) (r : ℝ) :
    rawQ β ρ 1 (z + r • canonical β ρ x p) = rawQ β ρ 1 z + r • slots x ∧
    rawP β ρ 1 (z + r • canonical β ρ x p) = rawP β ρ 1 z + r • slots p := by
  rw [← rawQ_canonical β ρ x p,← rawP_canonical β ρ x p]
  constructor <;> refine Prod.ext (funext fun i => ?_)
    (funext fun i => funext fun j => ?_)
  all_goals
    simp [rawQ,rawP,sumLabel,diffLabel]
    try split
    all_goals ring

theorem canonical_shear (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (g : Fin 5) (v : ℂ) :
    canonical β ρ (shearX ρ v • shearUnit g) (shearP ρ v • shearUnit g) =
      axis (.inl g) v := by
  have h : canonical β ρ 0 0 = 0 := by
    funext i
    rcases i with j|⟨j,(_|_)⟩ <;> apply Complex.ext <;>
      simp [AntiWick.Infinite.Packet.Chart.canonical_eq,TorusAtlas.Clip.encode,
        TorusAtlas.Clip.qr,TorusAtlas.Clip.pi]
  simpa only [h,displace,zero_add,one_smul] using
    (displace_label β ρ 0 0 g v 1).symm

def qRay (β : ScaleTT.Frame) (i : Site) (b : Bool) (v : ℂ) : Plane :=
  ![v.re / β.width i, chirality b * v.im / β.width i]

def pRay (β : ScaleTT.Frame) (i : Site) (b : Bool) (v : ℂ) : Plane :=
  ![β.width i * v.im, -(chirality b) * β.width i * v.re]

def rawDirection (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (a : ℝ)
    (z : Labels) (j : AllMode) (v : ℂ) : ChartState :=
  let x := rawQ β ρ 1 z
  let p := rawP β ρ 1 z
  match j with
  | .inl g => (0,shearX ρ v • clipSingle a x g, shearP ρ v • clipSingle a p g)
  | .inr (i,b) => (0,clipLine a x i (qRay β i b v),clipLine a p i (pRay β i b v))

theorem raw_axis (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (t : ℝ) (z : Labels) (j : AllMode) (v : ℂ) :
    HasDerivAt (fun l : ℝ => rawState β ρ w t (z + l • axis j v))
      (rawDirection β ρ a z j v) 0 := by
  rcases j with g|⟨i,b⟩
  · rw [← canonical_shear β ρ]
    simp only [rawState,data,(raw_add β ρ z _ _ _).1,(raw_add β ρ z _ _ _).2]
    exact (hasDerivAt_const _ _).prodMk ((clipped_shear w.pos _ _ _).prodMk
      (clipped_shear w.pos _ _ _))
  rw [← canonical_wave β ρ]
  simp only [rawState,data,(raw_add β ρ z _ _ _).1,(raw_add β ρ z _ _ _).2]
  exact (hasDerivAt_const _ _).prodMk ((clipped_wave w.pos _ _ (qRay β i b v)).prodMk
    (clipped_wave w.pos _ _ (pRay β i b v)))

#print axioms raw_axis
end ADM.Quantum.Osgood
