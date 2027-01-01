import TorusOrbitBoundDirection

/-! # The full Einstein derivative and the finite test derivative -/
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

theorem keep_clipLine {i : Site} (hi : i ∈ R) (x : Slots) (v : Plane) (a : ℝ) :
    keep R (clipLine a x i v).2 = (clipLine a x i v).2 := by
  have hw (k : Fin 2) : keep R (wave i k).2 = (wave i k).2 := by
    ext j
    rw [keep_apply]
    change (if site j ∈ R then TorusAtlas.tone i k j else 0) = _
    by_cases he : j = idx i k
    · rw [if_pos (he.symm ▸ (show site (idx i k) ∈ R from hi))]
      rfl
    · change _ = TorusAtlas.tone i k j
      simp [tone_apply,he]
  let q := fderiv ℝ (circularClip a) (x.2 i) v
  change keep R (q 0 • (wave i 0).2 + q 1 • (wave i 1).2) = _
  rw [map_add,map_smul,map_smul,hw,hw]
  rfl

theorem raw_retained (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (a : ℝ) (z : Labels)
    (i : Mode R) (v : ℂ) :
    cutoff R (rawDirection β ρ a z (embed R i) v) =
      rawDirection β ρ a z (embed R i) v := by
  rcases i with g|⟨i,b⟩
  · simp [rawDirection,embed,cutoff_apply,clipSingle,shearUnit]
  rw [cutoff_apply]
  change (0,((clipLine _ _ _ _).1,keep R (clipLine _ _ i.val _).2),
    ((clipLine _ _ _ _).1,keep R (clipLine _ _ i.val _).2)) = _
  rw [keep_clipLine i.property,keep_clipLine i.property]
  rfl

abbrev Differential := ChartState →L[ℝ] ℝ

def energyJet (e : ChartState → ℝ) (y : ChartState) : Differential :=
  (fderiv ℝ e y).comp weaken

def clockJet (u : Atlas s c) (d : ChartState) : Differential :=
  (-4/c) • fderiv ℝ u.H d

theorem clock_quadrature (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (ht : |t| ≤ a) (z : Labels) (i : AllMode) (v : ℂ) :
    quadrature 1 (clockK (unitFrame β) ρ w t).toProbe i v z =
      clockJet u (rawState β ρ w t z) (rawDirection β ρ a z i v) / Real.sqrt 2 := by
  have h := raw_axis β ρ w t z i v
  have hh := (u.analytic_H (w.inside _ (raw_inside (β:=β) (ρ:=ρ) w ht z))).differentiableAt
  have h₀ : HasFDerivAt u.H (fderiv ℝ u.H (rawState β ρ w t z))
      (rawState β ρ w t (z + (0:ℝ) • axis i v)) := by
    rw [zero_smul,add_zero]
    exact hh.hasFDerivAt
  apply real_quadrature
  have e' := time_eq (show |s+t-s| ≤ a from by simpa only [add_sub_cancel_left] using ht)
  refine ((h₀.comp_hasDerivAt (0:ℝ) h).const_mul (-4/c)).congr_of_eventuallyEq ?_
  refine Eventually.of_forall fun r => ?_
  change (-4/c)*u.H (data β ρ w.pos 1 (time s a (s+t)) _) = _
  rw [e']
  rfl

#print axioms raw_retained
#print axioms clock_quadrature
end ADM.Quantum.Osgood
