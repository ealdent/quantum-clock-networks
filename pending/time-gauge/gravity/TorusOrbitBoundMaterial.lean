import TorusOrbitBoundStrong

/-! # The moving-center term reduces to the derivative of a frozen quadratic form -/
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
variable {frame : ScaleTT.Frame} {H : Probe (Mode R)}

open Bargmann (phase phase_norm)
open AntiWick.Infinite.Packet (turn_continuous turn_compose turn_commute turn_period)


variable {E : ℝ → Labels → ℝ}
open scoped Real

open TorusSpace (Point axis)
open TorusAtlas (State project includeFinite)
open TorusAtlas.Clip (domain compact compactSet distance_zero turned data_mem mem_compactSet)
open TorusQuantum (action)
open TorusModuli (Input)

variable {e : ChartState → ℝ} {d : ChartState}
open TorusAtlas.Clip (time_eq cutoff_mem)

open TorusAtlas (wave shearUnit tone_apply keep keep_apply cutoff_apply)
open TorusAtlas.Clip (Slots slots slots_injective bound_hom bound_wave rawQ rawP single
  Plane sqLength ProfileReduction factor_smooth sumLabel diffLabel)
open LatticeAtlas (envelope envelope_pos site)
open LatticeCharge (idx)
open AntiWick.Infinite.Packet.Chart (canonical rawQ_canonical rawP_canonical)
open scoped ContDiff

variable {L N M A₀ L₀ : Differential} {i : Site} {x p : Slots} {J B : ℝ}


open TorusAtlas.Smooth (dominated sum_zero)
open TorusAtlas.Clip (uniform_sections)

open TorusAtlas.Clip (identity_on)
variable {x₀ p₀ : Coord}

open TorusAtlas.Clip (compact_subset domain_iff)
variable {r : ℝ} {z y : ChartState} {Z : ℝ → ChartState}


variable {U₀ : Coord → ℝ}

open TorusAtlas (Gauge gauge_exists read)
open TorusSpace (eval)
open TorusAtlas.Smooth (fold_cell fundamental readout_bound)
open TorusAtlas.Project (readout)
open LatticeAtlas (loss loss_pos)
open TensorForm (K_pos K_ge_one)

open LatticeAtlas (reserve budget coefficient)
open TensorForm (Index)
open TorusAtlas (weakCoord)

open TorusAtlas (modeUnit X P X_weak P_weak weak_pair)
open TorusAtlas.Project (Expanded means modes expanded_test)


structure Advected (u : Atlas s c) (a : ℝ) (Z : ℝ → ChartState) : Prop
    extends Center s a Z where
  scale : ∀ t, (Z t).1 = t
  step : ∀ t, |t-s| ≤ a → ∃ q p, TangentChart u (Z t) q p ∧
    HasDerivAt (weaken ∘ Z) (weaken (1,q,p)) t

/-- The displacement v stays fixed while the reference Hessian moves. -/
def frozenForm (u : Atlas s c) (r : ℝ) (Z : ℝ → ChartState)
    (v : ChartState) (t : ℝ) :=
  (r/2)*weakMatrix u (weaken (Z t)) (weaken v) (weaken v)

theorem Advected.follow (h : Advected u a Z) (w : Window u a) (r : ℝ)
    (hd : d ∈ domain s a) :
    HasDerivAt (fun t => referenceCost u r Z (weaken (Z t) + weaken (d-Z d.1)))
      (partialTime (referenceCost u r Z) (weaken d) +
        plainDar (energyJet (referenceCost u r Z) (weaken d)) (clockJet u (Z d.1))) d.1 := by
  obtain ⟨q,p,hq,hv⟩ := h.step _ (domain_iff.mp hd).1
  have hs := (h.toCenter.regular w r).smooth _ (mem_compactSet hd)
  have he := ((hs.differentiableAt (by norm_num)).hasFDerivAt).comp_hasDerivAt_of_eq d.1
    (hv.add_const (weaken (d - Z d.1))) (by simp)
  have ht : weaken (1,q,p) = unitTime + weaken (0,q,p) := by
    rw [show ((1,q,p) : ChartState) = (1,0,0)+(0,q,p) by simp,map_add]
    have hu : weaken (1,0,0) = unitTime := by
      change ((1:ℝ),weakCoord 0,weakCoord 0) = _
      rw [map_zero]
      rfl
    rw [hu]
  rw [ht,map_add] at he
  rw [energyJet,hq.action,partialTime]
  exact he

theorem Advected.frozen_deriv (h : Advected u a Z) (w : Window u a) (r : ℝ)
    (hd : d ∈ domain s a) :
    HasDerivAt (frozenForm u r Z (d-Z d.1))
      (partialTime (referenceCost u r Z) (weaken d) +
        plainDar (energyJet (referenceCost u r Z) (weaken d)) (clockJet u (Z d.1))) d.1 := by
  have hv : (weaken (d-Z d.1)).1 = 0 := by
    change d.1 - (Z d.1).1 = _
    rw [h.scale,sub_self]
  refine ((h.follow w r hd).sub_const (physicalMass (weaken (d-Z d.1)).2.1)).congr_of_eventuallyEq
    (Eventually.of_forall fun t => ?_)
  have hb : basePoint Z (weaken (Z t) + weaken (d-Z d.1)) = weaken (Z t) := by
    rw [basePoint,Prod.fst_add,hv,add_zero]
    change weaken (Z (Z t).1) = _
    rw [h.scale]
  have hh : displacement Z (weaken (Z t) + weaken (d-Z d.1)) = weaken (d-Z d.1) := by
    rw [displacement,hb,add_sub_cancel_left]
  change frozenForm u r Z (d-Z d.1) t = referenceCost u r Z
    (weaken (Z t) + weaken (d-Z d.1)) - physicalMass (weaken (d-Z d.1)).2.1
  rw [referenceCost,quadratic,hh,hb,add_sub_cancel_right]
  rfl

#print axioms Advected.frozen_deriv
end ADM.Quantum.Osgood
