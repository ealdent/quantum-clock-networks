import TorusOrbitBoundMaterial

/-! # Classical estimates sufficient for the physical quantum orbit law -/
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


def referenceEnergy (u : Atlas s c) (r : ℝ) (Z : ℝ → ChartState) (d : ChartState) :=
  referenceCost u r Z (weaken d)

def referenceJet (u : Atlas s c) (r : ℝ) (Z : ℝ → ChartState) (d : ChartState) :=
  energyJet (referenceCost u r Z) (weaken d)

/-- Ordinary energy estimates on an unclipped physical box. The first
mode weight is the Sobolev weight for the bulk. The other two express
individual coefficient control in the normalized input coordinates.
Only the center needs the last weighted bound. -/
structure PhysicalEstimates (T D C r : ℝ) (_w : Window u a) (Z : ℝ → ChartState)
    (W : Band → ℝ) (v n : Slots) : Prop where
  time : 0 ≤ T
  interval : T ≤ a
  smallQ : ∀ t, |t| ≤ T → ‖chartQ s Z t‖ ≤ a/4
  smallP : ∀ t, |t| ≤ T → ‖chartP s Z t‖ ≤ a/4
  positive : ∀ b, 0 < W b
  range : ∀ d ∈ domain s a, |d.1-s| ≤ T →
    referenceEnergy u r Z d ∈ Icc 0 (D / exp 1)
  coercive : ∀ d ∈ domain s a, |d.1-s| ≤ T →
    SlotError v (slots d.2.1 - slots (Z d.1).2.1) (referenceEnergy u r Z d) ∧
    SlotError n (slots d.2.2 - slots (Z d.1).2.2) (referenceEnergy u r Z d)
  form : ∀ d ∈ domain s a, |d.1-s| ≤ T →
    |deriv (frozenForm u r Z (d-Z d.1)) d.1| ≤ C * phi D (referenceEnergy u r Z d)
  remainder : ∀ d ∈ domain s a, |d.1-s| ≤ T → ∀ R,
    bandTotal R (bulk W r (referenceJet u r Z d) (clockJet u d)
      (clockJet u (Z d.1)) (linearTerm u (Z d.1) d)) ≤ C * referenceEnergy u r Z d
  surplus : ∀ t, |t-s| ≤ T → ∀ R, bandTotal R
    (surplus W v n (clockJet u (Z t))) ≤ C

variable {W : Band → ℝ} {v n : Slots}

theorem PhysicalEstimates.path (h : PhysicalEstimates T D C r w Z W v n)
    (hz : Advected u a Z) :
    WeightedPath T D C r w (referenceCost u r Z) (chartQ s Z) (chartP s Z) := by
  obtain ⟨hx,hp⟩ := hz.toCenter.slices h.interval
  refine ⟨h.time,h.interval,h.smallQ,h.smallP,hx,hp,hz.toCenter.initial w r,W,v,n,h.positive,?_⟩
  intro t ht q m hd
  let d := ((s+t,q,m) : ChartState)
  have hu : |d.1-s| ≤ T := by simpa only [d,add_sub_cancel_left] using ht
  have he : (s+t,chartQ s Z t,chartP s Z t) = Z d.1 := Prod.ext (hz.scale _).symm rfl
  rw [he]
  have hf := h.form _ hd hu
  rw [(hz.frozen_deriv w r hd).deriv] at hf
  have hc := h.coercive _ hd hu
  have hb := h.range _ hd hu
  exact ⟨hb.1,hb.2,hc.1,hc.2,hf,hz.toCenter.test_position w physicalMass_smooth r hd,
    h.remainder d hd hu,h.surplus _ hu⟩

theorem PhysicalEstimates.nine (h : PhysicalEstimates T D C r w Z W v n)
    (hz : Advected u a Z) (hc : 0 ≤ C) :
    ∃ B ≥ 0, BoundNine T D B w (referenceCost u r Z) :=
  (h.path hz).nine hc (hz.toCenter.regular w r)

theorem PhysicalEstimates.prepare (h : PhysicalEstimates T D C r w Z W v n)
    (hz : Advected u a Z) (hd : 0 < D) (hc : 0 ≤ C)
    (hv : LatticeExact.Vacuum c (u.z (Z s)) (u.W (Z s)))
    (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) :
    ∃ F, OrbitMinimum T (costAt β ρ w (referenceCost u r Z)) F ∧
      ChartTrack T β ρ w F (chartQ s Z) (chartP s Z) ∧ ∃ ψ : ℝ → ↥neutral,
      Initialized (labels β ρ (chartQ s Z) (chartP s Z) 0) ψ ∧
      Propagates T β ρ w F (labels β ρ (chartQ s Z) (chartP s Z)) ψ := by
  refine (h.path hz).prepare hd hc (hz.toCenter.regular w r) ?_ β ρ
  rwa [hz.toCenter.base w.pos]

#print axioms PhysicalEstimates.nine
#print axioms PhysicalEstimates.prepare
end ADM.Quantum.Osgood
