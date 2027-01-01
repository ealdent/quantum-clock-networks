import TorusOrbitBoundCenter

/-! # The canonical bracket as the derivative along a physical chart tangent -/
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


/-- Coordinate velocities of a strong curve. Both its canonical sides
are specified by the actual gradient of the Hamiltonian. -/
structure TangentChart (u : Atlas s c) (z : ChartState) (q p : Coord) : Prop where
  hx : ∀ g, q.1 g = u.velocity z (shearUnit g)
  hp : ∀ g, p.1 g = u.force z (shearUnit g)
  x : ∀ i, coefficient q.2 i = u.velocity z (modeUnit i)
  p : ∀ i, coefficient p.2 i = u.force z (modeUnit i)

theorem weak_derivative_expanded (D : Differential) (l : Coord →L[ℝ] ChartState)
    (hl : ∀ q, weaken (l q) = l (weakCoord q)) :
    Expanded ((D.comp weaken).comp l) := by
  intro q
  simp only [modes,ContinuousLinearMap.comp_apply,hl]
  exact weak_pair (D.comp l) q

theorem TangentChart.action {q p : Coord} (h : TangentChart u z q p) (D : Differential) :
    plainDar (D.comp weaken) (clockJet u z) = (D.comp weaken) (0,q,p) := by
  let L := D.comp weaken
  let Q := L.comp X
  let M := L.comp P
  have he (w' : Coord) : L (0,w',0) = Q w' := rfl
  have hf (w' : Coord) : L (0,0,w') = M w' := rfl
  have ht (v : Coord) :
      dar L (clockJet u z) v v = u.velocity z v * Q v + u.force z v * M v := by
    rw [dar,he,hf,clockJet,TorusAtlas.Atlas.velocity,TorusAtlas.Atlas.force]
    simp only [ContinuousLinearMap.smul_apply,smul_eq_mul]
    ring
  have hq : Expanded Q := weak_derivative_expanded D X X_weak
  have hp : Expanded M := weak_derivative_expanded D P P_weak
  have hh := LatticeAtlas.group_sites ((expanded_test hq q).add (expanded_test hp p))
  have hv : (∑' i, ∑ k : Fin 2, dar L (clockJet u z) (wave i k) (wave i k)) =
      (Q q - ∑ g, q.1 g * Q (shearUnit g)) + (M p - ∑ g, p.1 g * M (shearUnit g)) := by
    refine HasSum.tsum_eq (hh.congr_fun ?_)
    intro i
    rw [Fin.sum_univ_two]
    simp only [h.x,h.p,modes,ht]
    rfl
  have hu : (∑ g, dar L (clockJet u z) (shearUnit g) (shearUnit g)) =
      (∑ g, q.1 g * Q (shearUnit g)) + (∑ g, p.1 g * M (shearUnit g)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun g _ => by rw [ht,h.hx,h.hp]
  change plainDar L _ = L (0,q,p)
  rw [plainDar,hv,hu,show ((0,q,p) : ChartState) = (0,q,0) + (0,0,p) by simp,
    map_add,he,hf]
  ring

#print axioms TangentChart.action
end ADM.Quantum.Osgood
