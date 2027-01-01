import TorusOrbitBoundMass

/-! # Physical position-square derivative on the standing harmonics -/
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


theorem form_wave (x : Coord) (i : Site) (k : Fin 2) :
    massForm massMode (weakCoord x) (weakCoord (wave i k)) = coefficient x.2 (idx i k) := by
  rw [mass_apply,tsum_eq_single (idx i k)]
  · simp [coefficient,wave,tone_apply,(envelope_pos _).ne']
  intro j hj
  simp [coefficient,wave,tone_apply,hj]

theorem mass_wave (x : Coord) (i : Site) (k : Fin 2) :
    fderiv ℝ physicalMass (weakCoord x) (weakCoord (wave i k)) =
      2 * coefficient x.2 (idx i k) := by
  let v := weakCoord (wave i k)
  let y := weakCoord x
  have hs (q m : Coord) : massForm massMode q m = massForm massMode m q := by
    rw [massForm_apply massMode_norm,massForm_apply massMode_norm]
    exact tsum_congr fun j => mul_comm _ _
  have h := diagonal_deriv (massForm massMode) hs 2 y v
  have hp : HasDerivAt (fun t : ℝ => y+t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add y
  have hm := ((physicalMass_smooth.contDiffAt (x:=y)).differentiableAt
    (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hp (by simp)
  rw [← form_wave x i k]
  refine hm.unique ((h.const_add (∑ g, y.1 g ^ 2)).congr_of_eventuallyEq ?_)
  refine Eventually.of_forall fun t => ?_
  have he : (y+t • v).1 = y.1 := by
    change y.1 + t • (0 : Fin 5 → ℝ) = _
    simp
  rw [Function.comp_apply,physicalMass,he]
  simp

theorem physical_zero_component (x : Coord) (i : Site) (k : Fin 2) :
    fderiv ℝ physicalMass (weakCoord x) (weaken (0,0,wave i k)).2.1 = 0 := by
  rw [show (weaken (0,0,wave i k)).2.1 = 0 from weakCoord.map_zero,map_zero]

#print axioms mass_wave
end ADM.Quantum.Osgood
