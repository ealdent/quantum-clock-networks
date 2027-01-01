import TorusOrbitBoundDarboux

/-! # Frame-independent real Poisson formula for finite point tests -/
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

theorem raw_wave_dar (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (a : ℝ) (z : Labels)
    (L M : Differential) (i : Site) :
    ∑ b : Bool, rawDar β ρ a z L M (.inr (i,b)) =
      waveDar a (rawQ β ρ 1 z) (rawP β ρ 1 z) L M i := by
  conv_rhs =>
    rw [← one_mul (waveDar _ _ _ _ _ _)]
    lhs
    rw [← mul_inv_cancel₀ (β.pos i).ne']
  simp only [Fintype.sum_bool,rawDar,real_wave_axis,imag_wave_axis,map_smul,map_add,
    smul_eq_mul,chirality,if_true,Bool.false_eq_true,if_false,half_scale,waveDar,
    Fin.sum_univ_two,dar]
  ring

def finiteDar (a : ℝ) (x p : Slots) (L M : Differential) (R : Finset Site) :=
  (∑ g, shearDar a x p L M g) + ∑ i ∈ R, waveDar a x p L M i

theorem dar_formula (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (a : ℝ) (z : Labels)
    (L M : Differential) (R : Finset Site) :
    ∑ j : Mode R, rawDar β ρ a z L M (embed R j) =
      finiteDar a (rawQ β ρ 1 z) (rawP β ρ 1 z) L M R := by
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type,finiteDar]
  conv_rhs => rhs; rw [← Finset.sum_attach]
  congr 1
  · exact Finset.sum_congr rfl fun g _ => raw_shear_dar _ _ _ _ _ _ g
  · exact Finset.sum_congr rfl fun i _ => raw_wave_dar _ _ _ _ _ _ i.val

theorem physical_cylinder (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (w : Window u a) (ht : |t| ≤ a) (he : ∀ y ∈ compactSet s a, ContDiffAt ℝ 2 e y)
    (z : Labels) (R : Finset Site) :
    cylinderRate β ρ w t z (e ∘ stage β ρ w R t) =
      finiteDar a (rawQ β ρ 1 z) (rawP β ρ 1 z)
        (energyJet e (weaken (cutoff R (rawState β ρ w t z))))
        (clockJet u (rawState β ρ w t z)) R := by
  rw [← dar_formula,cylinderRate]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [test_axis β ρ w ht he,test_axis β ρ w ht he,
    clock_quadrature β ρ w ht,clock_quadrature β ρ w ht]
  rfl

#print axioms physical_cylinder
end ADM.Quantum.Osgood
