import TorusFluctGrowth
import TorusFluctVacOperator

/-! # A positive power of Planck's unit for the evolved vacuum, uniformly in time -/
noncomputable section
namespace ADM.Quantum.Osgood.Noise
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open AntiWick (Fock)
open AntiWick.Infinite (AllMode neutral embed law vacuum)
open AntiWick.Infinite.Packet (Labels)
open TorusAtlas (Atlas Coord cutoff weaken)
open TorusAtlas.Clip (Window data data_mem domain compactSet mem_compactSet cutoff_mem rawQ rawP)
open TorusQuantum (Mode)
open Real (exp)
variable {s c a r t J B m : ℝ} {u : Atlas s c} {w : Window u a}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {S : Finset Site} {e : ChartState → ℝ}

open MeasureTheory
open AntiWick.Infinite (matrix coeff factorials vacuum_unit)

theorem vacuum_probe (F : Probe AllMode) : expect F.op vacuum.val =
    ∫ z, F.value z ∂law AllMode := by
  change (⟪AntiWick.basis AllMode 0,F.op (AntiWick.basis AllMode 0)⟫_ℂ).re = _
  rw [Probe.op,AntiWick.Infinite.operator_matrix,AntiWick.Infinite.matrix]
  simp [coeff,factorials,Bargmann.mono_zero,integral_complex_ofReal]

theorem initial_load (w : Window u a) (ρ : TorusQuantum.Width)
    (hw : ∀ i, β.width i = 1) (hb : β.unit ≤ 1) :
    loadEnergy β ρ w vacuum 0 ≤ vacuumConstant s a ρ * β.unit ^ ((9:ℝ)/5) := by
  rw [loadEnergy,fockPath,clockU,add_zero,TorusUnitary.Path.evolve_self]
  change expect (meter β ρ w 0).op vacuum.val ≤ _
  rw [vacuum_probe]
  simp only [meter_value,energy,phasePoint,add_zero]
  exact (vacuum_rate s w.pos β hw ρ β.positive hb).2

/-- Unit widths on the nonzero wave modes. The five shear widths may have
any one common positive value. The multiplicative constant is independent
of the vacuum scale and the state. -/
theorem energy_growth (w : Window u a) (ρ : TorusQuantum.Width) :
    ∃ C > (0:ℝ), ∀ β : ScaleTT.Frame, (∀ i, β.width i = 1) →
      ∀ x : ↥neutral, ‖x‖ ≤ 1 → ∀ t, |t| ≤ a →
      loadEnergy β ρ w x t ≤ C * loadEnergy β ρ w x 0 := by
  obtain ⟨J,_,hj⟩ := clip_derivative_cap w.pos
  obtain ⟨B,_,hb⟩ := einstein_sum w
  exact ⟨exp ((4 + budget ρ J B) * a),Real.exp_pos _,fun β hw x hx _ ht =>
    gronwall (load_rate w ρ hw hj hb hx) ht⟩

theorem evolved_load (w : Window u a) (ρ : TorusQuantum.Width) :
    ∃ C ≥ (0:ℝ), ∀ β : ScaleTT.Frame, (∀ i, β.width i = 1) → β.unit ≤ 1 →
      ∀ t : ℝ, |t| ≤ a → loadEnergy β ρ w vacuum t ≤ C * β.unit ^ ((9:ℝ)/5) := by
  obtain ⟨C,hC,h⟩ := energy_growth w ρ
  refine ⟨C * vacuumConstant s a ρ,mul_nonneg hC.le (vacuumConstant_nonneg s w.pos ρ),?_⟩
  intro β hw hb t ht
  rw [mul_assoc]
  exact (h β hw vacuum vacuum_unit.le t ht).trans
    (mul_le_mul_of_nonneg_left (initial_load w ρ hw hb) hC.le)

#print axioms vacuum_probe
#print axioms initial_load
#print axioms energy_growth
#print axioms evolved_load

end ADM.Quantum.Osgood.Noise
