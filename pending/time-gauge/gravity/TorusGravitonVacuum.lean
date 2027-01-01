import TorusGravitonInput
import TorusGravitonOp

/-! # Small energy at the matched de Sitter normalization -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair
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
variable {s c a r t J m : ℝ} {u : Atlas s c} {w : Window u a}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {S : Finset Site} {e : ChartState → ℝ}
open Fluct (Family)
open AntiWick.Infinite (Space)
variable {k T : ℝ} {i : Site} {R : Family}

open MeasureTheory
open Noise
open AntiWick.Infinite (vacuum_unit)

theorem initial (w : Window u a) (ρ : TorusQuantum.Width) (hm : Matched s β)
    (h : β.unit * allowance s ≤ 1) :
    loadEnergy β ρ w vacuum 0 ≤
      vacuumConstant s a ρ * (β.unit * allowance s) ^ ((9:ℝ)/5) := by
  rw [loadEnergy,fockPath,clockU,add_zero,TorusUnitary.Path.evolve_self]
  change expect (meter β ρ w 0).op vacuum.val ≤ _
  rw [vacuum_probe]
  simp only [meter_value,energy,phasePoint,add_zero]
  have hp := mul_pos β.positive (allowance_positive s)
  obtain ⟨hq,bq⟩ := (inputQ hm ρ β.unit).mass w.pos hp h
  obtain ⟨hk,bk⟩ := (inputQ hm ρ β.unit).stiff w.pos hp
  obtain ⟨hp',bp⟩ := (inputP hm ρ β.unit).mass w.pos hp h
  simp only [vacuumEnergy_eval,data]
  rw [integral_add (hq.add'' hk) (hp'.const_mul _),integral_add hq hk,integral_const_mul,
    vacuumConstant,add_mul,add_mul,mul_assoc (inertia s)]
  exact add_le_add (add_le_add bq bk) (mul_le_mul_of_nonneg_left bp (inertia_pos _).le)

theorem at_matched (hm : Matched s β) (h : ℝ) : Matched s (atPlanck β h) := by
  intro j
  rw [atPlanck_width]
  exact hm j

theorem energy_limit (w : Window u a) (ρ : TorusQuantum.Width) (hm : Matched s β) :
    ∃ C ≥ (0:ℝ), ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ t, |t| ≤ a →
      loadEnergy (atPlanck β h) ρ w vacuum t ≤ C * (atPlanck β h).hbar ^ ((9:ℝ)/10) := by
  obtain ⟨C,hC,h⟩ := energy_growth w ρ
  have hp := allowance_positive s
  have hq := vacuumConstant_nonneg s w.pos ρ
  refine ⟨C * vacuumConstant s a ρ * allowance s ^ ((9:ℝ)/5),by positivity,?_⟩
  have hl : Tendsto (fun h => (atPlanck β h).unit * allowance s) (𝓝[>] 0) (𝓝 0) := by
    have he : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have he' := he.sqrt.mul_const (allowance s)
    rw [Real.sqrt_zero,zero_mul] at he'
    refine he'.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    rw [atPlanck_pos β (show 0 < h from hh)]
    rfl
  filter_upwards [hl.eventually (ge_mem_nhds zero_lt_one)] with r hr t ht
  refine (h _ (at_matched hm r) _ vacuum_unit.le t ht).trans ?_
  refine (mul_le_mul_of_nonneg_left (initial w ρ (at_matched hm r) hr) hC.le).trans_eq ?_
  rw [Real.mul_rpow (atPlanck β r).positive.le hp.le,ScaleTT.Frame.hbar,
    ← Real.rpow_natCast_mul (atPlanck β r).positive.le]
  norm_num
  ring

#print axioms initial
#print axioms at_matched
#print axioms energy_limit

end ADM.Quantum.Osgood.Pair
