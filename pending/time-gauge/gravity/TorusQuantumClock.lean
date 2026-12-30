import TorusQuantumModel
import ScaleTTUV

/-! # An intrinsic scale detector on every sufficiently large neutral block -/
noncomputable section
namespace ADM.Quantum.TorusQuantum
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site)
open ScaleQuantum Bargmann
open scoped Topology ContDiff ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 970000

variable {S T : Finset Site} {s c r : ℝ}
variable (b : ScaleTT.Frame) (ρ : Width) (hc : c ≠ 0)

open ScaleTT (waveSites widthConstant widthConstant_pos uvRate)
open LatticeTT (freq)

variable {n N : ℕ} (hn : 0 < n) (hS : waveSites n hn ⊆ S) (hN : 3 ≤ N)

/-- The slope is tested in a prepared superposition. The response is
measured on the vacuum launch. The model retains all shear channels. -/
def Sees (S : Finset Site) (N : ℕ) (r : ℝ) (μ : ScaleTT.Occ S) (C : ℝ) : Prop :=
  ∃ p : (model b ρ hc S).Basis N, p.val = wave μ ∧ p ≠ (model b ρ hc S).vacuum N ∧
    (model b ρ hc S).Reads r p ∧
    C ≤ (model b ρ hc S).response r p ∧
    Tendsto (fun t => probability p ((model b ρ hc S).launch N r t) / (t-r)^2)
      (𝓝[≠] r) (𝓝 ((model b ρ hc S).response r p))

def speedRate (c r d : ℝ) := ((-4 / c) / d^2)^2 * widthConstant r d

include hc in
theorem speedRate_pos (r : ℝ) {d : ℝ} (hd : 0 < d) : 0 < speedRate c r d := by
  exact mul_pos (sq_pos_of_ne_zero (div_ne_zero (div_ne_zero (by norm_num) hc)
    (pow_ne_zero _ hd.ne'))) (widthConstant_pos r hd)

include hS hN in
theorem clock (r : ℝ) :
    ∃ μ : ScaleTT.Occ S, (μ.card = 2 ∨ μ.card = 3) ∧ (∀ i ∈ μ, i.1.val ∈ waveSites n hn) ∧
      Sees b ρ hc S N r μ (speedRate c r b.unit * (n:ℝ)) := by
  obtain ⟨v⟩ := LatticeChart.chart_exists S r hc
  obtain ⟨μ,hm,hs,hl⟩ := ScaleTT.width_obstruction hn hS b v v.near.self_of_nhds
  obtain ⟨p,hp,hpv,hd,he⟩ := wave_detects b ρ hc v μ (by omega) (by omega : μ.card ≤ N)
    (mul_pos (widthConstant_pos r b.positive) (by exact_mod_cast hn : 0 < (n:ℝ))) hl
  exact ⟨μ,hm,hs,p,hp,hpv,hd,by rw [speedRate,mul_assoc]; exact he,
    (model b ρ hc S).probability_limit r p hpv⟩

include hS hN in
/-- At instantaneous widths this readout survives the complete absence
of lower vacuum transitions to pure wave states. -/
theorem cubic_clock
    (hw : ∀ i : ↥S, b.width i.val ^ 2 = Real.exp r ^ 2 * freq i.val.1.val / 2) :
    (∀ μ : ScaleTT.Occ S, μ.card ≤ 2 → (model b ρ hc S).H r (wave μ) 0 = 0) ∧
    ∃ μ : ScaleTT.Occ S, μ.card = 3 ∧ (∀ i ∈ μ, i.1.val ∈ waveSites n hn) ∧
      Sees b ρ hc S N r μ ((model b ρ hc S).rate^2 * (uvRate r b.unit * (n:ℝ))) := by
  obtain ⟨v⟩ := LatticeChart.chart_exists S r hc
  have h := v.near.self_of_nhds
  refine ⟨fun μ hμ => (pure_wave b ρ hc v μ).trans (ScaleTT.matrix_low_zero b v h hw μ hμ),?_⟩
  obtain ⟨μ,hm,hs,hl⟩ := ScaleTT.matrix_uv_supported hn hS b v h (by
    intro i hi
    rw [two_mul,Real.exp_add,← sq]
    exact hw ⟨i,hS hi⟩)
  obtain ⟨p,hp,hpv,hd,he⟩ := wave_detects b ρ hc v μ (by omega) (by omega : μ.card ≤ N)
    (mul_pos (ScaleTT.uvRate_pos r b.unit b.positive) (by exact_mod_cast hn : 0 < (n:ℝ))) hl
  exact ⟨μ,hm,hs,p,hp,hpv,hd,he,(model b ρ hc S).probability_limit r p hpv⟩

#print axioms speedRate_pos
#print axioms clock
#print axioms cubic_clock

end ADM.Quantum.TorusQuantum
