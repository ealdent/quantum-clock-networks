import TorusGravitonCost

/-! # The scaled commutator error vanishes on the whole physical clock path -/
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

open Noise (meter meter_value times times_mean)
open AntiWick.Infinite (vacuum_unit)
variable {C D : ℝ}

theorem normalized_le (i : Site) {x : Space} (hx : ‖x‖ ≤ 1)
    (he : expect (meter β ρ w t).op x ≤ D * β.hbar ^ ((9:ℝ)/10)) :
    |expect (normalized β ρ w i t).op x| ≤ D + 2 := by
  let d := β.unit ^ ((9:ℝ)/5)
  have hp : 0 < d := Real.rpow_pos_of_pos β.positive _
  have h : |expect (normalized β ρ w i t).op x| ≤
      d⁻¹ * expect (meter β ρ w t).op x + 2 := by
    let P := normalized β ρ w i t
    let M := meter β ρ w t
    have hb : ∀ z, |P.value z| ≤ d⁻¹ * M.value z + 2 := by
      intro z
      change |2 + spectator β ρ w i t z / d| ≤ d⁻¹ * (meter β ρ w t).value z + 2
      have h0 := spectator_nonnegative β ρ w i t z
      rw [abs_of_nonneg (by positivity),meter_value,add_comm,div_eq_inv_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (spectator_le _ _ _ _ _ _) (by positivity)) le_rfl
    have hm := (husimi x hx).affine (M.admissible hx) (P.admissible hx) (by norm_num) hb
    rw [M.mean hx,P.mean hx] at hm
    exact hm
  have hq : β.hbar ^ ((9:ℝ)/10) = d := by
    rw [ScaleTT.Frame.hbar,← Real.rpow_natCast_mul β.positive.le]
    norm_num [d]
  rw [hq,mul_comm D] at he
  exact h.trans (add_le_add ((inv_mul_le_iff₀ hp).mpr he) le_rfl)

theorem price_bound (i : Site) (hc : 0 ≤ C) {x : Space} (hx : ‖x‖ ≤ 1)
    (he : expect (meter β ρ w t).op x ≤ D * β.hbar ^ ((9:ℝ)/10)) :
    |expect (cost C β ρ w i t).op x / β.hbar| ≤ C * (D+2) * β.hbar ^ ((1:ℝ)/16) := by
  have hp := β.hbar_pos
  have hq : β.hbar ^ ((1:ℝ)/16) = β.unit ^ ((1:ℝ)/8) := by
    rw [ScaleTT.Frame.hbar,← Real.rpow_natCast_mul β.positive.le]
    norm_num
  have hu := β.positive
  rw [cost,times_mean,abs_div,abs_mul,abs_of_pos hp,abs_of_nonneg
    (by positivity : 0 ≤ C * (β.hbar * β.unit ^ ((1:ℝ)/8))),hq]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (normalized_le i hx he) (by positivity : 0 ≤ C * (β.hbar * β.unit ^ ((1:ℝ)/8)))) hp.le).trans_eq ?_
  field_simp

theorem small_cost (w : Window u a) (ρ : TorusQuantum.Width) (hm : Matched s β)
    (i : Site) (hc : 0 ≤ C) :
    UniformZero (𝓝[>] (0:ℝ)) a (fun h t =>
      expect (cost C (atPlanck β h) ρ w i t).op
        (fockPath (atPlanck β h) ρ w vacuum t) / (atPlanck β h).hbar) := by
  obtain ⟨D,_,hD⟩ := energy_limit w ρ hm
  have hl : Tendsto (fun h => C * (D+2) * (atPlanck β h).hbar ^ ((1:ℝ)/16))
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [Real.zero_rpow (by norm_num : (1:ℝ)/16 ≠ 0),mul_zero] using
      ((atPlanck_limit β).rpow_const (Or.inr (by norm_num : 0 ≤ (1:ℝ)/16))).const_mul (C * (D+2))
  intro ε hε
  filter_upwards [hD,hl.eventually (gt_mem_nhds hε)] with h he hq t ht
  have hx : ‖fockPath (atPlanck β h) ρ w vacuum t‖ ≤ 1 := by
    change ‖clockU (atPlanck β h) ρ w t vacuum‖ ≤ 1
    rw [LinearIsometryEquiv.norm_map,vacuum_unit]
  exact (price_bound i hc hx (he t ht)).trans_lt hq

#print axioms normalized_le
#print axioms price_bound
#print axioms small_cost

end ADM.Quantum.Osgood.Pair
