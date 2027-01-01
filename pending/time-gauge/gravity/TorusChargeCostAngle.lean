import TorusChargeCostPair

/-! # Nearly parallel pairs saturate the coefficient two -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Packet.Cost
open Filter MeasureTheory Set
open scoped Topology Real BigOperators ComplexConjugate InnerProductSpace ENNReal
open LatticeCharge (Site)
open TorusQuantum (Mode Occ)
open TorusSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1150000

open Charge
variable {α β : Labels} {ψ : ℝ → ↥neutral}


namespace Sharp

theorem angle {C τ : ℝ} (hC : C < 2) (hτ : 0 < τ) :
    ∃ n : ℕ, 0 < n ∧ 2 < actual n ∧ actual n < 2 + τ ∧
      C * (actual n - 2) < lateral n := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max (1/(2-C)) (1/τ))
  obtain ⟨hn₁,hn₂⟩ := max_lt_iff.mp hn
  have hn' : 0 < (n:ℝ) := (by positivity : (0:ℝ) < 1/τ).trans hn₂
  have hr := radius_pos n
  have he : radius n^2 = (n:ℝ)^2 + 1 := Real.sq_sqrt (by positivity)
  have hl : (n:ℝ) < radius n := by nlinarith
  have hu : radius n < (n:ℝ)+1 := by nlinarith
  have ht : 2 < actual n := by
    unfold actual
    linarith only [(one_lt_div hn').mpr hl]
  refine ⟨n,by exact_mod_cast hn',ht,?_,?_⟩
  · unfold actual
    have h : radius n / n < 1 + τ := by
      rw [div_lt_iff₀ hn']
      linarith [(div_lt_iff₀ hτ).mp hn₂]
    linarith
  have hq : C < 1 + (n:ℝ)/radius n := by
    have h : C - 1 < (n:ℝ) / ((n:ℝ)+1) := by
      rw [lt_div_iff₀ (by positivity)]
      linarith [(div_lt_iff₀ (sub_pos.mpr hC)).mp hn₁]
    linarith only [h,div_le_div_of_nonneg_left hn'.le hr hu.le]
  refine lt_of_lt_of_eq (mul_lt_mul_of_pos_right hq (sub_pos.mpr ht)) ?_
  unfold lateral actual
  field_simp
  nlinarith

theorem constants {C τ : ℝ} (hC : C < 2) (hτ : 0 < τ) :
    ∃ (n : ℕ) (B D : ℝ), 0 < n ∧ actual n < B ∧ B < 2 + τ ∧
      C * (B - 2) < D ∧ D < lateral n := by
  obtain ⟨n,hn,_,hu,hb⟩ := angle hC hτ
  have ht : Tendsto (fun z : ℝ => C * (z - 2)) (𝓝[>] (actual n))
      (𝓝 (C * (actual n - 2))) :=
    (tendsto_nhdsWithin_of_tendsto_nhds ((tendsto_id.sub_const _).const_mul _))
  obtain ⟨B,hB,ht',he⟩ := ((show ∀ᶠ z in 𝓝[>] (actual n), actual n < z from
      self_mem_nhdsWithin).and ((eventually_nhdsWithin_of_eventually_nhds
        (gt_mem_nhds hu)).and (ht.eventually (gt_mem_nhds hb)))).exists
  obtain ⟨D,hd,hD⟩ := exists_between (show C * (B - 2) < lateral n from he)
  exact ⟨n,B,D,hn,hB,ht',hd,hD⟩

#print axioms angle
#print axioms constants

end Sharp

end ADM.Quantum.AntiWick.Infinite.Packet.Cost
