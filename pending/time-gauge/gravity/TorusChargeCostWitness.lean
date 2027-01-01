import TorusChargeCostThreshold

/-! # One unbalanced quantum has threshold two, with finite support at every h -/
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


open Escape (oneWave)

theorem oneWave_data (j : I) :
    HasFirst (oneWave j) ∧ first (oneWave j) = 1 ∧ flow (oneWave j) = Pi.single j 1 ∧
      minimum (oneWave j) = 2 := by
  let i : AllMode := .inr (axis j,true)
  have hs (k : AllMode) (hk : k ∉ ({i} : Finset AllMode)) : oneWave j k = 0 :=
    Pi.single_eq_of_ne (show k ≠ i from fun h => hk (Finset.mem_singleton.mpr h)) _
  have hi : oneWave j i = 1 := Pi.single_eq_same _ _
  have hf : first (oneWave j) = 1 := by
    unfold first
    rw [(finite_sum hs freq).tsum_eq, Finset.sum_singleton,hi]
    simp [i,wave,axis,LatticeTT.freq,LatticeTT.freqSq]
  have hq : flow (oneWave j) = Pi.single j 1 := by
    funext k
    unfold flow
    rw [(finite_sum hs (component k)).tsum_eq, Finset.sum_singleton,hi]
    simp [i,component,axis,Pi.single_apply]
  refine ⟨(finite_sum hs freq).summable,hf,hq,?_⟩
  rw [minimum,hf,hq]
  norm_num [size,Pi.single_apply]

theorem oneWave_threshold (j : I) (B : ℝ) :
    Hard (oneWave j) B ↔ 2 ≤ B := by
  rw [hard_iff, (oneWave_data j).2.2.2]
  exact and_iff_right (oneWave_data j).1

theorem oneWave_endpoint (j : I) :
    ¬ Balanced (oneWave j) ∧
    ∃ ψ : ℝ → ↥neutral, Localized (oneWave j) ψ ∧
      (∀ h, ψ h ∈ TorusAtlas.Clip.Boundary.particles) ∧
      (∀ h, ⟪vacuum,ψ h⟫_ℂ = 0) ∧
      (∀ᶠ h in 𝓝[>] (0:ℝ), ∀ μ, (ψ h).val μ ≠ 0 →
        (μ.card:ℝ) * h ≤ 1 ∧ budget freq (h,μ) ≤ 2) ∧
      Tendsto (fun h => expectation (fun μ => budget freq (h,μ)) (ψ h).val)
        (𝓝[>] 0) (𝓝 2) ∧
      Converges ψ (fun x => stress x j j) 1 := by
  obtain ⟨ha,hf,hq,hm⟩ := oneWave_data j
  obtain ⟨ψ,hp,hpart,hv,hc⟩ := endpoint ha
  have hn : oneWave j ≠ 0 := by
    intro hz
    simp [hz,first] at hf
  have hx := caps_within hp hc
  have ht := (rigidity hp hx).1 (some j) (some j)
  have hs : block (-flow (oneWave j)) (some j) (some j) = 1 := by
    rw [hq]
    simp [block,light,size,Pi.single_apply]
  rw [hs] at ht
  refine ⟨(unbalanced_endpoint j).2.2.1,ψ,hp,hpart,hv hn,?_,?_,ht⟩
  · unfold Caps at hc
    rwa [(unbalanced_endpoint j).2.1,hm] at hc
  rw [← hm]
  exact (mean_limit hp hx).2

#print axioms oneWave_threshold
#print axioms oneWave_endpoint

end ADM.Quantum.AntiWick.Infinite.Packet.Cost
