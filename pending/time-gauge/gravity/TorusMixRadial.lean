import TorusMixExperiment
import EinsteinLoopSites

/-! # Every sufficiently large integer radial cutoff has a missing interaction

The sites are the same radial cutoffs as for the cubic Hilbert-space problem.
A larger cutoff by five momentum units always suffices.
-/
noncomputable section
namespace ADM.Quantum.TorusModuli.Mix
open TorusSpace Filter Set
open LatticeCharge (Site)
open scoped Topology ContDiff NNReal
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1100000

open ScaleTT (waveRay₁ waveRay₂ waveRay₃ waveSites waveSum rayCosine)
open EinsteinVertex (wave₁ wave₂ wave₃ k₁ k₂ k₃ A₁ A₂ A₃)
open LatticeTT (TT tensor freq)
open LatticeShear (bending)
open LatticeCharge (idx)
open LatticeLift
open Response (Evolution window)

variable {S T : Finset Site} {s r c : ℝ} {n : ℕ}

open HJ.TensorCubic.Loop (sites mem_sites sites_mono)
open EinsteinVertex (freq₁ freq₂ freq₃)

variable {N M : ℕ}

theorem radial_triangle (hN : 16 ≤ N) (hM : N+5 ≤ M) :
    ∃ (n : ℕ) (hn : 0 < n), 4*n ≤ N ∧ N < 5*n ∧ 5*n ≤ M ∧
      pairSites n hn ⊆ sites N ∧ waveSites n hn ⊆ sites M ∧ Omits (sites N) n hn := by
  let n := N/5+1
  have hn : 0 < n := by omega
  have h₄ : 4*n ≤ N := by omega
  have h₅ : N < 5*n := by omega
  have hM' : 5*n ≤ M := by omega
  refine ⟨n,hn,h₄,h₅,hM',?_,?_,?_⟩
  · intro i hi
    apply mem_sites.mpr
    change freq i.1.val ≤ (N:ℝ)
    rcases (mem_pairSites hn i).mp hi with h|h
    · rw [h,freq₁]
      exact_mod_cast (show 3*n ≤ N by omega)
    · rw [h,freq₂]
      exact_mod_cast h₄
  · intro i hi
    exact mem_sites.mpr ((ScaleTT.waveSites_freq hn hi).2.trans (by exact_mod_cast hM'))
  · intro j hj
    have he := mem_sites.mp hj
    change freq (-(k₃ n)) ≤ (N:ℝ) at he
    rw [LatticeTT.frequency_neg,freq₃] at he
    exact h₅.not_ge (by exact_mod_cast he)

theorem radial (hN : 16 ≤ N) (hM : N+5 ≤ M)
    (u : Chart (sites N) r c) (v : Chart (sites M) r c) :
    ∃ (n : ℕ) (hn : 0 < n) (hs : pairSites n hn ⊆ sites N),
      N < 5*n ∧ 5*n ≤ M ∧
      ∃ (ε : ℝ) (_ : 0 < ε) (γ : ℝ → ℝ → Input (sites N)) (η : ℝ → ℝ → Input (sites M)),
        (∀ᶠ a in 𝓝 0, Experiment u v (sites_mono (show N ≤ M by omega))
          (sources hn hs) ε γ η r a) ∧
        Tendsto (fun a => deriv (fun t => reading v (detector n) (η a t)) 0 / a^2)
          (𝓝[≠] 0) (𝓝 (-4/c * Real.exp (-(5*r)))) ∧
        (∀ᶠ a in 𝓝[≠] (0:ℝ), ∀ᶠ t in 𝓝[≠] (0:ℝ),
          t ∈ window ε ∧ ∀ z : Point, v.P (η a t) ≠ LatticeChart.shifted z (u.P (γ a t))) := by
  obtain ⟨n,hn,_,h₁,h₂,hs,ht,hm⟩ := radial_triangle hN hM
  exact ⟨n,hn,hs,h₁,h₂,launched u v (sites_mono (by omega)) u.near.self_of_nhds
    v.near.self_of_nhds hn hs ht hm⟩

#print axioms radial_triangle
#print axioms radial
end ADM.Quantum.TorusModuli.Mix
