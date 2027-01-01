import TorusSectorRead
import TorusSectorPenalty

/-! # Using uniformity only on the admitted compact physical data -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Packet.Sector
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusSpace
open MeasureTheory Charge
open TorusAtlas.Clip.Defect (Escaped limitFilter Concentrated large_sections small_h)
open TorusQuantum (Mode)
variable {K : Set Labels} {ψ : ℝ → ↥neutral} {x : ↥neutral} {h C B : ℝ}

theorem Supported.matching (hp : Supported K ψ) (F : Finset Site → Test) (G : Test)
    (hu : ∀ ε > 0, ∀ᶠ S in atTop, ∀ z ∈ K, |(F S).f z - G.f z| < ε) :
    Tendsto (fun p => (F p.1).eval ψ p.2 - G.eval ψ p.2) limitFilter (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  rw [eventually_curry_iff]
  filter_upwards [hu (ε/2) (half_pos he)] with S hs
  have h1 : ∀ z ∈ K, ((F S).deduct G 1).f z ≤ ε/2 := by
    intro z hz
    simpa [Test.deduct] using (abs_lt.mp (hs z hz)).2.le
  have h2 : ∀ z ∈ K, (G.deduct (F S) 1).f z ≤ ε/2 := by
    intro z hz
    have ht := hs z hz
    rw [abs_sub_comm] at ht
    simpa [Test.deduct] using (abs_lt.mp ht).2.le
  filter_upwards [hp.upper _ _ h1 ε (half_lt_self he),hp.upper _ _ h2 ε (half_lt_self he)]
    with h h₁ h₂
  rw [Test.eval_deduct,one_mul] at h₁ h₂
  rw [Real.dist_eq,sub_zero,abs_lt]
  exact ⟨by linarith only [h₂],h₁⟩

theorem parameter_iff {f : ℝ → ℝ} :
    Tendsto (fun p => f p.2) limitFilter (𝓝 0) ↔ Tendsto f (𝓝[>] (0:ℝ)) (𝓝 0) := by
  refine ⟨fun h U hU => ?_,fun ht => ht.comp small_h⟩
  obtain ⟨_,he⟩ := (eventually_curry_iff.mp (h.eventually hU)).exists
  exact he

#print axioms Supported.matching
#print axioms parameter_iff

end ADM.Quantum.AntiWick.Infinite.Packet.Sector
