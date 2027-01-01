import SliceSampleResidual

/-! # One lapse pair and one tilted coordinate probe for every nonzero state -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Sample
open Pair Family Shift Hardy Binary MeasureTheory
open Quantum.TorusAtlas (Atlas Gauge)
open Quantum.Motion (Launch)
open Signal (segment)
variable {s c a T ε p t : ℝ} {u : Atlas s c} {j : Fin 5}
  {γ : ℝ → Quantum.TorusAtlas.State}
  (q : Launch u a j p T ε γ) (b : Gauge u)
/-- A state-independent detection test and its exact calibration. -/
def Detects (A : Space → Space) (Q : Op Space) : Prop :=
  (∃ c : ℂ, c ≠ 0 ∧ ∀ ψ, A ψ = c • (Q-Q*Q) ψ) ∧
  (∀ ψ, ψ ≠ 0 → A ψ ≠ 0) ∧
  (∀ ψ : H, ‖ψ‖ = 1 → Tendsto (fun n => A (packet n ψ)) atTop (𝓝 0))

theorem detects_of_factor {tag : ℝ → Bool} {hm : Measurable tag}
    (hi : (interior {r | tag r = false}).Nonempty)
    (ho : (interior {r | tag r = false}ᶜ).Nonempty)
    {A : Space → Space} {k : ℂ} (hk : k ≠ 0)
    (he : ∀ ψ, let Q := unsharp tag hm false; A ψ = k • (Q-Q*Q) ψ) : Detects A (unsharp tag hm false) := by
  have g := BinaryCell.proj_gate hm false
  refine ⟨⟨k,hk,he⟩,fun ψ hψ => ?_,fun ψ hψ => ?_⟩
  · rw [he]
    exact smul_ne_zero hk (g.injective_noise hi ho hψ)
  · have hh := (g.small hψ).const_smul k
    rw [smul_zero] at hh
    exact hh.congr fun n => (he _).symm

/-- The geometry is chosen before the partition, the state and the carrier.
Both offsets must lie in the uncut Einstein window. -/
theorem state_test (R : Bool → ℝ) (h : ℝ) (hh : h ≠ 0) (ht : |t| ≤ T/2)
    (hr : ∀ i, |t + R i| ≤ T/2) (hlt : R false < R true) :
    let D := Direct.atlasBundle b (segment q) q.duration
    let z := jet (horizontal t) 0
    ∃ᶠ L in 𝓝 z.2, (z.1,L) ∈ D.patch.dom ∧
      ∃ (i : Fin 3) (m : V →L[ℝ] ℝ), ∀ (tag : ℝ → Bool) (hm : Measurable tag),
        (interior {r | tag r = false}).Nonempty →
        (interior {r | tag r = false}ᶜ).Nonempty →
        Detects (residual D R h hm (z.1,L) i m) (unsharp tag hm false) := by
  intro D z
  have hz : z ∈ D.patch.dom := horizontal_mem b (segment q) q.duration t 0
  have hh' : (D.chart (R false)).g z.1 ≠ (D.chart (R true)).g z.1 :=
    metric_ne q b 0 ht (hr false) (hr true) hlt
  apply (test_factor D R h hh hz hh').mono
  rintro L ⟨hL,i,m,k,hk,he⟩
  exact ⟨hL,i,m,fun f hf hi ho => detects_of_factor hi ho hk (he f hf)⟩
#print axioms detects_of_factor
#print axioms state_test

end Sample

end ADM.Slice
