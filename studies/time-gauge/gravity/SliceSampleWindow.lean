import SliceSampleState
import SliceBinaryCellWindow

/-! # A sharp uniform recovery criterion at fixed geometry and fixed nonzero Planck scale -/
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
open BinaryCell

theorem half_factor {A : Space → Space} (ha : Detects A (unsharp tag tag_measurable false)) :
    ∃ k : ℂ, k ≠ 0 ∧ ∀ ψ, A ψ = k • (Q-Q*Q) ψ := by
  obtain ⟨k,hk,he⟩ := ha.1
  refine ⟨k,hk,?_⟩
  intro ψ
  have h : (1-Q) - (1-Q)*(1-Q) = Q-Q*Q := by
    rw [sub_mul,one_mul,mul_sub,mul_one,sub_sub_cancel]
  rw [he,unsharp,false_compress,h]

/-- The tilt, lapse pair and coordinate are independent of the input, the
band parameters and the filter along which the approximation is taken. -/
theorem sharp_threshold (R : Bool → ℝ) (h : ℝ) (hh : h ≠ 0) (ht : |t| ≤ T/2)
    (hr : ∀ i, |t + R i| ≤ T/2) (hlt : R false < R true) :
    let D := Direct.atlasBundle b (segment q) q.duration
    let z := jet (horizontal t) 0
    ∃ᶠ L in 𝓝 z.2, (z.1,L) ∈ D.patch.dom ∧
      ∃ (i : Fin 3) (m : V →L[ℝ] ℝ),
        let A := residual D R h tag_measurable (z.1,L) i m
        Detects A (unsharp tag tag_measurable false) ∧
        ∀ {ι : Type} {l : Filter ι} {B w : ι → ℝ}, (∀ᶠ n in l, 0 < B n) →
          (∀ᶠ n in l, 0 ≤ w n) →
          (Vanishes A l B w ↔ Tendsto (fun n => w n / B n) l (𝓝 0)) := by
  intro D z
  apply (state_test q b R h hh ht hr hlt).mono
  rintro L ⟨hL,i,m,ha⟩
  have hd := ha tag tag_measurable half_interior.1 half_interior.2
  obtain ⟨k,hk,he⟩ := half_factor hd
  exact ⟨hL,i,m,hd,fun hb hw => windows hb hw hk he⟩
#print axioms half_factor
#print axioms sharp_threshold

end Sample

end ADM.Slice
