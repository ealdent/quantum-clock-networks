import SliceConeBlocks
import SliceConeObservable
import SliceLaunchInitialBlocks

/-! # Arbitrarily many marked Einstein initial data require orthogonal sectors -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Ensemble
open Pair Sample Multi
open Sample.Binary (coord site ratio cross response)
open LaunchJensen (average reciprocal)
variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {F : ι → Frame} {i₀ : ι} {P : ι → Op E} {r : ι → ℝ}
  {h m : ℝ} {z : Jet} {k : Fin 3} {l : V →L[ℝ] ℝ}
open Quantum
open Quantum.TorusAtlas (Atlas Gauge)
open Quantum.Motion (Launch)
open Quantum.TorusAtlas.Clip (Window)
variable {s c a t : ℝ} {u : Atlas s c}
variable {q : ι → Entry u a} {b : Gauge u} [CompleteSpace E]

/-- Distinct shear kicks or directions separate even for a list containing
arbitrarily many equal initial rates. -/
theorem orthogonal (ha : ∀ i, IsSelfAdjoint (P i)) (hp : ∀ i x, 0 ≤ (⟪x,P i x⟫_ℂ).re)
    (ht : ∑ i, P i = 1) (hh : h ≠ 0)
    (he : ∀ k, Pulse (frames q b) i₀ P h k) {i j : ι}
    (hd : (q i).j ≠ (q j).j ∨ (q i).p ≠ (q j).p) : P i * P j = 0 := by
  by_contra hn
  obtain ⟨D,hD,hupper⟩ := duration q i₀
  have hg := LaunchRate.all_gap (q i).q (q j).q b hd
  have hw : ∀ᶠ t : ℝ in 𝓝[≠] 0, |t| < D :=
    (continuous_abs.continuousAt (x:=0)).continuousWithinAt.eventually
      (gt_mem_nhds (by simpa using hD : |(0:ℝ)| < D))
  obtain ⟨t,hsmall,hg'⟩ := (hw.and hg).exists
  have hz := horizontal_mem q b (fun k => hsmall.le.trans (hupper k)) 0
  exact hg' b b 0 0 (Cone.overlap ha hp ht hh hz he hn).2

theorem all_kicks [DecidableEq ι] (ha : ∀ i, IsSelfAdjoint (P i)) (hp : ∀ i x, 0 ≤ (⟪x,P i x⟫_ℂ).re)
    (ht : ∑ i, P i = 1) (hh : h ≠ 0)
    (hd : ∀ i j, i ≠ j → (q i).j ≠ (q j).j ∨ (q i).p ≠ (q j).p) :
    Exact (frames q b) i₀ P h ↔ ∀ i j, P i * P j = if i = j then P i else 0 := by
  refine ⟨fun he => LaunchJensen.sharp_of_orthogonal ht ?_,fun e => projective e _ _ _⟩
  exact fun i j hij => orthogonal ha hp ht hh he.pulse (hd i j hij)

theorem all_pulses [DecidableEq ι] (ha : ∀ i, IsSelfAdjoint (P i)) (hp : ∀ i x, 0 ≤ (⟪x,P i x⟫_ℂ).re)
    (ht : ∑ i, P i = 1) (hh : h ≠ 0)
    (hd : ∀ i j, i ≠ j → (q i).j ≠ (q j).j ∨ (q i).p ≠ (q j).p) :
    (∀ k, Pulse (frames q b) i₀ P h k) ↔ ∀ i j, P i * P j = if i = j then P i else 0 :=
  (Cone.three_tests ha hp ht hh).symm.trans (all_kicks ha hp ht hh hd)
#print axioms orthogonal
#print axioms all_kicks
#print axioms all_pulses

end Ensemble

end ADM.Slice
