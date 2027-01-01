import SliceLaunchEntry

/-! # One initial probe separates all different magnitudes -/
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

/-- One centered coordinate probe at the initial surface. A universal vector
quantifier remains, as is appropriate for an operator equality. -/
def Initial (q : ι → Entry u a) (b : Gauge u) (i₀ : ι)
    (P : ι → Op E) (h : ℝ) (k : Fin 3) : Prop :=
  Spot (frames q b) i₀ P h k (horizontal 0) (Pair.component (some k))

omit [CompleteSpace E] in
theorem Initial.product (he : Initial q b i₀ P h k) (ht : ∑ i, P i = 1) (hh : h ≠ 0) :
    average P (rates q) * reciprocal P (rates q) = 1 := by
  apply Spot.product he ht hh (good_zero q b i₀) (Real.exp_pos (-(2*s))).ne'
  · intro i
    rw [show (jet (horizontal 0) 0).2 = fderiv ℝ (horizontal 0) 0 from rfl,horizontal_space]
    exact LaunchRate.up (q i).q b 0 k
  · exact fun i j => LaunchRate.ratio (q j).q (q i).q b b 0

theorem Initial.blocks (he : Initial q b i₀ P h k) (ha : ∀ i, IsSelfAdjoint (P i))
    (hp : ∀ i x, 0 ≤ (⟪x,P i x⟫_ℂ).re)
    (ht : ∑ i, P i = 1) (hh : h ≠ 0) {i j : ι} (hn : |(q i).p| ≠ |(q j).p|) :
    P i * P j = 0 :=
  LaunchJensen.orthogonal ha hp ht (rates_pos q) (he.product ht hh)
    (LaunchRate.rate_ne s c hn)

theorem initial_iff [DecidableEq ι] (ha : ∀ i, IsSelfAdjoint (P i))
    (hp : ∀ i x, 0 ≤ (⟪x,P i x⟫_ℂ).re) (ht : ∑ i, P i = 1) (hh : h ≠ 0)
    (hd : Function.Injective (fun i => |(q i).p|)) :
    Initial q b i₀ P h k ↔ ∀ i j, P i * P j = if i = j then P i else 0 := by
  constructor
  · intro he
    exact LaunchJensen.sharp_of_orthogonal ht
      fun _ _ hne => he.blocks ha hp ht hh (hd.ne hne)
  · intro he
    exact Pulse.spot (Exact.pulse (projective he (frames q b) i₀ h) k) _ _

theorem exact_iff_initial (ha : ∀ i, IsSelfAdjoint (P i))
    (hp : ∀ i x, 0 ≤ (⟪x,P i x⟫_ℂ).re) (ht : ∑ i, P i = 1) (hh : h ≠ 0)
    (hd : Function.Injective (fun i => |(q i).p|)) (k : Fin 3) :
    Exact (frames q b) i₀ P h ↔ Initial q b i₀ P h k := by
  classical
  exact ⟨fun he => (he.pulse k).spot _ _,
    fun he => projective ((initial_iff ha hp ht hh hd).mp he) _ _ _⟩
#print axioms Initial.product
#print axioms Initial.blocks
#print axioms initial_iff
#print axioms exact_iff_initial

end Ensemble

end ADM.Slice
