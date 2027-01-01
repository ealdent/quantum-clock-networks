import SliceLaunchInitial

/-! # What the initial probe sees and exactly what it misses -/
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

omit [CompleteSpace E] in
theorem initial_of_blocks (ht : ∑ i, P i = 1)
    (ho : ∀ i j, |(q i).p| ≠ |(q j).p| → P i * P j = 0) :
    Initial q b i₀ P h k := by
  let F := frames q b
  let z := jet (horizontal 0) 0
  let l := Pair.component (some k)
  intro v
  dsimp only
  rw [gen_mixed_probe F i₀ P h (good_zero q b i₀),
    raised_probe F i₀ P h (good_zero q b i₀),Sample.Binary.pulse_slope]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  calc
    _ = ∑ i, (l (z.2 ((F j).up z (coord k))) : ℂ) • ((P i * P j) v) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hn : |(q i).p| = |(q j).p|
      · have hr : rates q i = rates q j := by
          unfold rates LaunchRate.rate
          rw [← sq_abs (q i).p,hn,sq_abs]
        have hc : ratio (F j) (F i) z = 1 :=
          (LaunchRate.ratio (q j).q (q i).q b b 0).trans
            (show rates q i / rates q j = 1 by rw [hr,div_self (rates_pos q j).ne'])
        change (l (z.2 (ratio (F j) (F i) z • (F j).up z (coord k))) : ℂ) • _ = _
        rw [hc,one_smul]
      · rw [ho i j hn,ContinuousLinearMap.zero_apply,smul_zero,smul_zero]
    _ = _ := by rw [← Finset.smul_sum,← ContinuousLinearMap.sum_apply,← Finset.sum_mul,ht,one_mul]

theorem initial_blocks (ha : ∀ i, IsSelfAdjoint (P i)) (hp : ∀ i x, 0 ≤ (⟪x,P i x⟫_ℂ).re)
    (ht : ∑ i, P i = 1) (hh : h ≠ 0) :
    Initial q b i₀ P h k ↔ ∀ i j, |(q i).p| ≠ |(q j).p| → P i * P j = 0 :=
  ⟨fun he _ _ hn => he.blocks ha hp ht hh hn,initial_of_blocks ht⟩
#print axioms initial_of_blocks
#print axioms initial_blocks

end Ensemble

end ADM.Slice
