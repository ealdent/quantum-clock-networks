import SliceTileVacuum
import SliceTileCeiling

/-! # Sharp resolution dependence in the vacuum metric sector -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Mesh
open Pair Quantum
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open Motion (WaveBounds)
open AntiWick.Infinite (neutral Space End)
open LocalForm (metric)
open NeutralPoint (evolvedFull_compress evolvedFull_interior pointFull_selfAdjoint pathFull pointFull)
variable {s c a : ℝ} {u : Atlas s c}
    {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {w : Window u a} {h : ℝ}
set_option synthInstance.maxHeartbeats 410000
set_option synthInstance.maxSize 5200
set_option maxHeartbeats 1800000

open LocalAction.Torus LocalForm Real

/-- The inverse-resolution exponent for excess amplitude is attained on one
covariant family for each small h. The upper constant may depend on h. The
lower bound holds on a fixed vector at arbitrarily fine scales, outside a
countable exceptional set of times which may depend on the dense test set. -/
theorem sharp (w : Window u a) (hb : WaveBounds u a)
    (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) :
    ∃ k D : ℝ, 0 < k ∧ 0 < D ∧ ∀ᶠ h : ℝ in 𝓝[>] 0,
    ∃ (A : ℝ → ℝ → X → Op (Enlarged Physical)) (M : ℝ),
      Realizes (includeState Physical) (translation Physical) A
          (LocalForm.metric β ρ w h) D M ∧
      (∀ t, |t| ≤ D → ∀ v, excess (includeState Physical) (LocalForm.metric β ρ w h)
          (output (includeState Physical) A) M v t) ∧
      ∀ U : Set Physical, Dense U →
        {r ∈ Ioo (-D) D | ∀ v ∈ U, v ≠ 0 →
          excess (includeState Physical) (LocalForm.metric β ρ w h)
            (output (includeState Physical) A) (k*√h) v r}.Countable := by
  obtain ⟨C,d,hC,hd,hf⟩ := vacuum_excess w hb β ρ
  let k := √(C/(8*(4*π)^3))
  let D := min d (min a (1/2))
  have hD : 0 < D := lt_min hd (lt_min w.pos (by norm_num))
  have hk : 0 < k := by unfold k; positivity
  refine ⟨k,D,hk,hD,?_⟩
  filter_upwards [hf,self_mem_nhdsWithin] with h hl hp
  change 0 < h at hp
  obtain ⟨A,M,hA⟩ := vacuum w β ρ h
  have hh := hA.restrict (G':=LocalForm.metric β ρ w h) hD
      (min_le_right _ _) (fun _ _ => rfl)
  refine ⟨A,M,hh,fun _ ht v => hh.excess ht v,?_⟩
  intro U hu
  have hS : ∀ r ∈ Ioo (-D) D, |r| < D := fun _ hr => abs_lt.mpr hr
  apply hl (L:=1) (ε:=0) (η:=0) hu
    (fun r hr => lt_of_lt_of_le (hS r hr) (min_le_left _ _)) hh.fixed
    (fun v _ => by simpa only [zero_mul] using hh.localOn (S:=Ioo (-D) D) (fun r hr => (hS r hr).le) v)
    one_pos (mul_pos hk (Real.sqrt_pos.mpr hp)) le_rfl
  unfold k
  rw [mul_one,add_zero,add_zero,mul_pow _ (√h) 2,Real.sq_sqrt (by positivity),
    Real.sq_sqrt hp.le,← mul_assoc,mul_div_cancel₀ _ (by positivity)]
#print axioms sharp

end Mesh

end ADM.Slice
