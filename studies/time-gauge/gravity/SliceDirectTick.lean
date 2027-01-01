import SliceDirectEinstein
import SliceDirectObservable

/-! # A changing effect in the Dirac commutant -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Direct
open MeasureTheory Pair Shift
open Quantum.TorusAtlas (Atlas Gauge)
open Quantum.Motion.Moving (Segment)
open Quantum.Motion (Launch)
open Signal (segment)
open scoped BoundedContinuousFunction Classical

variable {s c a T ε r t h p : ℝ} {u : Atlas s c} {j : Fin 5}
  {γ : ℝ → Quantum.TorusAtlas.State} {S : Finset X} {ψ : H}


open Family
variable (q : Launch u a j p T ε γ)

/-- Transported binary effect, acting at a fixed solution. -/
def tick (t : ℝ) : Op H := (1/2 : ℝ) • (1 : Op H) + shear q t

theorem tick_self (t : ℝ) : IsSelfAdjoint (tick q t) := by
  rw [IsSelfAdjoint,tick,star_add,star_smul,star_trivial,star_one,shear_self q t]

theorem tick_zero : tick q 0 = effect q := rfl

theorem tick_mult (t : ℝ) : ∃ f : ℝ →ᵇ ℂ, tick q t = multiplier f := by
  have hs : ∃ g : ℝ →ᵇ ℂ, shear q t = multiplier g := by
    rw [shear,Shift.view_multiplier]
    exact ⟨_,rfl⟩
  obtain ⟨g,hg⟩ := hs
  refine ⟨((1/2:ℝ):ℂ) • (1 : ℝ →ᵇ ℂ) + g,?_⟩
  rw [tick,hg,map_add,map_smul,map_one,Complex.coe_smul]

theorem tick_observable (b : Bundle) (S : Finset X) (t : ℝ) :
    Observable b S (tick q t) := by
  obtain ⟨f,hf⟩ := tick_mult q t
  rw [hf]
  exact observable_multiplier _ _ _

theorem tick_intertwines (t : ℝ) (ψ : H) : U t (tick q t ψ) = effect q (U t ψ) := by
  simp only [tick,effect,shear,Shift.view,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply,ContinuousLinearMap.mul_apply,
    map_add,unitary_apply,← U_add,add_neg_cancel,neg_zero,U_zero,zero_add]
  rw [← Complex.coe_smul,← Complex.coe_smul, map_smul]

theorem tick_mean (t : ℝ) (ψ : H) :
    (⟪ψ,tick q t ψ⟫_ℂ).re = probability q ψ t := by
  rw [probability,← tick_intertwines,(U t).inner_map_map]

theorem tick_bounds (t : ℝ) (ψ : H) :
    1/4 * ‖ψ‖^2 ≤ (⟪ψ,tick q t ψ⟫_ℂ).re ∧ (⟪ψ,tick q t ψ⟫_ℂ).re ≤ 3/4 * ‖ψ‖^2 := by
  rw [tick_mean,probability]
  simpa only [(U t).norm_map] using effect_bounds q (U t ψ)

#print axioms tick_self
#print axioms tick_zero
#print axioms tick_mult
#print axioms tick_observable
#print axioms tick_intertwines
#print axioms tick_mean
#print axioms tick_bounds

end Direct

end ADM.Slice
