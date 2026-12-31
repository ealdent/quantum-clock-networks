import SliceDirectCorrectionBase
import SliceDirectTick

/-! # A class of corrections passing all first order comparisons -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Direct
open Pair Shift Symbol
open scoped BoundedContinuousFunction Classical
variable {b : Bundle} {h : ℝ} {x : X} {R : Surface} {F : X → ℝ}
  {A : Surface → Op H} {B : Channel → Surface → Op H}
  {G : X → Fiber.Coeff}


theorem fixed_correction {D : Op H} {E : Channel → Op H}
    (hd : ∀ S, Observable b S D) (he : ∀ S k, Observable b S (E k)) (h : ℝ) :
    Correction b h (fun _ => D) (fun k _ => E k) := by
  intro x k
  let U := (hd {x}).onFull
  let W := (he {x} k).onFull
  refine ⟨U,W,fun _ _ => rfl,fun _ _ => rfl,?_⟩
  let K := gen b h (regular_one {x}) (regular_zero {x})
  let L := gen b h (regular_pulse {x} k) (regular_zero {x})
  have hUL : U * L = L * U := ((hd {x}).gen_commute h _ _).eq
  have hWK : W * K = K * W := ((he {x} k).gen_commute h _ _).eq
  have hx : br (K+U) (L+W) - br K L = br U W := by
    simp only [br,add_mul,mul_add,hUL,hWK]
    abel
  have hc : Acts (br U W) (fun _ => (D * E k - E k * D).toLinearMap) := by
    intro R w
    rfl
  intro i
  change br (br (K+U) (L+W) - br K L) _ = 0
  rw [hx]
  exact hc.commutes _

theorem multiplier_correction (b : Bundle) (h : ℝ)
    (f : ℝ →ᵇ ℂ) (g : Channel → ℝ →ᵇ ℂ) :
    Correction b h (fun _ => multiplier f) (fun k _ => multiplier (g k)) :=
  fixed_correction (fun _ => observable_multiplier _ _ f)
    (fun _ k => observable_multiplier _ _ (g k)) h

#print axioms fixed_correction
#print axioms multiplier_correction

end Direct

end ADM.Slice
