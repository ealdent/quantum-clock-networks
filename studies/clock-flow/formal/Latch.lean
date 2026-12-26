import ClockFlow.Strip
import Mathlib.Analysis.InnerProductSpace.Basic

/-! A fixed binary effect with a permanent change at one integer
 forces all tick vectors (or all input spaces) to be orthogonal.
 Continuous permanence is impossible under the strip hypothesis. -/
noncomputable section
namespace ClockFlow.Latch
open Complex Edge
variable {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

structure Grid (v : ℤ → X → H) (M : H → H) : Prop where
  symmetric : ∀ a b, inner ℂ (M a) b = inner ℂ a (M b)
  invariant : ∀ i j x y, inner ℂ (v i x) (v j y) = inner ℂ (v 0 x) (v (j-i) y)
  ready : ∀ x, M (v 0 x) = v 0 x
  written : ∀ n, 0 < n → ∀ y, M (v n y) = 0

variable {M : H → H} {v : ℤ → X → H}

theorem forward (a : Grid v M) {i j : ℤ} (h : i < j) (x y : X) :
    inner ℂ (v i x) (v j y) = 0 := by
  rw [a.invariant,← a.ready x,a.symmetric,a.written _ (by omega),inner_zero_right]

theorem all_dates (a : Grid v M) {i j : ℤ} (h : i ≠ j) (x y : X) :
    inner ℂ (v i x) (v j y) = 0 := by
  rcases lt_or_gt_of_ne h with l|r
  · exact forward a l x y
  · rw [← inner_conj_symm, forward a r y x,map_zero]

theorem injective (a : Grid v M) (x : X) (p : ∀ i, v i x ≠ 0) :
    Function.Injective (fun i => v i x) := by
  intro i j e
  by_contra n
  have m := all_dates a n x x
  change v i x = v j x at e
  rw [e,inner_self_eq_zero] at m
  exact p j m

theorem no_plateau {f : ℂ → ℂ} {c h : ℝ} (g : 0 < h) (norm : f 0 = 1)
    (cont : Continuous f) (diff : DifferentiableOn ℂ f (band h))
    (edge : ∀ z : ℂ, z.im ≤ 0 → f z = f z.re) :
    ∃ t : ℝ, c < t ∧ f t ≠ 0 := by
  by_contra! fail
  have k : Boundary c h f := ⟨cont,diff,fun z m e => (edge z e).trans (fail z.re m)⟩
  have b := k.bottom g 0
  simp [norm] at b

theorem false_read (y z : H) (hy : ‖y‖ = 1) (symm : ∀ a b, inner ℂ (M a) b = inner ℂ a (M b))
    (onReady : M y = y) :
    ‖inner ℂ y z‖ ≤ ‖M z‖ := by
  calc
    ‖inner ℂ y z‖ = ‖inner ℂ y (M z)‖ := by rw [← symm,onReady]
    _ ≤ ‖y‖ * ‖M z‖ := norm_inner_le_norm _ _
    _ = _ := by rw [hy,one_mul]

end ClockFlow.Latch
