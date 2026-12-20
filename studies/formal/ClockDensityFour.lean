import Formal.ClockDensityDense

/-!
The 010 preparation block uses exactly four of the eighteen
independent differences. Both nonzero signs of the coupling preserve
integer independence.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Density
open Readout Resonance Register Offset Apparatus Grouped

open Storage
variable {Y : Type} [Fintype Y] {ω : Y → ℝ}
open scoped ComplexConjugate

open Spectrum

theorem subset {A : Type} [Fintype A] (e : Independent ω) (f : A → Y)
    (h : Function.Injective f) : Independent (ω ∘ f) := by
  intro c g
  let z : Y → ℤ := Function.extend f c 0
  have w (i : A) : z (f i) = c i := h.extend_apply _ _ _
  have j : ∑ i, (c i:ℝ) * (ω ∘ f) i = ∑ k, (z k:ℝ) * ω k := by
    refine Fintype.sum_of_injective f h _ _ ?_ (fun i => by rw [w]; rfl)
    intro k d
    have a : z k = 0 := Function.extend_apply' _ _ k d
    simp [a]
  rw [j] at g
  intro i
  exact (w i).symm.trans (e z g (f i))

theorem scale {a : ℝ} (e : Independent ω) (h : a ≠ 0) :
    Independent (fun i => a * ω i) := by
  intro c g
  apply e c
  apply (mul_eq_zero.mp (show a * (∑ j, (c j:ℝ)*ω j) = 0 by
    simp_rw [mul_sum,mul_left_comm a (↑(c _))]
    exact g)).resolve_left h

def index : Fin 4 → Fin 28 := ![2,8,13,18]

def four (a : ℝ) (i : Fin 4) := -a * (levels (index i)-levels 24)

theorem four_independent {a : ℝ} (h : a ≠ 0) : Independent (four a) := by
  let f : Fin 4 → Fin 18 := ![5,6,7,8]
  have d : Function.Injective f := by
    change ∀ i j, f i = f j → i = j
    decide
  have j : four a = fun i => -a * (gaps ∘ f) i := by
    funext i
    fin_cases i <;> rfl
  rw [j]
  exact scale (subset Arithmetic.independent f d) (neg_ne_zero.mpr h)

end ClockNetwork.Density
