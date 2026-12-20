import Formal.ClockDensityMixture

/-!
Translates separated by more than the base span have no
coincident time labels. One clock can therefore include arbitrary
prescribed interior readings without ambiguous duplicate times.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Density
open Readout Resonance Register Offset Apparatus Grouped

open FiniteDial Spectrum
variable {A : Type} [Fintype A] {a : ℝ} {n : ℕ} [NeZero n]

def reserve (a : ℝ) : ℝ := 2498098455880/10^9/|a|

theorem reserve_nn (a : ℝ) : 0 ≤ reserve a := by unfold reserve; positivity

variable (R : Rule levels a A) (τ : Fin n → ℝ)

omit [NeZero n] in
theorem apart (h : a ≠ 0)
    (w : ∀ i j, |a| * (R.time i-R.time j) ≤ 2498098455880/10^9)
    (y : ∀ i j, i < j → τ i + reserve a < τ j) {i j : Fin n} (d : i < j)
    (k l : A) : R.time k + τ i < R.time l + τ j := by
  have e : R.time k-R.time l ≤ reserve a := by
    rw [reserve,le_div_iff₀ (abs_pos.mpr h),mul_comm]
    exact w k l
  linarith [y i j d]

theorem distinct (h : a ≠ 0) (j : Function.Injective R.time)
    (w : ∀ i l, |a| * (R.time i-R.time l) ≤ 2498098455880/10^9)
    (y : ∀ i j, i < j → τ i + reserve a < τ j) :
    Function.Injective (mixture R τ).time := by
  rintro ⟨i,k⟩ ⟨b,l⟩ g
  change R.time k + τ i = R.time l + τ b at g
  rcases lt_trichotomy i b with d|d|d
  · exact False.elim ((apart R τ h w y d k l).ne g)
  · subst b
    exact Prod.ext rfl (j (add_right_cancel g))
  exact False.elim ((apart R τ h w y d l k).ne g.symm)

end ClockNetwork.Density
