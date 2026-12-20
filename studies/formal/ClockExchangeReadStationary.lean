import Formal.ClockExchangeReadDelay

/-!
Specialize the universal finite reader to bipartite
stationary clock states. The additive conservation law
is respected on each copy.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.ExchangeRead
open Readout Resonance Register Offset Apparatus Grouped

open EnergyShell BinaryStates Selection Witness Real
open scoped ComplexConjugate Kronecker
variable {X Y Z J : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype J]
variable {H F : Z → ℝ} {t s : ℝ} {f : Bool} {ρ σ : Mat Z}
variable {i j : Z} {M : Operator (Z × Z)}

def localFreq (A : X → ℝ) (z : X × Y) := A z.1

omit [Fintype Z] in
theorem cross_equal (h : Stationary H ρ) (F : Z → ℝ) (t s : ℝ) (f : Bool)
    (x y : Z × Z) (g : twins F ρ t s f x y ≠ 0) :
    H x.1 = H y.1 ∧ H x.2 = H y.2 := by
  rw [twins,Matrix.kroneckerMap_apply,entry,entry] at g
  exact ⟨h _ _ (right_ne_zero_of_mul (left_ne_zero_of_mul g)),
    h _ _ (right_ne_zero_of_mul (right_ne_zero_of_mul g))⟩

def Legal (H : Z → ℝ) (T : Operator (Z × Z)) :=
  let U := LinearMap.toMatrix' T
  Commute (Matrix.diagonal (fun p : Z × Z => (H p.1:ℂ))) U ∧
  Commute (Matrix.diagonal (fun p : Z × Z => (H p.2:ℂ))) U ∧
  ∀ d : Z → ℂ, Commute (Matrix.diagonal (tag d)) U

variable {A : X → ℝ} {B : Y → ℝ} {τ : Mat (X × Y)}

theorem fixed (k : Commute (totalLaw A B) τ) : Stationary (EnergyShell.energy A B) τ :=
  fun i j p => (preserves k (EnergyShell.energy A B j) i j p).mpr rfl

theorem direction (k : Commute (totalLaw A B) τ) (u : State τ)
    (d : Short (localFreq (Y:=Y) A) s) (t : ℝ) (f : Bool) :
    1/2 < win (reader (EnergyShell.energy A B) (localFreq A) s) (localFreq A) τ t s f ↔
      Quadrature.Changes A τ := by
  rw [success u (fixed k),Quadrature.changes,show Quadrature.Active A τ ↔
    0 < contrast (localFreq A) τ s from (iff_positive τ d).symm]
  constructor <;> intro g <;> linarith

theorem uniform_reader (A : X → ℝ) (B : Y → ℝ) :
    ∃ s > (0:ℝ), ∃ M : Operator ((X × Y) × X × Y), Effect M ∧
      Legal (EnergyShell.energy A B) M ∧
      ∀ τ, State τ → Commute (totalLaw A B) τ → ∀ t f,
        (1/2 < win M (localFreq A) τ t s f ↔ Quadrature.Changes A τ) := by
  let F := localFreq (Y:=Y) A
  let H := EnergyShell.energy A B
  exact ⟨setting F,(short F).1,reader H F (setting F),valid H F _,
    laws H F (setting F),fun τ u k t f => direction k u (short F) t f⟩

end ClockNetwork.ExchangeRead
