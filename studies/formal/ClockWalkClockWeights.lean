import Formal.ClockWalkClockReach

/-!
The zero-energy history is unique up to a scalar. At every vertex the clock has equal probability and the conditional ray records the reduced route.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.WalkClock
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection
open UnitaryAverage (BasisChange)
open WalkProbe (Bit Qubit act Probe home Reduced)
open scoped Matrix ComplexConjugate
variable {V E D X : Type} {r x y : V} {a b : E} {u v : List E}
variable {F : E → D → D} {z : D} {M : E → Mat Bit} {n : ℕ}
variable {G : V → E → V → Prop}
open scoped ComplexOrder MatrixOrder
variable [Fintype V] [Fintype E] {ψ : V × Bit → ℂ}

variable {φ : V × Bit → ℂ}

theorem proportional (c : Connected G r) (a : energy G r M *ᵥ ψ = 0) (j : ψ ≠ 0)
    (b : energy G r M *ᵥ φ = 0) : ∃ z : ℂ, φ = z • ψ := by
  refine ⟨slice φ r 0 / slice ψ r 0,?_⟩
  funext ⟨x,i⟩
  have t : slice φ x = (slice φ r 0 / slice ψ r 0) • slice ψ x := by
    obtain ⟨u,p⟩ := c x
    rw [reached a p,reached b p,smul_smul,div_mul_cancel₀ _ (present c a j)]
  exact congrFun t i

theorem even (p : Probe M n) (c : Connected G r) (a : energy G r M *ᵥ ψ = 0) (x : V) :
    ClockNetwork.weight (slice ψ x) = Complex.normSq (slice ψ r 0) := by
  obtain ⟨u,w⟩ := c x
  have z := WalkProbe.normalized p.unitary u
  rw [dot_self,Complex.ofReal_eq_one] at z
  rw [reached a w]
  simp only [ClockNetwork.weight,Pi.smul_apply,smul_eq_mul,map_mul,← mul_sum] at z ⊢
  rw [z,mul_one]

theorem total (p : Probe M n) (c : Connected G r) (a : energy G r M *ᵥ ψ = 0) :
    ClockNetwork.weight ψ = (Fintype.card V : ℝ) * Complex.normSq (slice ψ r 0) := by
  have f : ClockNetwork.weight ψ = ∑ x, ClockNetwork.weight (slice ψ x) := by
    simp only [ClockNetwork.weight,slice,Fintype.sum_prod_type]
  rw [f]
  simp only [even p c a,sum_const,card_univ,nsmul_eq_mul]

theorem uniform (p : Probe M n) (c : Connected G r) (a : energy G r M *ᵥ ψ = 0)
    (h : ClockNetwork.weight ψ = 1) (x : V) :
    ClockNetwork.weight (slice ψ x) = 1/Fintype.card V := by
  letI : Nonempty V := ⟨r⟩
  rw [even p c a,eq_div_iff (by positivity),mul_comm,← total p c a,h]

theorem conditional (p : Probe M n) (c : Connected G r) (a : energy G r M *ᵥ ψ = 0)
    (j : ψ ≠ 0) (w : Walk G r x u) :
    ray ((slice ψ r 0)⁻¹ • slice ψ x) = ray (act M (reduce u) home) := by
  rw [reached a w,inv_smul_smul₀ (present c a j),← route p]
  have z : act M u home = read (move M) home u := by
    clear w
    induction u with
    | nil => rfl
    | cons i l ih => rw [WalkProbe.act,ih,read];rfl
  rw [z]

end ClockNetwork.WalkClock
