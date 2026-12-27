import Formal.ClockPhaseDriftCounts

/-!
Use as many equally spaced samples as distinct real
frequencies, starting at zero. There is a valid spacing
inside any positive window, even after taking tuple sums.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.PhaseDrift
open Readout Resonance Register Offset Apparatus Grouped

open OrbitRead CircuitRead Batch BinaryStates BinarySign EnergyShell Selection Witness
open scoped ComplexConjugate ComplexOrder
variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J]
variable {F H : Z → ℝ} {ρ σ : Mat Z} {T : Operator Z} {M : Operator (I → Z)}
variable {p q : I → Z → ℂ} {d : Z → ℂ} {S R : Finset Z} {v w : Z → ℂ}
variable {i j : Z} {s t : ℝ} {f : Bool}
open ToneRead (spin signed)
variable {G : Z → ℝ} {a : I → ℝ} {δ : ℝ} {n : ℕ}


def bins (F : Z → ℝ) := univ.image F
def sample (s : ℝ) {m : ℕ} (k : Fin m) := (k.val : ℝ) * (2*s)

omit [Fintype Z] in
theorem shrink (h : ExchangeRead.Short F s) (p : 0 < t) (e : t ≤ s) :
    ExchangeRead.Short F t := by
  refine ⟨p,fun i j => ?_⟩
  have u := h.2 i j
  rw [ExchangeRead.angle,abs_mul,abs_of_pos h.1] at u
  rw [ExchangeRead.angle,abs_mul,abs_of_pos p]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left e (abs_nonneg _)) u

theorem small (F : Z → ℝ) (m : ℕ) (b : 0 < δ) :
    ∃ s, ExchangeRead.Short F s ∧ ∀ k : Fin m, sample s k ∈ Set.Ico 0 δ := by
  let v := 2*((m:ℝ)+1)
  let s := min (ExchangeRead.setting F) (δ/v)
  have u := ExchangeRead.short F
  have g : 0 < v := by unfold v;positivity
  have p : 0 < s := lt_min u.1 (div_pos b g)
  refine ⟨s,shrink u p (min_le_left ..),fun k => ⟨?_,?_⟩⟩
  · unfold sample;positivity
  have e : s * v ≤ δ := (le_div_iff₀ g).mp (min_le_right ..)
  have a : (k.val : ℝ) < m := by exact_mod_cast k.isLt
  refine lt_of_lt_of_le ?_ e
  unfold sample v
  nlinarith only [p,mul_lt_mul_of_pos_left a p]

theorem distinct (h : ExchangeRead.Short F s) {x y : ℝ} (p : x ∈ bins F)
    (q : y ∈ bins F) (e : spin (2*x*s) = spin (2*y*s)) : x = y := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp p
  obtain ⟨j,_,rfl⟩ := mem_image.mp q
  by_contra a
  exact OrbitRead.separate (ExchangeRead.active h i j a) e

end ClockNetwork.PhaseDrift
