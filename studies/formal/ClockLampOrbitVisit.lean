import Formal.ClockLampOrbitExposure

/-!
The times are free to precede any fixed cutoff. Compatibility
ensures an arbitrarily accurate visit to every desired row
using the same nonzero coupling.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampOrbit
open Readout Resonance Register Offset Apparatus Grouped

open LampLimit LampFrame PhaseCode FiniteDial Spectrum Arithmetic Storage Density
open scoped ComplexConjugate
open Onset Past
variable {A B : Type} [Fintype A] [Fintype B] {a ε z : ℝ} {p : Pattern A (Fin 28)} {r : A → ℝ}

def Close (p : Pattern A (Fin 28)) (a ε : ℝ) (r : A → ℝ) :=
  ∀ k i, ‖LampLimit.dial levels a (r k) i - p.z k i‖ < ε

theorem visits (h : Reachable a p) (b : 0 < ε) (z : ℝ) :
    ∃ r, (∀ k, r k < z) ∧ Close p a ε r := by
  have c (k : A) : ∃ t : ℝ, t < z ∧ ∀ i, ‖LampLimit.dial levels a t i - p.z k i‖ < ε := by
    obtain ⟨ν,d,w⟩ := h k
    obtain ⟨L,_,m⟩ := approach d 1 b
    obtain ⟨t,x,y⟩ := m (z-L-1)
    refine ⟨t,by linarith [x.2],?_⟩
    intro i
    rw [w i]
    exact y i
  choose r l m using c
  exact ⟨r,l,m⟩

theorem weighted (d : Draw A) (u : A → ℂ) {x : ℝ} (h : ∀ k, ‖u k‖ ≤ x) : ‖d.avg u‖ ≤ x := by
  calc
    _ ≤ ∑ k, d.prob k*x := by
      apply (norm_sum_le _ _).trans
      refine sum_le_sum fun k _ => ?_
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (d.positive k)]
      exact mul_le_mul_of_nonneg_left (h k) (d.positive k).le
    _ = x := by rw [← sum_mul,d.total,one_mul]

theorem character (a t : ℝ) (i j : Fin 28) :
    rotation (a*(levels i-levels j)) t =
      LampLimit.dial levels a t j * conj (LampLimit.dial levels a t i) := by
  rw [LampLimit.dial,LampLimit.dial,flip_time,neg_neg,mul_comm (rotation _ t),mul_sub,
    Density.sub]

end ClockNetwork.LampOrbit
