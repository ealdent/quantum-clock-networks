import Formal.ClockLampOrbitClock

/-!
Prescribe an arbitrary ranking of the desired phases, with any
positive separation. A finite bound on the waiting window for
each row suffices. Larger ranks are earlier. Ties are allowed.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampOrder
open Readout Resonance Register Offset Apparatus Grouped

open LampLimit LampFrame PhaseCode FiniteDial Spectrum Arithmetic Storage Density
open scoped ComplexConjugate
open Onset Past LampOrbit
variable {A B : Type} [Fintype A] [Fintype B] {a ε z : ℝ} {p : Pattern A (Fin 28)} {r : A → ℝ}

theorem window (h : Reachable a p) (b : 0 < ε) (k : A) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ T : ℝ, ∃ t ∈ Set.Icc T (T+L),
      ∀ i, ‖LampLimit.dial levels a t i - p.z k i‖ < ε := by
  obtain ⟨ν,d,w⟩ := h k
  obtain ⟨L,g,m⟩ := approach d 1 b
  exact ⟨L,g,fun T => by simpa only [w,LampLimit.dial] using m T⟩

def Ordered (o : A → ℕ) (d : ℝ) (r : A → ℝ) :=
  ∀ i j, o j < o i → r i + d < r j

theorem revisit (h : Reachable a p) (b : 0 < ε) (o : A → ℕ)
    (z : ℝ) {d : ℝ} (q : 0 ≤ d) :
    ∃ r, (∀ k, r k < z) ∧ Ordered o d r ∧ Close p a ε r := by
  choose L l w using window h b
  let M := ∑ k, L k
  have bound (i : A) : L i ≤ M := single_le_sum (fun k _ => l k) (mem_univ i)
  have g : 0 ≤ M := sum_nonneg fun k _ => l k
  let start (k : A) := z - M - 1 - (o k:ℝ)*(M+d+1)
  choose u e m using fun k => w k (start k)
  refine ⟨u,fun k => ?_,fun i j t => ?_,m⟩
  · apply (e k).2.trans_lt
    unfold start
    linarith [show 0 ≤ (o k:ℝ)*(M+d+1) by positivity,bound k]
  have x : (o j:ℝ) + 1 ≤ o i := by exact_mod_cast t
  apply lt_of_lt_of_le _ (e j).1
  have y := (e i).2
  unfold start at *
  linarith [mul_le_mul_of_nonneg_right x (show 0 ≤ M+d+1 by positivity),bound i]

end ClockNetwork.LampOrder
