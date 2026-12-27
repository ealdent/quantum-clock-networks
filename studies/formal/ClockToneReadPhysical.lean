import Formal.ClockToneReadDetector

/-!
One state supplies both binary response functions.
The labels denote alternative instrument settings.
Every readout can use a fresh copy of that same state.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.ToneRead
open Readout Resonance Register Offset Apparatus Grouped

open Real DualTone ClockTrials
open scoped ComplexConjugate
variable {x y r β t δ ε : ℝ} {p q n : ℕ} {z : ℂ} {f j : Bool}
variable {w : Index → ℝ}
open Witness Selection Monitor

def table (r β t : ℝ) (f : Bool) : Table Bool := fun j s =>
  mean (detector r j (signed f s)) (state r β t)

theorem readings (r β t : ℝ) (f : Bool) : table r β t f = data r β t f :=
  funext fun j => funext fun s => curve r β t (signed f s) j

theorem physical (r β t : ℝ) :
    SymmetricOp (totalLaw r) ∧
    Eigen (totalLaw r) 0 (state r β t) ∧ weight (state r β t) = 1 ∧
    (∀ M, mean (joined M 0) (state r β t) = mixed M ∧
      mean (joined 0 M) (state r β t) = mixed M) ∧
    (∀ j s, Storage.Sharp (detector r j s) ∧ Commute (totalLaw r) (detector r j s)) ∧
    ∀ f, table r β t f = data r β t f :=
  ⟨herm r,(fixed r β t).1,(fixed r β t).2,marginal r β t,
    fun j s => ⟨sharp_detector r j s,conserved r j s⟩,readings r β t⟩

theorem mirror (r β t : ℝ) (f : Bool) :
    table r (-β) (-t) (!f) = table r β t f := by
  rw [readings,readings]
  funext j s
  have a : DualTone.phase r (-β) j (-t + signed (!f) s) =
      -DualTone.phase r β j (t + signed f s) := by
    cases j <;> cases f <;> simp [DualTone.phase,signed] <;> ring
  change DualTone.chance (DualTone.phase r (-β) j (-t+signed (!f) s)) =
    DualTone.chance (DualTone.phase r β j (t+signed f s))
  rw [a,DualTone.chance,DualTone.chance,cos_neg]

theorem certified (b : 0 < p) (d : 0 < q) (m : 0 < DualTone.radius p q β)
    (k : 0 < n) (t : ℝ) (f : Bool) :
    1-DualTone.failure n (DualTone.radius p q β) ≤
      run (ask ((p:ℝ)/q)) (answer p q β) n (table ((p:ℝ)/q) β t f) f := by
  rw [readings]
  exact algorithm b d m k t f

end ClockNetwork.ToneRead
