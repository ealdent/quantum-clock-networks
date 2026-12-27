import Formal.ClockPairGridEight

/-!
Thirteen distinct-pair comparisons already exclude every pattern whose six interior offsets are minus one, zero or one.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.PairGrid
open Readout Resonance Register Offset Apparatus Grouped

open BandDetune BandClock OrbitRead CircuitRead Batch BinaryStates BinarySign EnergyShell Selection Witness
open ToneRead (spin signed)
open scoped ComplexConjugate Kronecker
variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J]
variable {r d n : ℕ} {i j : Fin d} {s t : ℝ} {f e : Bool}
variable {x y : Site d} {k l : Fin r}
variable {m c b K : ℕ}
variable {A B G : Fin d → ℝ} {δ η β : ℝ}
variable {F : Z → ℝ} {ρ : Mat Z}

open GridRadius (Best Hidden Fits Ends Feasible)
open CompactGrid (Supports Least)
open TwoRead (Weak)
variable {v : Fin d → ℤ} {R D : ℕ}


def passes (v : Fin 8 → ℤ) : Prop :=
    v 0 + v 7 ≠ v 2 + v 5 ∧
    v 1 + v 4 ≠ v 2 + v 3 ∧
    v 1 + v 5 ≠ v 2 + v 4 ∧
    v 1 + v 7 ≠ v 2 + v 6 ∧
    v 1 + v 6 ≠ v 3 + v 4 ∧
    v 1 + v 7 ≠ v 3 + v 5 ∧
    v 2 + v 5 ≠ v 3 + v 4 ∧
    v 2 + v 6 ≠ v 3 + v 5 ∧
    v 2 + v 7 ≠ v 3 + v 6 ∧
    v 2 + v 7 ≠ v 4 + v 5 ∧
    v 3 + v 6 ≠ v 4 + v 5 ∧
    v 3 + v 7 ≠ v 4 + v 6 ∧
    v 4 + v 7 ≠ v 5 + v 6

theorem necessary {v : Fin 8 → ℤ} (a : Distinct v) : passes v := by
  have bad (i j k l : Fin 8) (p : i < j) (q : k < l)
      (b : i.val+j.val = k.val+l.val) (c : i ≠ k) :
      v i + v j ≠ v k + v l := fun t => c (a i j k l p q b t)
  exact ⟨
    bad 0 7 2 5 (by decide) (by decide) (by decide) (by decide),
    bad 1 4 2 3 (by decide) (by decide) (by decide) (by decide),
    bad 1 5 2 4 (by decide) (by decide) (by decide) (by decide),
    bad 1 7 2 6 (by decide) (by decide) (by decide) (by decide),
    bad 1 6 3 4 (by decide) (by decide) (by decide) (by decide),
    bad 1 7 3 5 (by decide) (by decide) (by decide) (by decide),
    bad 2 5 3 4 (by decide) (by decide) (by decide) (by decide),
    bad 2 6 3 5 (by decide) (by decide) (by decide) (by decide),
    bad 2 7 3 6 (by decide) (by decide) (by decide) (by decide),
    bad 2 7 4 5 (by decide) (by decide) (by decide) (by decide),
    bad 3 6 4 5 (by decide) (by decide) (by decide) (by decide),
    bad 3 7 4 6 (by decide) (by decide) (by decide) (by decide),
    bad 4 7 5 6 (by decide) (by decide) (by decide) (by decide)⟩

def val (a : Fin 3) : ℤ := (a.val:ℤ)-1
def small (a b c d e f : Fin 3) : Fin 8 → ℤ :=
  ![0,val a,val b,val c,val d,val e,val f,0]

set_option maxHeartbeats 2000000 in
theorem obstruction : ∀ a b c d e f, ¬passes (small a b c d e f) := by
  unfold passes
  decide +kernel

end ClockNetwork.PairGrid
