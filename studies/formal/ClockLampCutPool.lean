import Formal.ClockLampCutCompress
import Formal.ClockLampDecisionPool

/-!
Pool a complete measurement into four effects, indexed by the
chronological bit and the lamp bit. Both marginalization and
energy conservation are exact.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampCut
open Readout Resonance Register Offset Apparatus Grouped

open LampOrder LampOrbit LampLimit LampDecision FiniteDial Spectrum Storage Onset
variable {A Y : Type} [Fintype A] [Fintype Y] {a d z δ : ℝ}
variable {R : Rule levels a A} {D : Rule levels a (A ⊕ Y)}
open Stationary Reservoir
variable {X : Type} [Fintype X] {F K P : Operator X} {b : ℝ}


def coarse (g : A → Bool) (T : A × ZMod 2 → Operator X) (k : Bool × ZMod 2) :=
  ∑ i ∈ univ with g i = k.1, T (i,k.2)

theorem normalize (g : A → Bool) (T : A × ZMod 2 → Operator X) (t : POVM T) :
    ∑ i, coarse g T i = 1 := by
  rw [← t.2,Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [coarse]
  rw [sum_comm,show (∑ x, ∑ y, T (x,y)) = ∑ y, ∑ x, T (x,y) from sum_comm]
  exact sum_congr rfl fun y _ => sum_fiberwise _ g (fun i => T (i,y))

theorem device (g : A → Bool) {T : A × ZMod 2 → Operator X} (t : POVM T)
    (c : ∀ i, Commute F (T i)) :
    POVM (coarse g T) ∧ ∀ i, Commute F (coarse g T i) := by
  have h (i : Bool × ZMod 2) : SymmetricOp (coarse g T i) := by
    intro u v
    rw [← dual v,coarse,Monitor.matrix_sum,Monitor.matrix_sum,map_sum]
    exact sum_congr rfl fun j _ => by rw [(t.1 (j,i.2)).herm,dual]
  constructor
  · apply assembled _ h
    · intro i u
      rw [coarse,Monitor.mean_sum]
      exact sum_nonneg fun j _ => (t.1 _).lower u
    intro u v
    rw [← Monitor.matrix_sum,normalize _ _ t,Module.End.one_apply]
  exact fun i => Commute.sum_right _ _ _ fun j _ => c _

def record (T : Bool × ZMod 2 → Operator X) (u : X → ℂ) : Results Bool :=
  fun i j => mean (T (i,j)) u

theorem add_rows (g : A → Bool) (T : A × ZMod 2 → Operator X) (u : X → ℂ) :
    record (coarse g T) u = pool g (fun i j => mean (T (i,j)) u) := by
  funext i j
  simp only [record,coarse,Monitor.mean_sum,pool,merge]
  refine sum_congr ?_ (fun _ _ => rfl)
  ext k
  simp

end ClockNetwork.LampCut
