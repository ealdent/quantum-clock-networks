import Formal.ClockOffsetBranches

/-!
Certify the ring frequency from componentwise integer
inequalities. The trial amplitudes need not be normalized,
computed by any particular method or known to be eigenvectors.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Offset
open Readout Resonance Register

open Token Circle
variable {n : ℕ} [NeZero n] [Fact (2 < n)]

def pinnedStep (v : Tile n → ℤ) (p : Tile n) :=
  (if p.isNone then v p else 0) +
    ∑ q, if adjacentTile p q then v p - v q else 0

def lifted (v : Tile n → ℤ) (a : Shape n) : ℝ := v ((layout n).symm a)

variable (v : Tile n → ℤ)
theorem at_tile (p : Tile n) : lifted v (tile p) = v p := by
  change (v ((layout n).symm (layout n p)) : ℝ) = _
  rw [Equiv.symm_apply_apply]

theorem pin_tile (p : Tile n) :
    Resonance.pin 1 (tile p) * lifted v (tile p) =
      ((if p.isNone then v p else 0 : ℤ):ℝ) := by
  rw [at_tile,Resonance.pin,show Resonance.start n = tile none from rfl]
  simp only [tile_inj.eq_iff]
  cases p <;> simp

theorem step_tile (p : Tile n) :
    action 1 (lifted v) (tile p) = (pinnedStep v p:ℝ) := by
  rw [action,pin_tile,← Equiv.sum_comp (layout n)
    (fun b => if move (tile p) b then lifted v (tile p) - lifted v b else 0),
    pinnedStep,Int.cast_add,Int.cast_sum]
  congr 1
  refine sum_congr rfl fun q _ => ?_
  change (if move (tile p) (tile q) then lifted v (tile p) - lifted v (tile q) else 0) = _
  simp [edge_iff,at_tile,apply_ite ((↑) : ℤ → ℝ)]

theorem symmetric_action (u w : Shape n → ℝ) :
    ∑ i, action 1 u i * w i = ∑ i, u i * action 1 w i := by
  have eq (f : Shape n → ℝ) (a b : Shape n) :
      (if move a b then f a - f b else 0) =
        adjacency a b*f a - adjacency a b*f b := by
    unfold adjacency; split <;> simp
  simp only [action,eq,add_mul,mul_add,sum_mul,mul_sum,sub_mul,mul_sub,
    sum_add_distrib,sum_sub_distrib]
  have cross : (∑ i, ∑ j, adjacency i j*u j*w i) = ∑ i, ∑ j, u i*(adjacency i j*w j) := by
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [edge_sym];ring
  rw [cross]
  congr 1
  · exact sum_congr rfl fun _ _ => by ring
  congr 1
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

end ClockNetwork.Offset
