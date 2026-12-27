import Formal.ClockFlagLastRow

/-!
By Hermitian symmetry, the stored row already acts by
one scalar on all inputs. Commutation across the comparison
edge then forces the same scalar on the entire idle block.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Flag
open Readout Resonance Register Offset

variable {X : Type} [Fintype X] {d : ℕ} [NeZero d]

open scoped ComplexConjugate

variable (M : Operator (Window d)) {c : ℂ}
variable (s : SymmetricOp M) (e : ∀ i, M (label i) = c • label i)

theorem pick (i : ZMod d) (w : Window d → ℂ) : dot (label i) w = w (true,i) := by
  simp [dot,Window,Fintype.sum_prod_type,label,packet,Meter.ket]

include s e
theorem read_stored (w : Window d → ℂ) (i : ZMod d) :
    M w (true,i) = conj c*w (true,i) := by
  rw [← pick i (M w), s, e,Selection.dot_scale_l,pick]

omit [Fintype X] in
theorem last (u : Space d X → ℂ) (p : Choice d) :
    row (lift M X u) p stored = conj c • row u p stored := by
  funext z
  exact read_stored _ s e (part u p true true z.1) z.2

variable (A B : Family (ZMod d) X)
variable (k : Commute (Offset.gram (tests A B)) (lift M X))
include k

theorem previous (u : Space d X → ℂ) (p : Choice d) :
    row (lift M X u) p both = conj c • row u p both := by
  have h := congrArg (fun v => row v p stored) (commute_apply _ _ k u)
  dsimp only at h
  rw [stored_row,last M s e,last M s e,stored_row,smul_sub,← map_smul] at h
  have w := sub_right_inj.mp h
  rw [← sub_eq_zero,← Selection.weight_zero,← write_norm (offsets A B),map_sub,w,
    sub_self,Selection.weight_zero]

theorem exhaustive (w : Window d → ℂ) : M w = conj c • w := by
  obtain ⟨z,_⟩ := nonzero_entry A B 0
  let u : Space d X → ℂ := fun t => w (t.2.1.2.2,t.2.2.2)
  funext j
  rcases j with ⟨a,j⟩
  cases a
  · exact congrFun (previous M s e A B k u (0,0)) (z,j)
  exact read_stored M s e w j

end ClockNetwork.Flag
