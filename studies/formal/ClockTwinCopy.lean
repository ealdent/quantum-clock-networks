import Formal.ClockTwinSignal

/-!
A static list of second-ring waves, labeled by physical basis words
of the first ring. Every test diagonal in the first ring's basis
has exactly the same outcome distribution after copying the label.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Resonance
open Readout

variable {X : Type} [Fintype X]

open scoped ComplexConjugate

def record (w : Twin X) (i : X) := independent (fun x => if i = x then 1 else 0) (w i)

variable (w : Twin X)

omit [Fintype X] in
theorem record_separable : Separable (record w) := fun _ => ⟨_,_,rfl⟩

theorem record_preserves (F : X → (X → ℂ) → ℝ) (h : ∀ x, F x 0 = 0) :
    (∑ i, ∑ x, F x (record w i x)) = ∑ x, F x (w x) := by
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single x]
  · have k : record w x x = w x := by funext y; simp [record,independent]
    rw [k]
  · intro i _ d
    have k : record w i x = 0 := by funext y; simp [record,independent,d]
    rw [k,h]
  simp

theorem record_mass : ∑ i, mass (record w i) = mass w :=
  record_preserves w (fun _ => weight) (by simp [weight])

theorem record_matrix (x y z : X) :
    ∑ i, conj (record w i x z) * record w i x y = conj (w x z) * w x y := by
  rw [sum_eq_single x]
  · simp [record,independent]
  · intro i _ d
    simp [record,independent,d]
  simp

section Clocks
variable {n q : ℕ} [NeZero n] [Fact (2 < n)] [NeZero q]

theorem record_block (u : Twin (Basis n q)) (t : ZMod n) (y z : Basis n q) :
    ∑ i, block t (record u i) y z = block t u y z := by
  simp only [block,reduced]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  by_cases p : located t x
  · simp only [if_pos p,record_matrix]
  simp [p]

theorem record_signal (u : Twin (Basis n q)) (b : Bool) (e : (n:ZMod q) ≠ 0) :
    ∑ i, fringe b e (record u i) = fringe b e u :=
  record_preserves u (fun x v => response (modes b e) v (dial b x)) (by simp [response,dot])

theorem imitation (b : Bool) (e : (n:ZMod q) ≠ 0) (E : ℝ) :
    let w := record (joint b n q)
    Separable w ∧ (∑ i, mass (w i)) = 1 ∧
      (∀ t y z, (n:ℂ) * (∑ i, block t (w i) y z) = orbit b n q (instant b t) y z) ∧
      (∑ i, fringe b e (w i)) = amplitude n ∧
      spacing n^2 * visibility n / 4 ≤ ∑ i, widthSq E (w i) := by
  have m := (record_mass (joint b n q)).trans (coherent_test b e).1
  have a := record_signal (joint b n q) b e
  refine ⟨record_separable _,m,fun t y z => ?_,a.trans (exact_fringe b e),
    matching_cost b e _ E (record_separable _) m a⟩
  rw [record_block]
  exact (autonomous b e).2.1 t y z
end Clocks

end ClockNetwork.Resonance
