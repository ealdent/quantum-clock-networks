import Formal.ClockOnsetDecision

/-!
The signed comparison is implemented by a subset of ordinary
measurement outcomes. It requires no target data and no
randomized or negative-probability operations.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Onset
open Readout Resonance Register Offset Apparatus Grouped

open FiniteDial Spectrum Storage Density
open scoped ComplexConjugate
namespace Past

open Stationary Reservoir
variable {A L X : Type} [Fintype X] [Fintype A] [Fintype L]
variable {a b t z s : ℝ} (R : Rule levels a A)

/-- Accept this outcome in the middle group and all others in the first group. -/
def accepts (s z r : ℝ) (k j : L) : Prop := r < z ∧ (if r < s then j ≠ k else j = k)

theorem row (d : s ≤ z) (r : ℝ) (k : L) {p : L → ℝ} {w : ℝ} (h : ∑ j, p j = w) :
    ∑ j, (if accepts s z r k j then p j else 0) = event s z r w (p k) := by
  by_cases l : r < s
  · have e (j : L) : (if accepts s z r k j then p j else 0) =
        p j - (if j = k then p j else 0) := by
      by_cases g : j=k <;> simp [accepts,l,l.trans_le d,g]
    simp [e,sum_sub_distrib,h,event,l]
  by_cases m : r < z <;> simp [accepts,l,m,event]

def accepted (s z : ℝ) (k : L) (T : A × L → Operator (X × Fin 28)) (v : X × Fin 28 → ℂ) :=
  ∑ i, ∑ j, if accepts s z (R.time i) k j then mean (T (i,j)) v else 0

variable {F K : Operator X} {B : Bands K levels} {M : L → Operator X}
variable {T : A × L → Operator (X × Fin 28)}

theorem count_accept (d : s ≤ z) (g : SymmetricOp K) (m : POVM M)
    (r : Reports R F B b M T) {e : ℝ} {u : X → ℂ} (p : Eigen F e u)
    (n : weight u = 1) (k : L) :
    accepted R s z k T (mark B u) = rate R s z (fun i => mean (T (i,k)) (mark B u)) := by
  apply sum_congr rfl
  intro i _
  apply row d
  simp only [r _ _ p,R.label_law b B g m,n,mul_one]

end Past

end ClockNetwork.Onset
