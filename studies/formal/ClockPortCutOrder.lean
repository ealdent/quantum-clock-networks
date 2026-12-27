import Formal.ClockPortCutDegree

/-!
Order the prepared populations by their distance to the nearer pure level and count changes of side. A symmetric candidate or a reflected pair is excluded separately.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.PortCut
open Readout Resonance Register Offset Apparatus Grouped

open PortPoly (Witness skew overlap quadratic)
open PortRead (Joint Reads Margin JointMargin SignTest)
open scoped Real
open Polynomial
variable {P : ℝ[X]} {m n : ℕ} {S : Set ℝ} {x y t : ℝ} {s : Finset ℝ}
variable {l : List ℝ}

def minor (x : ℝ) := min x (1-x)
def side (x : ℝ) : ℝ := if x < 1/2 then 1 else -1
def Active (x : ℝ) := 0 < minor x ∧ minor x < 1/2
def Ordered (l : List ℝ) :=
  (∀ x ∈ l, Active x) ∧ l.Pairwise (fun x y => minor x < minor y)

def changes : ℝ → List ℝ → ℕ
  | _, [] => 0
  | x, y::l => (if side x = side y then 0 else 1) + changes y l

theorem left (h : x < 1/2) : minor x = x := min_eq_left (by linarith)
theorem right (h : ¬x < 1/2) : minor x = 1-x := min_eq_right (by linarith)
theorem inside (h : Active x) : x ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨p,q⟩ := lt_min_iff.mp h.1
  exact ⟨p.le,by linarith⟩

theorem opposite (e : side x ≠ side y) : side x = -side y := by
  unfold side at *
  split_ifs at * <;> simp_all

theorem fold (w : Witness n P) (x : ℝ) :
    P.eval x = side x * P.eval (minor x) := by
  unfold side
  split
  · next e => rw [left e,one_mul]
  next e => rw [right e,w.reverse,neg_one_mul,neg_neg]

theorem tail (s : Ordered (x::y::l)) :
    Active x ∧ minor x < minor y ∧ Ordered (y::l) := by
  obtain ⟨p,r⟩ := s
  obtain ⟨e,k⟩ := List.pairwise_cons.mp r
  exact ⟨p x (by simp),e y (by simp),fun a b => p a (List.mem_cons_of_mem _ b),k⟩

theorem lower_sign (w : Witness n P) (h : 0 < P.eval x) :
    0 < side x * P.eval (minor x) := by rw [← fold w x]; exact h

end ClockNetwork.PortCut
