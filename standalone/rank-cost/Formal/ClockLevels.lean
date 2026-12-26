import Formal.ClockOrderCount

/-!
The valid nonblank configurations over a given origin form a triangle.
At level k, a runs from 0 to k−1. The old gap encoding and this
encoding are related by an involution.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Layer
open Token Circle OrderBell

variable {n : ℕ} [NeZero n] [Fact (2 < n)]

omit [NeZero n] [Fact (2 < n)] in
def transpose (g : Gap n) : Gap n :=
  have h := margins g
  ⟨⟨n + lo g - hi g, by omega⟩,⟨lo g,show lo g < n + lo g - hi g by omega⟩⟩

omit [NeZero n] [Fact (2 < n)] in
theorem twice (g : Gap n) : transpose (transpose g) = g := by
  have a := margins g
  have b : n + lo g - (n + lo g - hi g) = hi g := by omega
  have h : (transpose (transpose g)).1 = g.1 := Fin.ext b
  have ext' {x y : ℕ} (eq : x = y) (i : Fin x) (j : Fin y) (z : i.val = j.val) : HEq i j := by
    subst y; exact heq_of_eq (Fin.ext z)
  exact Sigma.ext h (ext' (congrArg Fin.val h) _ _ rfl)

variable (t : ZMod n)
def rowAt (k a : ℕ) : Rows n :=
  if h : k < n ∧ a < k then word t (transpose ⟨⟨k,h.1⟩,⟨a,h.2⟩⟩) else blank _ _

theorem valid (k a : ℕ) : Valid (fixed (graph n)) t (rowAt t k a) := by
  unfold rowAt; split
  · exact word_valid ..
  exact valid_blank ..

theorem occupied {k a : ℕ} (p : k < n) (h : a < k) (i : ZMod n) :
    rowAt t k a i ≠ none ↔ pos t i ≤ a ∨ n + a - k < pos t i := by
  rw [rowAt,dif_pos ⟨p,h⟩,word_active]; rfl

theorem reads {k a : ℕ} (p : k < n) (h : a < k) (i j : ZMod n) :
    sees (rowAt t k a) i j ↔
      (j = i-1 ∧ 0 < pos t i ∧ pos t i ≤ a) ∨ (j = i+1 ∧ n+a-k < pos t i) := by
  rw [rowAt,dif_pos ⟨p,h⟩,word_sees]; rfl

theorem grading (f : Rows n → ℝ) :
    (∑ j, f (Circle.choose t j).val.2) = f (blank _ _) +
      ∑ k ∈ range n, ∑ i ∈ range k, f (rowAt t k i) := by
  rw [Fintype.sum_option]
  change f (blank _ _) + ∑ g : Gap n, f (word t g) = _
  congr 1
  let e : Gap n ≃ Gap n := ⟨transpose,transpose,twice,twice⟩
  rw [← Equiv.sum_comp e (fun g => f (word t g)),Fintype.sum_sigma]
  have a (k : Fin n) : (∑ i : Fin k.val, f (word t (e ⟨k,i⟩))) =
      ∑ i ∈ range k.val, f (rowAt t k.val i) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => f (rowAt t k.val i))]
    refine sum_congr rfl fun i _ => ?_
    rw [rowAt,dif_pos ⟨k.isLt,i.isLt⟩]; rfl
  simp only [a]
  exact Fin.sum_univ_eq_sum_range (fun k => ∑ i ∈ range k, f (rowAt t k i)) n

end ClockNetwork.Layer
