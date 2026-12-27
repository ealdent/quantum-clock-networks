import Frontiers.time_gauge.extensions.Effects

/-! At fixed energy the only phase-sensitive terms are the coherences
from |1,1⟩ to |0,2⟩ and |2,0⟩. All other terms depend only on populations. -/
namespace SizeTest
open Complex Matrix Finset SizeRead
open scoped ComplexOrder
noncomputable section

def gain (E : Test) := E mid hi + E mid back

def baseTerm (E : Test) (a : Triple) (i j : Pair) :=
  if i = j ∨ i = j.swap then ‖joint a i‖^2 * (E i j).re else 0

def offset (E : Test) (a : Triple) := (∑ i, ∑ j, baseTerm E a i j) / mass a ^ 2

def term (E : Test) (a : Triple) (i j : Pair) :=
  (star (joint a i) * (E i j * joint a j)).re

def edge (E : Test) (a : Triple) (i j : Pair) :=
  if i = mid then
    (if j = hi then term E a mid hi else 0) + (if j = back then term E a mid back else 0)
  else 0

theorem sectors : ∀ i j : Pair, sector i = sector j →
    (i = j ∨ i = j.swap) ∨
    (i = mid ∧ (j = hi ∨ j = back)) ∨ (j = mid ∧ (i = hi ∨ i = back)) := by
  decide

theorem reflect {E : Test} (h : Allowed E) (a : Triple) (i j : Pair) :
    term E a i j = term E a j i := by
  unfold term
  rw [← conj_re (star (joint a j) * _),← star_def,star_mul',star_mul',
    star_star,h.yes.isHermitian.apply]
  ring_nf

theorem parts {E : Test} (h : Allowed E) (a : Triple) (i j : Pair) :
    term E a i j = baseTerm E a i j + (edge E a i j + edge E a j i) := by
  have hb : hi ≠ back := by decide
  have bm : back ≠ mid := by decide
  by_cases eq : i = j ∨ i = j.swap
  · have b : joint a j = joint a i := by
      rcases eq with h'|h' <;> simp [h',joint,mul_comm]
    have un : ∀ i j : Pair, (i = j ∨ i = j.swap) → i = mid → j ≠ hi ∧ j ≠ back := by decide
    have sy : j = i ∨ j = i.swap := by rcases eq with z|z <;> simp [z]
    have zero (p q : Pair) (w : p = q ∨ p = q.swap) : edge E a p q = 0 := by
      by_cases e : p = mid
      · simp [edge,e,(un p q w e).1,(un p q w e).2]
      simp [edge,e]
    rw [zero i j eq,zero j i sy,baseTerm,if_pos eq,term,b,mul_left_comm,star_def,conj_mul',← ofReal_pow]
    rw [mul_re,ofReal_im,ofReal_re]
    ring
  rw [baseTerm,if_neg eq,zero_add]
  by_cases ok : sector i = sector j
  · rcases (sectors i j ok).resolve_left eq with ⟨r,r'|r'⟩|⟨r,r'|r'⟩
    · simp [r,r',edge,apart,hb]
    · simp [r,r',edge,bm,hb.symm]
    · rw [reflect h];simp [r,r',edge,apart,hb]
    · rw [reflect h];simp [r,r',edge,bm,hb.symm]
  have no (p q : Pair) (c : sector p ≠ sector q) : edge E a p q = 0 := by
    unfold edge
    by_cases e : p = mid
    · have b₁ : q ≠ hi := fun z => c (by rw [e,z];rfl)
      have b₂ : q ≠ back := fun z => c (by rw [e,z];rfl)
      simp [e,b₁,b₂]
    simp [e]
  simp [term,h.conserve i j ok,no i j ok,no j i (Ne.symm ok)]

theorem separate {E : Test} (h : Allowed E) (a : Triple) :
    prob E a = offset E a + (gain E * fringe a).re := by
  have sumEdge : (∑ i, ∑ j, edge E a i j) = term E a mid hi + term E a mid back := by
    simp [edge,sum_add_distrib]
  have form' : form E (joint a) = ∑ i, ∑ j, term E a i j := by
    simp only [form,mulVec,dotProduct,Pi.star_apply,Finset.mul_sum,Complex.re_sum,term]
  have pair : 2 * (term E a mid hi + term E a mid back) = (gain E * cross a).re := by
    have b : joint a back = a 0 * a 2 := mul_comm _ _
    have u : joint a mid = a 1 ^ 2 := (sq _).symm
    have v : joint a hi = a 0 * a 2 := rfl
    unfold term
    rw [u,v,b,← add_re,two_mul,← add_re]
    congr 1
    unfold gain cross
    ring
  rw [prob,form',offset]
  simp_rw [parts h,Finset.sum_add_distrib]
  rw [sum_comm (f:=fun i j => edge E a j i),sumEdge,← two_mul,pair,add_div,
    fringe,← mul_div_assoc,← ofReal_pow,div_ofReal_re]

end
end SizeTest
