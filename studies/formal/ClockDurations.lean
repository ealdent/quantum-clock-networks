import Formal.ClockSpinLaw

/-!
Exact law of the two branch lengths. Conditional on binding there is
one term per pair of nonnegative integers with sum at most n minus two.
The two directions have identical marginals, with no preferred leader.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Hands
open Token Circle

variable {n : ℕ} [NeZero n] [Fact (2 < n)]

omit [NeZero n] [Fact (2 < n)] in
section
def two (a b u v : ℕ) : ℝ := if u = a ∧ v = b then 1 else 0

def index {a b : ℕ} (p : a+b+2 ≤ n) : Gap n :=
  ⟨⟨n-1-b,by omega⟩,⟨a,show a < n-1-b by omega⟩⟩

theorem single_pair (a b : ℕ) (p : a+b+2 ≤ n) :
    (∑ g : Gap n, two a b (lo g) (n-1-hi g)) = 1 := by
  have eq (g : Gap n) : lo g = a ∧ n-1-hi g = b ↔ g = index p := by
    constructor
    · rintro ⟨u,v⟩
      have s := margins g
      have e : hi g = n-1-b := by omega
      obtain ⟨⟨r,l⟩,⟨k,h⟩⟩ := g
      change r = _ at e; change k = a at u
      subst k; subst r; rfl
    rintro rfl; unfold lo hi index; dsimp; omega
  simp only [two,eq,sum_ite_eq',mem_univ,if_true]

theorem first_count (a : ℕ) :
    (∑ g : Gap n, if lo g = a then (1:ℝ) else 0) = (↑(n-1-a):ℝ) := by
  have h (b : ℕ) : ∑ u : Fin b, (if u.val = a then (1:ℝ) else 0) =
      if a < b then 1 else 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun k => if k = a then (1:ℝ) else 0)]
    simp only [sum_ite_eq',mem_range]
  rw [Fintype.sum_sigma]
  simp only [lo,h]
  rw [Fin.sum_univ_eq_sum_range (fun b => if a < b then (1:ℝ) else 0),← sum_filter]
  have e : (range n).filter (a < ·) = Ico (a+1) n := by
    ext; simp; omega
  rw [e,sum_const,nsmul_eq_mul,mul_one,Nat.card_Ico,show n-(a+1) = n-1-a by omega]

theorem symmetric_sum (p : ℕ → ℕ → ℝ) :
    (∑ g : Gap n, p (lo g) (n-1-hi g)) = ∑ g : Gap n, p (n-1-hi g) (lo g) := by
  let m : Gap n ≃ Gap n := ⟨mirror,mirror,mirror_twice,mirror_twice⟩
  apply Fintype.sum_equiv m
  intro g
  have h := margins g
  change p (lo g) (n-1-hi g) = p (n-1-(n-1-lo g)) (n-1-hi g)
  rw [show n-1-(n-1-lo g)=lo g by omega]
end

variable {A D B : Type} [Fintype A] [Fintype D]
variable (l : Gate A) (r : Gate D) (f : Policy (graph n) B)
variable [Fintype B] (w : Spin A D) (q : weight w = 1)
include q

theorem joint (a b : ℕ) (p : a+b+2 ≤ n) :
    expectation (state l r f w) (fun z => two a b (reading z true) (reading z false)) =
      ((if a = 0 ∧ b = 0 then 1 else 0)+1) / Circle.multiplicity n := by
  rw [law l r f w q (two a b),single_pair _ _ p]
  simp only [two,eq_comm (a:=0)]

theorem marginal (a : ℕ) :
    expectation (state l r f w) (fun z => if reading z true = a then 1 else 0) =
      ((if a = 0 then 1 else 0)+(↑(n-1-a):ℝ)) / Circle.multiplicity n := by
  rw [law l r f w q (fun u _ => if u = a then 1 else 0),first_count]
  simp only [eq_comm (a:=0)]

theorem exchange (p : ℕ → ℕ → ℝ) :
    expectation (state l r f w) (fun z => p (reading z true) (reading z false)) =
    expectation (state l r f w) (fun z => p (reading z false) (reading z true)) := by
  rw [law _ _ _ _ q p,law _ _ _ _ q (fun a b => p b a),symmetric_sum p]

end ClockNetwork.Hands
