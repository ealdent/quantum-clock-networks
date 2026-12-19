import Formal.ClockConditional

/-!
The relative displacement is observable without locating a particular
root. The marginal counts include every absolute reading and the
unbound sector, including when the two readings coincide.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Hands
open Token Circle

variable {n : ℕ} [NeZero n] [Fact (2 < n)]

def lag (d a b : ℕ) : ℝ := if a = b+d then 1 else 0

def mass (n d : ℕ) : ℝ :=
  ((if d = 0 then 1 else 0) + (↑((n-d)/2):ℝ)) / Circle.multiplicity n

omit [Fact (2 < n)] [NeZero n] in
theorem lag_count (d : ℕ) :
    (∑ g : Gap n, lag d (lo g) (n-1-hi g)) = (↑((n-d)/2):ℝ) := by
  have h (b : ℕ) : ∑ u : Fin b, lag d u.val (n-1-b) =
      if n-1-b+d < b then 1 else 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun k => lag d k (n-1-b))]
    simp only [lag,sum_ite_eq',mem_range]
  rw [Fintype.sum_sigma]
  simp only [lo,hi,h]
  rw [Fin.sum_univ_eq_sum_range (fun b => if n-1-b+d < b then (1:ℝ) else 0),
    ← sum_filter]
  have e : (range n).filter (fun b => n-1-b+d < b) = Ico (n-((n-d)/2)) n := by
    ext; simp; omega
  rw [e,sum_const,nsmul_eq_mul,mul_one,Nat.card_Ico,show n-(n-((n-d)/2)) = (n-d)/2 by omega]

omit [Fact (2 < n)] [NeZero n] in
theorem lag_live (d : ℕ) (e : d+2 ≤ n) : 0 < mass n d := by
  have p : 0 < (↑((n-d)/2):ℝ) := by exact_mod_cast (show 0 < (n-d)/2 by omega)
  exact div_pos (add_pos_of_nonneg_of_pos (by split <;> norm_num) p) (multiplicity_pos n)

variable {A D B : Type} [Fintype A] [Fintype D]
variable (l : Gate A) (r : Gate D) (f : Policy (graph n) B)
variable [Fintype B] (w : Spin A D) (q : weight w = 1)
include q

theorem lag_mass (d : ℕ) : chance (state l r f w) (lag d) = mass n d := by
  rw [chance,law _ _ _ _ q,lag_count]
  simp only [lag,mass,zero_add,eq_comm (a:=0)]

theorem reverse_mass (d : ℕ) :
    chance (state l r f w) (fun a b => lag d b a) = mass n d := by
  rw [← lag_mass l r f w q d,chance,chance,exchange _ _ _ _ q (lag d)]

end ClockNetwork.Hands
