import Formal.ClockInterveneFrontierShell

/-! Compute the proposal's acceptance probability from matrix entries within each fixed total-energy sector. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Frontier
open Decision Decision.Internal
open scoped Classical
variable {A B X Y I J : Type}
variable [Fintype X]

theorem block_weight (G : X → ℝ) (s : ℝ) (E : Table (Duo X)) :
    (weight (component G s) E).re = ∑ x ∈ band G s, ∑ y ∈ band G s, (E (y,y) (x,x)).re := by
  have b (i j : Duo X) : (component G s i j * E j i).re =
      if i.1 = i.2 then if j.1 = j.2 then
      if G i.1 = s then if G j.1 = s then (E j i).re else 0 else 0 else 0 else 0 := by
    simp only [component,outer,sector]
    split_ifs <;> simp_all
  simp only [weight,re_sum,b,Fintype.sum_prod_type]
  simp [band,sum_filter]

theorem distribution (G : X → ℝ) (E : Table (Duo X)) :
    (weight (cut (first G) (signal X)) E).re =
    (Fintype.card X:ℝ)⁻¹ * ∑ s ∈ spectrum G, (weight (component G s) E).re := by
  have t : weight (cut (first G) (signal X)) E =
      ((Fintype.card X:ℂ)⁻¹) * ∑ s ∈ spectrum G, weight (component G s) E := by
    simp only [weight,common,mul_assoc,← mul_sum,sum_mul]
    congr 1
    conv_rhs =>
      rw [sum_comm]
      enter [2,x]
      rw [sum_comm]
  rw [t,← ofReal_natCast,← ofReal_inv,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,re_sum]
end Frontier

end ClockNetwork.Intervene.Visibility
