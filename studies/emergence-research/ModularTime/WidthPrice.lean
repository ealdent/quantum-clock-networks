import ModularTime.LeftValue

open Finset Polynomial Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace ModularTime.Krylov
variable {I : Type*} [Fintype I] [DecidableEq I]
namespace Bandwidth
open Real
namespace Joint
variable {k : ℕ} {x y z B w s θ : ℝ}

variable {xq q : I → ℝ} {b : ℝ} {c d : I → ℂ}

omit [DecidableEq I] in
theorem shift_loss (k0 : 0 < k) (a : ∀ i, 0 ≤ xq i) (g : ∀ i, xq i < B)
    (l : ∀ i, 0 ≤ q i) (n : ∑ i, q i = 1) (f : null xq q) :
    2*π*(k:ℝ)^2 ≤ (B+fee k)*(1-∑ i, q i*((blend k B 0).eval (xq i))^2) := by
  have t (i) : (2*(k:ℝ))^2*(q i*H (xq i)) ≤ (B+fee k)*
      (q i-q i*((blend k B 0).eval (xq i))^2) := by
    have r := uniform_law (a i) (g i) (show (0:ℝ) ≤ 0 from le_rfl) k0
    have m := mul_le_mul_of_nonneg_left r (l i)
    linarith
  have r := sum_le_sum (s := univ) (fun i _ => t i)
  simp only [← mul_sum,sum_sub_distrib,average_H n f,n] at r
  linarith

omit [DecidableEq I] in
theorem width_price (k0 : 0 < k) (v : 0 ≤ B) (j : 0 ≤ s)
    (a : ∀ i, 0 ≤ xq i) (g : ∀ i, xq i ≤ B) (y : ∑ i, population c i = 1)
    (n : ∑ i, population d i = 1) (f : null xq (population d))
    (m : prefixLaw k (energy xq s) c d b) (h : b^2 < 1) :
    2*π*(k:ℝ)^2/(1-b^2) ≤ B+80*(k:ℝ)^2 := by
  change _ ≤ B + fee k
  by_contra! t
  obtain ⟨B',w,r⟩ := exists_between (lt_sub_iff_add_lt.mpr t)
  have p := v.trans_lt w
  have e := shift_loss k0 a (fun i => (g i).trans_lt w) (fun _ => sq_nonneg _) n f
  have u := mul_le_mul_of_nonneg_left (sub_le_sub_left (shift_test k0 p j m y) 1)
    (show 0 ≤ B'+fee k by unfold fee;positivity)
  exact ((div_le_iff₀ (sub_pos.mpr h)).mpr (e.trans u)).not_gt (lt_sub_iff_add_lt.mp r)

end Joint

end Bandwidth

end ModularTime.Krylov
end
