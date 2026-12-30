import ModularTime.JointData

open Finset Polynomial Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace ModularTime.Krylov
variable {I : Type*} [Fintype I] [DecidableEq I]
namespace Bandwidth
open Real
namespace Joint
variable {k : ℕ} {x y z B w s θ : ℝ}

variable {e q : I → ℝ} {b β p : ℝ} {c d : I → ℂ}

omit [DecidableEq I] in
theorem dual (v : 0 < B) (g : ∀ i, e i < B) (l : ∀ i, 0 ≤ q i)
    (n : ∑ i, q i = 1) (f : null e q)
    (m : admissible k e q β) (u : 0 < p) (r : p*B*Ambient.capital e q B ≤ 1)
    {F : ℝ[X]} {cost : ℝ} (cl : 0 ≤ cost) (dg : F.natDegree ≤ k) (st : F.eval 0 = 1)
    (w : ∀ i, (2*(k:ℝ)+z)^2 * H (e i) ≤ (B+cost) *
      (1-(F.eval (e i))^2+z^2*(e i/(B-e i)))) :
    (2*k+z)^2*(π/2) ≤ (B+cost)*(1-β+z^2*((1-p)/p)) := by
  have d := m _ dg
  rw [st,one_pow,mul_one] at d
  have t (i) : q i*((2*(k:ℝ)+z)^2*H (e i)) ≤ (B+cost)*
      (q i-q i*(F.eval (e i))^2+z^2*(q i*(e i/(B-e i)))) := by
    refine (mul_le_mul_of_nonneg_left (w i) (l i)).trans_eq ?_
    ring
  have h := sum_le_sum (s := univ) (fun i _ => t i)
  have y (i) : q i*((2*(k:ℝ)+z)^2*H (e i)) = (2*(k:ℝ)+z)^2*(q i * H (e i)) :=
    mul_left_comm _ _ _
  simp only [y,← mul_sum,sum_add_distrib,sum_sub_distrib,average_H n f,n] at h
  exact h.trans (mul_le_mul_of_nonneg_left (add_le_add (sub_le_sub_left d 1)
    (mul_le_mul_of_nonneg_left (credit g n u r) (sq_nonneg _))) (by positivity))

omit [DecidableEq I] in
theorem budget (v : 0 < B) (a : ∀ i, 0 ≤ e i) (g : ∀ i, e i < B) (l : ∀ i, 0 ≤ q i)
    (n : ∑ i, q i = 1) (f : null e q)
    (m : admissible k e q β) (u : 0 < p) (r : p*B*Ambient.capital e q B ≤ 1)
    (w : 0 < z) :
    (2*k+z)^2*(π/2) ≤ (B+C₀ k z)*(1-β+z^2*((1-p)/p)) :=
  dual v g l n f m u r (by unfold C₀;positivity) (bound k B z) (initial v z k)
    (fun i => pointwise (a i) (g i) w k)

omit [DecidableEq I] in
/-- Finite joint tradeoff from mixed moments, the upper spectral constraint,
and exact distinguishability. -/
theorem experiment (v : 0 < B) (a : ∀ i, 0 ≤ e i) (g : ∀ i, e i < B)
    (y : ∑ i, population c i = 1)
    (n : ∑ i, population d i = 1) (f : null e (population d))
    (m : prefixLaw k e c d b) (u : 0 < p) (r : p*B*Ambient.capital e (population d) B ≤ 1)
    (w : 0 < z) :
    (2*k+z)^2*(π/2) ≤ (B+C₀ k z)*(1-b^2+z^2*((1-p)/p)) :=
  budget v a g (fun _ => sq_nonneg _) n f (permits m y) u r w

end Joint

end Bandwidth

end ModularTime.Krylov
end
