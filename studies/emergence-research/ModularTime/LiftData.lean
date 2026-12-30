import ModularTime.ArcAttainment

open Finset Polynomial Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace ModularTime.Krylov
variable {I : Type*} [Fintype I] [DecidableEq I]
namespace Bandwidth
open Real

variable {α p W s : ℝ} {x q c d : I → ℝ}

omit [DecidableEq I] in
theorem export_real (v : 0 < s) (a : ∀ i, 0 ≤ x i) (l : ∀ i, x i ≤ W)
    (n : ∑ i, q i = 1) (z : null x q)
    (m : unit c) (k : ∀ i, d i^2 = q i)
    (j : (∑ i, d i*c i)^2 = α/p)
    (w : ∑ i, d i*c i*energy x s i = 0) :
    ∃ C D : I → ℂ, feasible W (α/p) s x C D := by
  have e : √(α/p) = |∑ i, d i*c i| := by rw [← j,sqrt_sq_eq_abs]
  have f (y : I → ℝ) (u : unit y) (r : ∑ i, d i*y i = √(α/p))
      (t : ∑ i, d i*y i*energy x s i = 0) :
      feasible W (α/p) s x (fun i => y i) (fun i => d i) := by
    have h : population (fun i => d i) = q := by
      funext i
      simp [population,Complex.norm_real,k]
    refine ⟨v,a,l,?_,by rw [h,n],by rwa [h],?_,?_⟩
    · simpa [population,Complex.norm_real] using (show ∑ i, y i^2 = 1 from u)
    · simpa using congrArg (fun b : ℝ => (b:ℂ)) r
    simpa using congrArg (fun b : ℝ => (b:ℂ)) t
  rcases le_total 0 (∑ i, d i*c i) with h|h
  · rw [abs_of_nonneg h] at e
    exact ⟨_,_,f c m e.symm w⟩
  rw [abs_of_nonpos h] at e
  refine ⟨_,_,f (fun i => -c i) ?_ ?_ ?_⟩
  · simpa [unit] using m
  · simp [e]
  simp only [mul_neg,neg_mul,sum_neg_distrib,w,neg_zero]

omit [DecidableEq I] in
theorem export_setup (hp : 0 < p) (v : 0 < s) (a : ∀ i, 0 ≤ x i) (l : ∀ i, x i ≤ W)
    (n : ∑ i, q i = 1) (k : null x q)
    (m : Extra.setup (energy x s) q α p 2) :
    ∃ C D : I → ℂ, feasible W (α/p) s x C D := by
  obtain ⟨c,d,z,g,h,_,y,_,o,r,_,_,_,j,u,_⟩ := m
  have b : z ≠ 0 := by
    intro w
    subst z
    apply u
    rw [Function.iterate_succ_apply']
    simp [whole]
  refine export_real v a l n k h y ?_ ?_
  · simp only [dot,r,mul_zero,add_zero,mul_assoc,← mul_sum,mul_pow,sq_sqrt hp.le] at o
    rw [eq_div_iff hp.ne',mul_comm,o]
  have f := j 1 (by decide)
  simp only [Function.iterate_one,whole,subtract,mul_zero,zero_mul,sub_zero] at f
  refine Eq.trans (sum_congr rfl fun i _ => ?_) ((mul_eq_zero.mp f).resolve_left (neg_ne_zero.mpr b))
  ring

end Bandwidth

end ModularTime.Krylov
end
