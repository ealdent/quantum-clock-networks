import ModularTime.NearCos

open Finset Polynomial Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace ModularTime.Krylov
variable {I : Type*} [Fintype I] [DecidableEq I]
namespace Bandwidth
open Real
namespace Joint
variable {k : ℕ} {x y z B w s θ : ℝ}

def loss (k : ℕ) (z y : ℝ) := 1-((curve z k).eval y)^2 + z^2*(y/(1-y))

theorem loss_nonneg (a : 0 ≤ y) (b : y < 1) (k : ℕ) (z : ℝ) : 0 ≤ loss k z y := by
  obtain ⟨θ,w,_,_,g,_,_,p,v⟩ := params a b
  rw [loss,evaluate g p,← v,defect]
  exact sq_nonneg _

theorem near (a : 0 ≤ y) (b : y < 1) (j : 0 ≤ z) (u : 4*(k:ℝ)^2*y ≤ 1) :
    (2*(k:ℝ)+z)^2*y*(1-4*(k:ℝ)^2*y) ≤ loss k z y := by
  obtain ⟨θ,w,h,v,l,r,e,f,g⟩ := params a b
  have k0 : (0:ℝ) ≤ k := by positivity
  have p := sqrt_nonneg y
  have t : 0 ≤ (k:ℝ)*θ := by nlinarith
  have m : 2*(k:ℝ)*√y ≤ 1 := by
    have c : (2*(k:ℝ)*√y)^2 ≤ 1 := by
      rw [mul_pow,sq_sqrt a]
      linarith
    nlinarith
  have d : (k:ℝ)*θ ≤ π/2 := by
    linarith [mul_le_mul_of_nonneg_left v k0,mul_le_mul_of_nonneg_left m pi_pos.le]
  have c := cos_nonneg_of_mem_Icc (x := k*θ) ⟨by linarith [pi_pos],d⟩
  have o : 1-4*(k:ℝ)^2*y ≤ cos (k*θ)^2 := by
    have q := (harmonic k θ).trans (mul_le_mul_of_nonneg_left r k0)
    have i := pow_le_pow_left₀ (abs_nonneg _) q 2
    rw [sq_abs,mul_pow,mul_pow,sq_sqrt a] at i
    linarith [sin_sq_add_cos_sq (k*θ)]
  have i : (2*(k:ℝ)+z)*√y *cos (k*θ) ≤ sin (k*θ)+z*w*cos (k*θ) := by
    have A := tangent t (by linarith [pi_pos])
    have G := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h k0) c
    linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e j) c]
  have q := pow_le_pow_left₀ (by positivity) i 2
  rw [mul_pow,mul_pow,sq_sqrt a] at q
  rw [loss,evaluate l f,← g,defect]
  exact (mul_le_mul_of_nonneg_left o (by positivity)).trans q

end Joint

end Bandwidth

end ModularTime.Krylov
end
