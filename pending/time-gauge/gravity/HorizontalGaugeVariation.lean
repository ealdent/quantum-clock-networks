import HorizontalGaugeSingular

/-! # First variation of the original log-volume detector

For the affine ray q + 2 t K, the leading noise coefficient in a
q-orthonormal frame is M(t) = (I + 2 t P)⁻¹, with P the matrix of K
in that frame. Its angular power is the Frobenius square divided by
three times the old power. The derivative is taken after recovery. -/
noncomputable section
namespace ADM.MovingGauge.Horizontal
open Filter
open scoped Topology InnerProductSpace Matrix
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 180000
open MeasureTheory Angular
namespace Tail

open Matrix

def factor (A : Table) : ℝ := Angular.mass A / 3

theorem factor_white {X : ℕ → Entry → ℝ} {c : ℝ} (h : White X (c/3)) (M : Table)
    {Y : ℕ → ℝ} (he : Tendsto
      (fun n => Y n - ∑ ij : Entry, M ij.1 ij.2 * X n ij) atTop (𝓝 0)) :
    Tendsto (stat Y) atTop (𝓝 (factor M * c)) := by
  have ht := stable (h.linear (fun ij => M ij.1 ij.2)) he
  have hm : (∑ ij : Entry, (M ij.1 ij.2)^2) = Angular.mass M := by
    rw [Fintype.sum_prod_type]
    rfl
  rw [hm,show c/3 * Angular.mass M = factor M * c by unfold factor; ring] at ht
  simpa only [add_sub_cancel] using ht

def density (r : ℕ) (L : ℝ) (A : Table) : ℝ :=
  L * Real.exp (3 / degree r * Real.log (factor A))

variable {M : ℝ → Table} {P : Table}

/-- No diagonalization or choice of principal axes. -/
theorem inverse_derivative
    (h : ∀ᶠ t in 𝓝 (0:ℝ), (1 + (2*t) • P) * M t = 1)
    (hm : ∀ i j, DifferentiableAt ℝ (fun t => M t i j) 0)
    (i j : Axis) :
    HasDerivAt (fun t => M t i j) (-2 * P i j) 0 := by
  have h0 : M 0 = 1 := by simpa using h.self_of_nhds
  have hd : DifferentiableAt ℝ (fun t => (P*M t) i j) 0 := by
    simp only [mul_apply]
    exact DifferentiableAt.fun_sum (fun k _ => (hm k j).const_mul _)
  have ht := (hasDerivAt_const (0:ℝ) ((1 : Table) i j)).sub
    (((hasDerivAt_id' (0:ℝ)).const_mul 2).mul hd.hasDerivAt)
  simp only [h0,mul_one,mul_zero,zero_mul,add_zero,zero_sub,neg_mul] at ht ⊢
  refine ht.congr_of_eventuallyEq ?_
  filter_upwards [h] with t ht'
  rw [add_mul,one_mul,smul_mul_assoc] at ht'
  exact congrArg (fun q : Table => q i j) (eq_sub_of_add_eq ht')

theorem factor_derivative
    (h : ∀ᶠ t in 𝓝 (0:ℝ), (1 + (2*t) • P) * M t = 1)
    (hm : ∀ i j, DifferentiableAt ℝ (fun t => M t i j) 0) :
    HasDerivAt (fun t => factor (M t)) (-4 * P.trace / 3) 0 := by
  have h0 : M 0 = 1 := by simpa using h.self_of_nhds
  have hp (i j : Axis) : HasDerivAt (fun t => M t i j ^ 2)
      (2 * (1 : Table) i j * (-2 * P i j)) 0 := by
    simpa only [Pi.pow_def,Nat.cast_ofNat,h0,Nat.reduceSub,pow_one] using
      (inverse_derivative h hm i j).pow 2
  have ht := (HasDerivAt.fun_sum (u:=Finset.univ) fun i _ =>
    HasDerivAt.fun_sum (u:=Finset.univ) fun j _ => hp i j).div_const 3
  convert ht using 1
  simp [trace,Fin.sum_univ_three]
  ring

theorem density_derivative (r : ℕ) (L : ℝ)
    (h : ∀ᶠ t in 𝓝 (0:ℝ), (1 + (2*t) • P) * M t = 1)
    (hm : ∀ i j, DifferentiableAt ℝ (fun t => M t i j) 0) :
    HasDerivAt (fun t => density r L (M t)) (-4 / degree r * P.trace * L) 0 := by
  have h0 : M 0 = 1 := by simpa using h.self_of_nhds
  have hf : factor (M 0) = 1 := by norm_num [h0,factor,Angular.mass,Fin.sum_univ_three,Matrix.one_apply]
  have ht := (((factor_derivative h hm).log (by rw [hf]; exact one_ne_zero)).const_mul (3 / degree r)).exp.const_mul L
  convert ht using 1
  rw [hf,Real.log_one,mul_zero,Real.exp_zero]
  ring

#print axioms factor_white
#print axioms inverse_derivative
#print axioms factor_derivative
#print axioms density_derivative
end Tail
end ADM.MovingGauge.Horizontal
