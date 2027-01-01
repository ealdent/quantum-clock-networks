import LatticeExactDerivative
import KernelTraceMean

/-! # All test pairings commute with summation of the Fourier records -/
noncomputable section
namespace ADM.Quantum.LatticeExact
open TorusSpace Wheeler Filter LocalHessian
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1600000

open TorusSpace.KernelTrace
variable {ι : Type} {f : Family} {a : ι → Term}

theorem Series.remainder (hf : Series f a) (h : Summable fun i => (a i).mass)
    (s : ℝ) (S : Finset ι) (x : Point) :
    |eval x ((∑ i ∈ S, (a i).value s) - f s)| ≤ (∑' i, (a i).mass) - ∑ i ∈ S, (a i).mass := by
  have p := (hf s x).add h.hasSum
  have m := h.hasSum.sub (hf s x)
  have hp := p.summable.sum_le_tsum S (fun i _ =>
    neg_le_iff_add_nonneg.mp (abs_le.mp ((a i).eval_le s x)).1)
  have hm := m.summable.sum_le_tsum S (fun i _ =>
    sub_nonneg.mpr (abs_le.mp ((a i).eval_le s x)).2)
  rw [p.tsum_eq,Finset.sum_add_distrib] at hp
  rw [m.tsum_eq,Finset.sum_sub_distrib] at hm
  rw [map_sub,map_sum]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem test_bound (g b : R) {M : ℝ} (h : ∀ x, |eval x b| ≤ M) :
    |TorusSpace.avg (g*b)| ≤ M * TorusSpace.avg (1+g^2) := by
  have e (x : Point) : |eval x (g*b)| ≤ eval x (M • (1+g^2)) := by
    rw [map_mul,abs_mul,map_smul,smul_eq_mul,map_add,map_one,map_pow,mul_comm M]
    have k : |eval x g| ≤ 1 + eval x g ^ 2 := by
      nlinarith [sq_abs (eval x g),sq_nonneg (|eval x g|-1)]
    exact mul_le_mul k (h x) (abs_nonneg _) (by positivity)
  rw [← smul_eq_mul M,← map_smul]
  refine abs_le.mpr ⟨?_,mean_mono fun x => (abs_le.mp (e x)).2⟩
  rw [← map_neg]
  exact mean_mono fun x => by rw [map_neg]; exact (abs_le.mp (e x)).1

theorem Series.avg (hf : Series f a) (h : Summable fun i => (a i).mass) (s : ℝ) (g : R) :
    HasSum (fun i => TorusSpace.avg (g * (a i).value s)) (TorusSpace.avg (g * f s)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have e := (tendsto_const_nhds (x := ∑' i, (a i).mass) |>.sub h.hasSum).mul_const
    (TorusSpace.avg (1+g^2))
  rw [sub_self,zero_mul] at e
  refine squeeze_zero (fun S => norm_nonneg _) (fun S => ?_) e
  have u := test_bound g _ (hf.remainder h s S)
  rw [mul_sub,Finset.mul_sum,map_sub,map_sum] at u
  exact u

#print axioms Series.remainder
#print axioms test_bound
#print axioms Series.avg

end ADM.Quantum.LatticeExact
