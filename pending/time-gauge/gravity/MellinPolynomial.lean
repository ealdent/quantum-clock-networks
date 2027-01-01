import MellinDisk

/-! Recenter a complex Taylor polynomial in the monomial basis. In this
basis the Euler operator acts by multiplication by the nonnegative degree. -/
noncomputable section
namespace ADM.Quantum.Response.Mellin

open Filter Set Metric
open scoped NNReal Topology Polynomial
set_option maxHeartbeats 500000


def jet (P : ℕ →₀ ℂ) (k : ℕ) (z : ℂ) : ℂ :=
  P.sum (fun j c => c * (j:ℂ)^k * z^j)

theorem jet_deriv (P : ℕ →₀ ℂ) (k : ℕ) (z : ℂ) :
    HasDerivAt (jet P k)
      (∑ j ∈ P.support, P j * (j:ℂ)^k * ((j:ℂ) * z^(j-1))) z := by
  unfold jet Finsupp.sum
  apply HasDerivAt.fun_sum
  intro j _
  simpa only [Pi.pow_apply,mul_one] using
    (((hasDerivAt_id' z).pow j).const_mul (P j * (j:ℂ)^k))

theorem jet_diff (P : ℕ →₀ ℂ) (k : ℕ) : Differentiable ℂ (jet P k) :=
  fun z => (jet_deriv P k z).differentiableAt

theorem euler_jet (P : ℕ →₀ ℂ) (k : ℕ) : euler (jet P k) = jet P (k+1) := by
  funext z
  rw [euler,(jet_deriv P k z).deriv,Finset.mul_sum,jet,Finsupp.sum]
  apply Finset.sum_congr rfl
  intro j _
  cases j with
  | zero => simp
  | succ j => rw [Nat.succ_sub_one,pow_succ z,pow_succ _ k]; ring

def polynomial (p : FormalMultilinearSeries ℂ ℂ ℂ) (c : ℂ) (n : ℕ) : ℂ[X] :=
  ∑ j ∈ Finset.range n, Polynomial.C (p.coeff j) * (Polynomial.X - Polynomial.C c)^j

def coefficients (p : FormalMultilinearSeries ℂ ℂ ℂ) (c : ℂ) (n : ℕ) : ℕ →₀ ℂ :=
  (polynomial p c n).toFinsupp

theorem jet_zero (p : FormalMultilinearSeries ℂ ℂ ℂ) (c : ℂ) (n : ℕ) (z : ℂ) :
    jet (coefficients p c n) 0 z = p.partialSum n (z-c) := by
  rw [jet]
  simp only [pow_zero,mul_one]
  change (polynomial p c n).sum (fun j a => a * z^j) = _
  rw [← Polynomial.eval_eq_sum,polynomial,Polynomial.eval_finset_sum,
    FormalMultilinearSeries.partialSum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_sub,
    Polynomial.eval_X,Polynomial.eval_C,FormalMultilinearSeries.apply_eq_pow_smul_coeff,
    smul_eq_mul,mul_comm]

theorem taylor_limit {c : ℂ} {R : ℝ≥0} {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (closedBall c R)) (hR : 0 < R) :
    ∃ F : ℕ → ℕ →₀ ℂ, OnDisks c R (fun n => jet (F n) 0) f := by
  have h := hf.hasFPowerSeriesOnBall hR
  refine ⟨coefficients (cauchyPowerSeries f c R) c,?_⟩
  intro r hr hrR
  let ρ : ℝ≥0 := ⟨r,hr.le⟩
  have e := h.tendstoUniformlyOn' (r':=ρ) (ENNReal.coe_lt_coe.mpr
    (NNReal.coe_lt_coe.mp hrR))
  exact e.congr (Eventually.of_forall (fun n z _ => (jet_zero _ c n z).symm))

#print axioms euler_jet
#print axioms jet_zero
#print axioms taylor_limit
end ADM.Quantum.Response.Mellin
